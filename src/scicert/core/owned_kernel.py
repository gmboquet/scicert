"""Shared process, source, identity and axiom checks for owned proof templates.

Internal callers supply fixed verifier-owned Lean generators. Bundle strings
are data, never proof source. This module does not authorize producer Lean code.
"""
from contextlib import contextmanager
from importlib.resources import files
from pathlib import Path
import re
import subprocess
import time

from .budget import Budget
from .codec import raw_digest
from .errors import VerificationError, require
from .identity import build_identity, registry_identity
from .lean_audit import audit
from .lean_bridge import COMPILER_DIAGNOSTIC_BYTES, LeanInstallation, CHECKER_STACK_KIB, require_compiler_success
from .lean_imports import selected_path, selected_root
from .owned_library import owned_library, owned_source_path, retain_library
from .proof_environment import file_hash
from .store import ContentStore

PACKAGE = Path(__file__).resolve().parents[1]


def retained_input_measurement(installation, receipt):
    """Retain the original diagnostic and cohort used by a measured input proof."""
    execution = receipt.get("compiler_execution_sha256")
    if installation.artifact_directory is None or execution is None:
        return {}
    store = ContentStore(installation.artifact_directory)
    return {
        "compiler_execution_sha256": execution,
        "owned_library_manifest_sha256": receipt["owned_library"]["manifest_sha256"],
        "compiler_diagnostics_sha256": store.put_attachment(receipt["input_diagnostics"].encode("utf-8")),
    }


def _package_selection():
    selected = selected_root(str(files('scicert')), code='REPLAY_HELPER_PATH')
    require(selected[0] == PACKAGE, 'REPLAY_HELPER_PATH', 'Checker and helper package roots differ')
    return selected, selected_root(PACKAGE / "proofs", code="METHOD_SOURCE_CHANGED")


def _helper_source_pins(helpers, *, code='REPLAY_HELPER_PATH'):
    paths = {selected_path(item, code=code) for item in helpers}
    require(all(item.is_relative_to(PACKAGE) for item in paths), code,
            'Choose original helper sources from the installed checker package')
    return {'scicert/' + path.relative_to(PACKAGE).as_posix(): file_hash(path) for path in sorted(paths)}


def _method_source_pins(root, modules, code):
    """An independently installed copy must match every selected package original."""
    root = selected_path(root, directory=True, code=code)
    pins = {}
    for module in modules:
        path = owned_source_path(root, module, code=code)
        installed = owned_source_path(PACKAGE / 'proofs', module, code=code)
        try:
            pin = file_hash(path)
            require(path == installed or pin == file_hash(installed), 'METHOD_SOURCE_CHANGED', module)
            pins[path.relative_to(root).as_posix()] = pin
        except OSError as error:
            raise VerificationError(code, module) from error
    return pins


def check_owned_source(installation, modules, method_names, input_names,
                       generated, proof_source, budget: Budget, helpers=(), *, source_limit=100_000,
                       input_modules=()):
    require(isinstance(installation, LeanInstallation), 'UNSUPPORTED_LEAN_BACKEND')
    generated = generated.encode('utf-8')
    require(len(generated) <= source_limit, 'KERNEL_SOURCE_BYTE_LIMIT')
    path = Path(proof_source)
    require(path.suffix == '.lean', 'PROOF_SOURCE_PATH')
    path = selected_path(path.parent, code='PROOF_SOURCE_PATH', directory=True, allow_missing=True) / path.name
    object_path = path.with_suffix('.olean')
    require(not path.exists() and not path.is_symlink() and
            not object_path.exists() and not object_path.is_symlink(), 'PROOF_OUTPUT_EXISTS')
    package = _package_selection()
    source_selection = selected_root(installation.sources, code='LEAN_SOURCE_MISSING')
    source_root = source_selection[0]
    sources = _method_source_pins(source_root, modules, 'LEAN_SOURCE_MISSING')
    helper_paths = (*helpers, Path(__file__), PACKAGE/'core/lean_bridge.py',
                    PACKAGE/'core/lean_audit.py', PACKAGE/'core/owned_library.py')
    helper_hashes = _helper_source_pins(helper_paths)
    checker, registry = build_identity(), registry_identity()
    compiled = []
    started = time.monotonic()
    store = None
    parts = []
    names = set()
    part_directory = path.parent / 'input-modules'
    total_part_bytes = 0
    for name, source in input_modules:
        require(type(name) is str and re.fullmatch(r"[A-Z][A-Za-z0-9]*", name) and
                name != path.stem and name not in names, 'PROOF_SOURCE_PATH')
        names.add(name)
        part_source = source.encode('utf-8')
        total_part_bytes += len(part_source)
        require(total_part_bytes <= source_limit, 'KERNEL_SOURCE_BYTE_LIMIT')
        parts.append((part_directory / (name + '.lean'), part_source))

    if parts:
        require(not part_directory.exists() and not part_directory.is_symlink(), 'PROOF_OUTPUT_EXISTS')

    def verify_roots():
        require(_package_selection() == package, 'REPLAY_HELPER_CHANGED')
        require(selected_root(installation.sources, code='METHOD_SOURCE_CHANGED') == source_selection,
                'METHOD_SOURCE_CHANGED')

    def verify_workspace():
        verify_roots()
        for selection in workspace:
            require(selected_root(selection[0], code='PROOF_SOURCE_CHANGED') == selection, 'PROOF_SOURCE_CHANGED')

    def remaining():
        budget.tick()
        return installation.remaining_timeout(budget)

    def compile_input(candidate, *, local_imports=None):
        verify_workspace()
        candidate = selected_path(candidate, code='PROOF_SOURCE_CHANGED')
        target = candidate.with_suffix('.olean')
        require(not target.exists() and not target.is_symlink(), 'PROOF_OUTPUT_EXISTS')
        command = installation.proof_command('-o', str(target), str(candidate))
        try:
            result, measurement = installation.run_compiler(
                command, cwd=candidate.parent, timeout=remaining(), kind='input', local_imports=local_imports,
            )
        except subprocess.TimeoutExpired as exc:
            raise VerificationError('TIME_LIMIT', 'Input kernel replay exceeded budget') from exc
        verify_workspace()
        return target, command, result, measurement

    def verify_sources():
        verify_workspace()
        require(selected_path(path, code='PROOF_SOURCE_CHANGED').read_bytes() == generated and all(
                selected_path(candidate, code='PROOF_SOURCE_CHANGED').read_bytes() == raw
                for candidate, raw in parts), 'PROOF_SOURCE_CHANGED')
        require(_method_source_pins(source_root, modules, 'METHOD_SOURCE_CHANGED') == sources,
                'METHOD_SOURCE_CHANGED')
        require(_helper_source_pins(helper_paths, code='REPLAY_HELPER_CHANGED') == helper_hashes,
                'REPLAY_HELPER_CHANGED')
        require(build_identity() == checker and registry_identity() == registry, 'CHECKER_SOURCE_CHANGED')

    @contextmanager
    def selected_session():
        with installation.session(budget):
            verify_roots()
            require(_method_source_pins(source_root, modules, "METHOD_SOURCE_CHANGED") == sources,
                    "METHOD_SOURCE_CHANGED")
            yield

    with selected_session(), owned_library(installation, modules, method_names, budget) as library:
        verify_roots()
        # A host-pinned cohort can include additional importable modules.
        # Bind those originals too, even when no generated input uses them.
        if source_root != PACKAGE / "proofs":
            cohort = library._metadata["binding"]["modules"]
            if set(cohort) != set(modules):
                _method_source_pins(source_root, cohort, "METHOD_SOURCE_CHANGED")
        compiled = library.records
        method_audits = library.audits
        path.parent.mkdir(parents=True, exist_ok=True)
        workspace = [selected_root(path.parent, code='PROOF_SOURCE_PATH'),
                     selected_root(library._root, code='OWNED_LIBRARY_INTEGRITY')]
        with path.open('xb') as stream:
            stream.write(generated)
        part_records = []
        if parts:
            part_directory.mkdir()
            workspace.append(selected_root(part_directory, code='PROOF_SOURCE_PATH'))
            for candidate, raw in parts:
                target = candidate.with_suffix('.olean')
                require(not target.exists() and not target.is_symlink(), 'PROOF_OUTPUT_EXISTS')
                with candidate.open('xb') as stream:
                    stream.write(raw)
            imports = (part_directory, library._root)
            total_diagnostic_bytes = 0
            for candidate, raw in parts:
                verify_workspace()
                require(selected_path(candidate, code='PROOF_SOURCE_CHANGED').read_bytes() == raw and all(
                    file_hash(selected_path(row['object'], code='PROOF_SOURCE_CHANGED')) == row['object_sha256']
                    for row in part_records
                ), 'PROOF_SOURCE_CHANGED')
                object_path, command, result, measurement = compile_input(candidate, local_imports=imports)
                diagnostics = result.stdout + result.stderr
                total_diagnostic_bytes += len(diagnostics.encode('utf-8')) + bool(part_records)
                require(total_diagnostic_bytes <= COMPILER_DIAGNOSTIC_BYTES, 'RESOURCE_LIMIT',
                        'Aggregate Lean diagnostic byte limit exceeded')
                if result.returncode != 0:
                    verify_sources()
                require_compiler_success(result.returncode, diagnostics, 'INPUT_KERNEL_REJECTED')
                selected_path(object_path, code='KERNEL_OBJECT_MISSING')
                part_records.append({
                    'module': candidate.stem, 'source_sha256': raw_digest(raw),
                    'object_sha256': file_hash(object_path),
                    'diagnostics': diagnostics, 'compiler_execution_sha256': measurement,
                    'object': object_path,
                })
            require(all(file_hash(selected_path(row['object'], code='PROOF_SOURCE_CHANGED')) == row['object_sha256']
                        for row in part_records), 'PROOF_SOURCE_CHANGED')
            diagnostic = '\n'.join(row['diagnostics'] for row in part_records)
        else:
            object_path, command, result, measurement = compile_input(path)
            diagnostic = result.stdout + result.stderr
        # A rejected input is not authority to reuse a changed checker or method
        # cohort. Validate every identity before classifying the compiler result.
        verify_sources()
        require_compiler_success(result.returncode,diagnostic,'INPUT_KERNEL_REJECTED')
        input_audits = audit(diagnostic, input_names)
        require(all(a['passed'] for a in input_audits.values()), 'INPUT_AXIOM_POLICY')
        proof_object = selected_path(object_path, code='KERNEL_OBJECT_MISSING').read_bytes()
        if installation.artifact_directory is not None:
            store = ContentStore(installation.artifact_directory)
            retain_library(installation, library, store, budget)
            for (_, raw), row in zip(parts, part_records, strict=True):
                require(store.put_attachment(raw) == row['source_sha256'] and
                        store.put_attachment(selected_path(row['object'], code='PROOF_SOURCE_CHANGED').read_bytes())
                        == row['object_sha256'],
                        'PROOF_SOURCE_CHANGED')
        budget.tick()
    verify_roots()
    if store is None:
        source_sha256, object_sha256 = raw_digest(generated), raw_digest(proof_object)
    else:
        source_sha256 = store.put_attachment(generated)
        object_sha256 = store.put_attachment(proof_object)
    return {
        'accepted': True, 'kernel_checked': True, 'per_input_kernel_proof': True,
        'checker_build': checker, 'registry': registry, 'package_origin': str(PACKAGE),
        'method_sources': sources, 'helper_sources': helper_hashes,
        'method_compilations': compiled, 'method_audits': method_audits,
        'owned_library': library.receipt,
        'input_audits': input_audits, 'input_diagnostics': diagnostic,
        'input_command': {
            'compiler_sha256': installation.compiler_digest,
            'arguments': [*command[1:-2], '<proof-object>', '<proof-source>'],
            'returncode': result.returncode,
        },
        'proof_source_sha256': source_sha256,
        'proof_object_sha256': object_sha256,
        'proof_environment': installation.proof_environment.receipt(),
        'elapsed_seconds': round(time.monotonic()-started, 3),
        'checker_threads':1, 'checker_stack_kib':CHECKER_STACK_KIB,
        **({'compiler_execution_sha256': measurement} if measurement is not None else {}),
        **({'input_modules': [
            {field: value for field, value in row.items() if field != 'object'} for row in part_records
        ]} if part_records else {}),
    }
