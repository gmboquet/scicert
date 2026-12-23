"""Owned Lean library cohorts, built locally or selected by a separate host pin.

This cache never stores an input proof or accepts authority from a producer
packet. Imported compiled objects remain in the measured compiler trust boundary.
"""
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path
import base64
import copy
import os
import re
import shutil
import stat
import tempfile

from .budget import Budget, Limits
from .codec import canonical, decode, raw_digest
from .errors import require, VerificationError
from .identity import build_identity, registry_identity
from .lean_audit import audit
from .lean_imports import MAX_SOURCE_BYTES, selected_path, selected_root, source_imports
from .proof_environment import file_hash

FORMAT = 'scicert-owned-library/0.1'
CATALOG_FORMAT = 'scicert-owned-library-catalog/1'
METADATA_LIMITS = Limits(bytes=16_000_000, depth=32, nodes=200_000, string_chars=1_000_000)
MAX_OBJECT_BYTES = 100_000_000
MAX_LIBRARY_BYTES = 1_000_000_000
MODULE = re.compile(r'SciCert(?:\.[A-Za-z][A-Za-z0-9_]*)*')
METHOD_AUDIT = re.compile(r'[A-Za-z][A-Za-z0-9_.]*\??')
HASH = re.compile(r'sha256:[0-9a-f]{64}')


def object_name(module):
    require(type(module) is str and MODULE.fullmatch(module), 'OWNED_LIBRARY_MODULE')
    return '/'.join(module.split('.'))+'.olean'


def owned_source_path(sources, module, *, code='LEAN_SOURCE_MISSING'):
    relative = Path(object_name(module)).with_suffix('.lean')
    root = selected_path(sources, directory=True, code=code)
    source = selected_path(root / relative, code=code)
    require(source == root / relative, code, module)
    return source


def _source_root(installation):
    return selected_root(installation.sources, code='OWNED_LIBRARY_BINDING')


def _same_sources(installation, selected):
    require(_source_root(installation) == selected, 'OWNED_LIBRARY_BINDING',
            'Source directory changed during the owned proof operation')


def ordered_imports(installation, modules, budget):
    """Resolve owned imports in dependency order for an explicit proof recipe."""
    selected = _source_root(installation)
    sources = selected[0]
    active, completed = set(), set()
    ordered = []
    pending = [(module, False) for module in reversed(modules)]
    while pending:
        budget.tick()
        module, ready = pending.pop()
        if ready:
            active.remove(module)
            completed.add(module)
            ordered.append(module)
            continue
        if module in completed:
            continue
        require(module not in active, 'OWNED_LIBRARY_IMPORT_CYCLE')
        require(len(active) + len(completed) < 1024, 'OWNED_LIBRARY_RECIPE')
        path = owned_source_path(sources, module)
        with path.open('rb') as stream:
            dependencies = source_imports(stream.read(MAX_SOURCE_BYTES + 1))
        active.add(module)
        pending.append((module, True))
        pending.extend((dependency, False) for dependency in reversed(dependencies)
                       if dependency == 'SciCert' or dependency.startswith('SciCert.'))
    _same_sources(installation, selected)
    return tuple(ordered)


def binding(installation, modules, methods):
    require(type(modules) in (list, tuple) and 0 < len(modules) <= 1024,
            'OWNED_LIBRARY_RECIPE')
    require(all(type(m) is str for m in modules) and len(set(modules)) == len(modules),
            'OWNED_LIBRARY_RECIPE')
    require(type(methods) in (list, tuple)
            and all(type(n) is str and METHOD_AUDIT.fullmatch(n)
                    for n in methods) and len(set(methods)) == len(methods), 'OWNED_LIBRARY_AUDITS')
    selected = _source_root(installation)
    sources = {module: file_hash(owned_source_path(selected[0], module)) for module in modules}
    _same_sources(installation, selected)
    result = {'checker_build':build_identity(), 'registry':registry_identity(),
            'base_environment':installation.proof_environment.identity,
            'compiler_sha256':installation.compiler_digest,
            'process_command':installation.proof_command()[1:],
            'modules':list(modules), 'method_audits':list(methods), 'sources':sources}
    _same_sources(installation, selected)
    return result


def _require_current_cohort_binding(installation, selected, requested):
    # Lean can resolve every module in the approved cohort, including modules
    # outside the requested recipe.
    current = binding(installation, selected['modules'], selected['method_audits'])
    require(current == selected, 'OWNED_LIBRARY_BINDING')
    if selected != requested:
        current_request = binding(installation, requested['modules'], requested['method_audits'])
        require(current_request == requested, 'OWNED_LIBRARY_BINDING')


def _object_inventory(root, entries, tick):
    """Exact, non-following inventory: unknown files can shadow Lean imports."""
    selected = selected_root(root, code='OWNED_LIBRARY_INTEGRITY')
    root = selected[0]
    expected = {object_name(m):e for m,e in entries.items()}
    directories = {'.'}
    for name in expected:
        directories.update(p.as_posix() for p in Path(name).parents)
    found = set()
    total = 0
    for folder, dirs, names in os.walk(root, followlinks=False):
        tick()
        for name in dirs:
            path = Path(folder)/name
            require(not path.is_symlink() and path.relative_to(root).as_posix() in directories,
                    'OWNED_LIBRARY_INTEGRITY', 'Unknown directory or linked import directory')
        for name in names:
            tick()
            path = Path(folder)/name
            relative = path.relative_to(root).as_posix()
            require(relative in expected and stat.S_ISREG(path.lstat().st_mode),
                    'OWNED_LIBRARY_INTEGRITY', 'Unknown file or non-regular import')
            entry = expected[relative]
            require(path.stat().st_size == entry['bytes'], 'OWNED_LIBRARY_INTEGRITY')
            total += entry['bytes']
            require(total <= MAX_LIBRARY_BYTES, 'RESOURCE_LIMIT')
            require(file_hash(path, tick=tick) == entry['sha256'], 'OWNED_LIBRARY_INTEGRITY')
            found.add(relative)
    require(found == set(expected), 'OWNED_LIBRARY_INTEGRITY', 'Missing owned import')
    require(selected_root(root, code='OWNED_LIBRARY_INTEGRITY') == selected, 'OWNED_LIBRARY_INTEGRITY')


def _validate_metadata(value):
    require(type(value) is dict and set(value) == {'format','binding','objects','compilations'}
            and value['format'] == FORMAT, 'OWNED_LIBRARY_METADATA')
    b = value['binding']
    require(type(b) is dict and set(b) == {'checker_build','registry','base_environment',
            'compiler_sha256','process_command','modules','method_audits','sources'},
            'OWNED_LIBRARY_METADATA')
    for k in ['checker_build','registry','base_environment','compiler_sha256']:
        require(type(b[k]) is str and HASH.fullmatch(b[k]), 'OWNED_LIBRARY_METADATA')
    modules, methods = b['modules'], b['method_audits']
    require(type(modules) is list and 0 < len(modules) <= 1024
            and all(type(m) is str for m in modules) and len(set(modules)) == len(modules),
            'OWNED_LIBRARY_METADATA')
    for module in modules:
        object_name(module)
    require(type(methods) is list and all(type(n) is str and METHOD_AUDIT.fullmatch(n)
            for n in methods) and len(set(methods)) == len(methods), 'OWNED_LIBRARY_METADATA')
    require(type(b['sources']) is dict and set(b['sources']) == set(modules)
            and all(type(h) is str and HASH.fullmatch(h) for h in b['sources'].values()),
            'OWNED_LIBRARY_METADATA')
    require(type(b['process_command']) is list and all(type(x) is str for x in b['process_command']),
            'OWNED_LIBRARY_METADATA')
    objects, rows = value['objects'], value['compilations']
    require(type(objects) is dict and set(objects) == set(modules)
            and type(rows) is list and len(rows) == len(modules), 'OWNED_LIBRARY_METADATA')
    total = 0
    for module, row in zip(modules, rows):
        e = objects[module]
        require(type(e) is dict and set(e) == {'bytes','sha256'}
                and type(e['bytes']) is int and 0 < e['bytes'] <= MAX_OBJECT_BYTES
                and type(e['sha256']) is str and HASH.fullmatch(e['sha256']), 'OWNED_LIBRARY_METADATA')
        total += e['bytes']
        require(total <= MAX_LIBRARY_BYTES, 'RESOURCE_LIMIT')
        require(type(row) is dict and set(row) == {'module','compiler','source_sha256',
                'object_sha256','accepted','exit_code','diagnostics_b64'}
                and row['module'] == module and row['accepted'] is True
                and type(row['exit_code']) is int and row['exit_code'] == 0
                and type(row['compiler']) is str
                and row['source_sha256'] == b['sources'][module]
                and row['object_sha256'] == e['sha256']
                and type(row['diagnostics_b64']) is str, 'OWNED_LIBRARY_METADATA')
        try:
            base64.b64decode(row['diagnostics_b64'], validate=True).decode('utf-8')
        except (ValueError, UnicodeError) as exc:
            raise VerificationError('OWNED_LIBRARY_METADATA', 'Invalid compiler diagnostic encoding') from exc
    _audits(value)
    return value


def _records(metadata, origin):
    records = []
    for row in metadata['compilations']:
        result = {k:v for k,v in row.items() if k != 'diagnostics_b64'}
        result['diagnostics'] = base64.b64decode(row['diagnostics_b64']).decode('utf-8')
        result['compilation_origin'] = origin
        result['freshly_compiled'] = origin == 'fresh-local-build'
        records.append(result)
    return records


def _audits(metadata):
    diagnostic = '\n'.join(base64.b64decode(r['diagnostics_b64']).decode('utf-8')
                           for r in metadata['compilations'])
    result = audit(diagnostic, metadata['binding']['method_audits'])
    require(all(a['passed'] for a in result.values()), 'METHOD_AXIOM_POLICY')
    return result


def read_approved(root, expected_digest, expected_binding, budget, *, installation=None):
    """The digest is host configuration, never read from the artifact itself."""
    selected = selected_root(root, code='OWNED_LIBRARY_INTEGRITY')
    root = selected[0]
    path = selected_path(root / 'manifest.json', code='OWNED_LIBRARY_INTEGRITY')
    with path.open('rb') as stream:
        raw = stream.read(METADATA_LIMITS.bytes+1)
    require(type(expected_digest) is str and HASH.fullmatch(expected_digest)
            and raw_digest(raw) == expected_digest, 'OWNED_LIBRARY_APPROVAL')
    metadata = _validate_metadata(decode(raw, METADATA_LIMITS))
    if installation is not None:
        expected_binding = binding(installation, metadata['binding']['modules'],
                                   metadata['binding']['method_audits'])
    require(metadata['binding'] == expected_binding, 'OWNED_LIBRARY_BINDING')
    require({p.name for p in root.iterdir()} == {'manifest.json','objects'},
            'OWNED_LIBRARY_INTEGRITY')
    _object_inventory(root/'objects', metadata['objects'], budget.tick)
    require(selected_root(root, code='OWNED_LIBRARY_INTEGRITY') == selected, 'OWNED_LIBRARY_INTEGRITY')
    return metadata


def read_approved_catalog(root, expected_digest):
    """Read a host-pinned map from exact recipe bindings to owned library manifests."""
    selected = selected_root(root, code='OWNED_LIBRARY_APPROVAL')
    root = selected[0]
    path = selected_path(root / 'catalog.json', code='OWNED_LIBRARY_APPROVAL')
    with path.open('rb') as stream:
        raw = stream.read(METADATA_LIMITS.bytes + 1)
    require(type(expected_digest) is str and HASH.fullmatch(expected_digest) and
            raw_digest(raw) == expected_digest, 'OWNED_LIBRARY_APPROVAL')
    catalog = decode(raw, METADATA_LIMITS)
    require(type(catalog) is dict and set(catalog) == {'format', 'libraries'} and
            catalog['format'] == CATALOG_FORMAT and type(catalog['libraries']) is dict and
            0 < len(catalog['libraries']) <= 1024, 'OWNED_LIBRARY_APPROVAL')
    require(all(HASH.fullmatch(binding_pin) and type(manifest_pin) is str and HASH.fullmatch(manifest_pin)
                for binding_pin, manifest_pin in catalog['libraries'].items()), 'OWNED_LIBRARY_APPROVAL')
    require(selected_root(root, code='OWNED_LIBRARY_APPROVAL') == selected, 'OWNED_LIBRARY_APPROVAL')
    return root, catalog['libraries']


@dataclass
class LibraryUse:
    records: list
    audits: dict
    receipt: dict
    _root: Path
    _metadata: dict


def clear_libraries(installation):
    for entry in getattr(installation, '_owned_libraries', {}).values():
        entry['temporary'].cleanup()
    installation._owned_libraries = {}


@contextmanager
def owned_library(installation, modules, methods, budget):
    """Reuse only a whole verified cohort within an approved environment lease."""
    require(installation._session_depth > 0, 'OWNED_LIBRARY_SESSION_REQUIRED')
    budget.tick()
    selected_sources = _source_root(installation)
    expected = binding(installation, modules, methods)
    key = raw_digest(canonical(expected, METADATA_LIMITS))
    libraries = installation._owned_libraries
    previous = installation.library_cache
    entry = libraries.get(key)
    origin = 'local-cohort-reuse'

    def verify_cohort():
        _same_sources(installation, selected_sources)
        require(selected_root(installation.library_cache, code='OWNED_LIBRARY_INTEGRITY') == entry['selection'],
                'OWNED_LIBRARY_INTEGRITY', 'Compiler import directory changed')
        _object_inventory(entry['root'], entry['metadata']['objects'], budget.tick)
        _require_current_cohort_binding(installation, entry['metadata']['binding'], expected)
        _same_sources(installation, selected_sources)

    try:
        if entry is None:
            temporary = tempfile.TemporaryDirectory(prefix='scicert-owned-library-')
            selection = selected_root(temporary.name, code='OWNED_LIBRARY_INTEGRITY')
            root = selection[0]
            entry = {'temporary':temporary, 'root':root, 'selection':selection}
            installation.library_cache = root
            approved = installation._approved_owned_library
            catalog = installation._approved_owned_catalog
            if catalog is not None:
                catalog_root, pins = catalog
                pin = pins.get(key)
                require(pin is not None, 'OWNED_LIBRARY_APPROVAL', 'No approved import cohort for this recipe')
                approved = (catalog_root / pin.removeprefix('sha256:'), pin)
                selected = read_approved(*approved, expected, budget)
            else:
                selected = (read_approved(*approved, None, budget, installation=installation)
                            if approved is not None else None)
            covers = selected is not None and set(modules) <= set(selected['binding']['modules']) \
                and set(methods) <= set(selected['binding']['method_audits'])
            if covers:
                metadata = selected
                for module in metadata['binding']['modules']:
                    target = selected_path(root/object_name(module), code='OWNED_LIBRARY_INTEGRITY', allow_missing=True)
                    target.parent.mkdir(parents=True, exist_ok=True)
                    original = selected_path(Path(approved[0])/'objects'/object_name(module),
                                             code='OWNED_LIBRARY_INTEGRITY')
                    shutil.copyfile(original, target)
                read_approved(approved[0], approved[1], metadata['binding'], budget)
                origin = 'host-pinned-import'
            else:
                rows, objects, measurements = [], {}, []
                for module in modules:
                    budget.tick()
                    _same_sources(installation, selected_sources)
                    owned_source_path(selected_sources[0], module)
                    selected_path(root/object_name(module), code='OWNED_LIBRARY_INTEGRITY', allow_missing=True)
                    record = installation.compile(module, timeout=installation.remaining_timeout(budget))
                    require(record['accepted'], 'METHOD_KERNEL_REJECTED', record['diagnostics'][-4000:])
                    measurement = record.pop('execution_sha256', None)
                    if measurement is not None:
                        measurements.append(measurement)
                    target = selected_path(root/object_name(module), code='OWNED_LIBRARY_INTEGRITY', allow_missing=True)
                    objects[module] = {'bytes':target.lstat().st_size, 'sha256':record['object_sha256']}
                    row = {k:v for k,v in record.items() if k != 'diagnostics'}
                    row['diagnostics_b64'] = base64.b64encode(record['diagnostics'].encode('utf-8')).decode('ascii')
                    rows.append(row)
                metadata = _validate_metadata({'format':FORMAT, 'binding':expected,
                                               'objects':objects, 'compilations':rows})
                entry['compiler_measurements'] = measurements
                origin = 'fresh-local-build'
            entry['metadata'] = metadata
            entry['build_origin'] = origin
            entry['host_pin'] = approved[1] if origin == 'host-pinned-import' else None
            # Publication remains provisional until the outer environment lease
            # commits. A lease failure clears every cohort, including this one.
            libraries[key] = entry
        else:
            installation.library_cache = entry['root']
        metadata = entry['metadata']
        require(all(r['compiler'] == installation.version for r in metadata['compilations']),
                'OWNED_LIBRARY_BINDING')
        verify_cohort()
        receipt = {'format':FORMAT, 'binding_sha256':raw_digest(canonical(metadata['binding'], METADATA_LIMITS)),
                   'requested_binding_sha256':key,
                   'manifest_sha256':raw_digest(canonical(metadata, METADATA_LIMITS)),
                   'origin':origin, 'modules':len(metadata['binding']['modules']),
                   'requested_modules':len(modules),
                   'build_origin':entry['build_origin'],
                   'fresh_compilations':len(modules) if origin == 'fresh-local-build' else 0,
                   'compiled_imports_in_tcb':True, 'input_proof_reused':False,
                   'host_pin':entry['host_pin']}
        if installation.compiler_measurements is not None:
            receipt['compiler_execution_sha256s'] = (entry['compiler_measurements'] if origin == 'fresh-local-build' else [])
        yield LibraryUse(_records(metadata, origin), _audits(metadata), receipt,
                         entry['root'], copy.deepcopy(metadata))
        verify_cohort()
    except BaseException as exc:
        # Input proofs are never cached. An expected input rejection therefore
        # does not invalidate an independent method cohort, but that cohort may
        # survive only after its complete immutable identity is checked again.
        preserve = (isinstance(exc, VerificationError) and exc.code == 'INPUT_KERNEL_REJECTED'
                    and entry is not None and 'metadata' in entry)
        if preserve:
            try:
                verify_cohort()
            except BaseException as integrity_exc:
                libraries.pop(key, None)
                entry['temporary'].cleanup()
                if isinstance(integrity_exc, OSError):
                    raise VerificationError(
                        'OWNED_LIBRARY_INTEGRITY', type(integrity_exc).__name__) from integrity_exc
                raise
        else:
            libraries.pop(key, None)
            if entry is not None:
                entry['temporary'].cleanup()
        if isinstance(exc, OSError):
            raise VerificationError('OWNED_LIBRARY_INTEGRITY', type(exc).__name__) from exc
        raise
    finally:
        installation.library_cache = previous


def build_library(installation, modules, methods, destination, budget=None):
    """Host operation: build/export a recipe; exporting never grants approval."""
    budget = budget or Budget(Limits(seconds=600))
    destination = selected_path(destination, directory=True, code='OWNED_LIBRARY_OUTPUT_EXISTS', allow_missing=True)
    require(not destination.exists() and not destination.is_symlink(), 'OWNED_LIBRARY_OUTPUT_EXISTS')
    with installation.session(budget), owned_library(installation, modules, methods, budget) as use:
        require(not destination.resolve().is_relative_to(use._root.resolve()),
                'OWNED_LIBRARY_OUTPUT_EXISTS', 'An export must be outside its active import directory')
        destination.mkdir(parents=True)
        shutil.copytree(use._root, destination/'objects')
        raw = canonical(use._metadata, METADATA_LIMITS)
        (destination/'manifest.json').write_bytes(raw)
        read_approved(destination, raw_digest(raw), use._metadata['binding'], budget)
        result = {**use.receipt, 'artifact_manifest_sha256':raw_digest(raw),
                  'host_authorization_established':False, 'production_admitted':False}
    return result


def retain_library(installation, use, store, budget):
    """Capture the exact owned import cohort while its environment lease is active."""
    from .store import StoredAttachments

    manifest = canonical(use._metadata, METADATA_LIMITS)
    pin = use.receipt['manifest_sha256']
    require(raw_digest(manifest) == pin, 'OWNED_LIBRARY_BINDING')
    retained = StoredAttachments(store)
    if pin in retained:
        return
    for module in use._metadata['binding']['modules']:
        object_path = Path(object_name(module))
        source = use._metadata['binding']['sources'][module]
        obj = use._metadata['objects'][module]
        for path, expected, maximum in (
            (owned_source_path(installation.sources, module, code='OWNED_LIBRARY_INTEGRITY'), source, MAX_SOURCE_BYTES),
            (selected_path(use._root / object_path, code='OWNED_LIBRARY_INTEGRITY'), obj['sha256'], obj['bytes']),
        ):
            budget.tick()
            if expected not in retained:
                with path.open('rb') as stream:
                    raw = stream.read(maximum + 1)
                require(len(raw) <= maximum and raw_digest(raw) == expected, 'OWNED_LIBRARY_INTEGRITY')
                store.put_attachment(raw)
    store.put_attachment(manifest)
