"""Publish pristine original-based inputs for an approved bounded manuscript comparison."""

from contextlib import contextmanager
from dataclasses import dataclass
from io import BytesIO
import json
import os
from pathlib import Path
import re
import stat
from tempfile import TemporaryDirectory

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.lean_imports import _clean_lean
from ..policy.trust_snapshot import read_trust_snapshot
from .formal_manuscript_kernel import prepare_manuscript_kernel
from .geolean_handoff_common import LIMITS, original_reader
from .published_originals import (
    PublishedOriginals, _directory_entries, _file_identity, _open_original, _require_same_entries, open_publication,
    validate_file_inventory,
    write_publication,
)
from .soundness_review import REVIEW_MODULE as _ORIGINAL_BINDING_MODULE, _BINDING
from .workload_measurement import _digest


MANIFEST = "manuscript-kernel-inputs.json"
PUBLICATION = "scicert-formal-manuscript-kernel-inputs/1"
_CODE = "FORMAL_MANUSCRIPT_STAGE"
_DEFINITIONS = "SciCertManuscriptDefinitions"
_SUBMISSION = "SciCertManuscriptSubmission"
_INDEPENDENT = "SciCertManuscriptIndependent"
_AUDIT = "SciCertManuscriptAudit"
_MODULES = (_DEFINITIONS, _SUBMISSION, _INDEPENDENT, _AUDIT)
_IMPORTS = {
    _DEFINITIONS: ("Init",),
    _SUBMISSION: (_DEFINITIONS,),
    _INDEPENDENT: (_SUBMISSION,),
    _AUDIT: ("Lean", _INDEPENDENT),
}
_UNAPPROVED_HEADER = re.compile(r"\b(?:import|prelude)\b")
_UNAPPROVED_SYNTAX = re.compile(
    r"\b(?:axiom|constant|unsafe|partial|elab|elab_rules|commandElab|macro|macro_rules|syntax|"
    r"run_cmd|run_tac|initialize|builtin_initialize|set_option|attribute|notation|infix|infixl|infixr|"
    r"postfix|prefix|sorry|admit|native_decide|skipKernelTC)\b|@\[|\bSciCertManuscript\w*|\bSciCert\.(?:W36|Manuscript)\w*"
)
_ALLOWED_DIAGNOSTIC = re.compile(r"^#print\s+axioms\s+[A-Za-z_][A-Za-z0-9_.]*$")


def _checked_fragment(raw):
    """Admit the bounded proof fragments without their own import or elaborator scope."""
    checked = _clean_lean(raw)
    require(not _UNAPPROVED_HEADER.search(checked), _CODE + "_IMPORT_SCOPE")
    require(not _UNAPPROVED_SYNTAX.search(checked), _CODE + "_FRAGMENT_SCOPE")
    for line in checked.splitlines():
        line = line.strip()
        if line.startswith("#"):
            require(_ALLOWED_DIAGNOSTIC.fullmatch(line), _CODE + "_DIAGNOSTIC_SCOPE")
    return raw


def _module_source(module, parts):
    header = "".join(f"import {name}\n" for name in _IMPORTS[module]).encode("ascii")
    return b"\n\n".join((header, *parts)) + b"\n"


def _binding(module, role):
    return (_BINDING.replace(_ORIGINAL_BINDING_MODULE, module)
            .replace("SciCert.W36Binding", f"SciCert.Manuscript{role}Binding")
            .replace("#scicert_bind_statement", f"#scicert_manuscript_{role.lower()}"))


_DEFINITION_ORIGIN = """
namespace SciCert.ManuscriptDefinitionOrigin
open Lean Elab Command

elab "#scicert_manuscript_definition " name:ident : command => do
  let environment ← getEnv
  let some (.defnInfo _) := environment.find? name.getId
    | throwError "expected an original manuscript definition"
  let some selected := environment.getModuleIdx? `SciCertManuscriptDefinitions
    | throwError "missing original manuscript definitions module"
  unless environment.getModuleIdxFor? name.getId == some selected do
    throwError "definition does not originate in the selected manuscript definitions module"
end SciCert.ManuscriptDefinitionOrigin
"""


def _audit_source(plan):
    lines = [_binding(_SUBMISSION, "Submission"), _binding(_INDEPENDENT, "Independent"), _DEFINITION_ORIGIN]
    for row in plan["definition_sources"]:
        lines.append(f"#scicert_manuscript_definition {row['declaration']}")
    exact_types = []
    targets = [("challenge", plan["challenge"]), *(("claim:" + role, row) for role, row in plan["claims"].items())]
    for index, (role, row) in enumerate(targets):
        expression = json.dumps(row["expected_type"], ensure_ascii=False)
        submission = f"SciCertManuscriptExact.Submission{index}"
        independent = f"SciCertManuscriptExact.Independent{index}"
        lines.extend((
            f"#scicert_manuscript_submission {expression} to {row['candidate_declaration']} as {submission}",
            f"#scicert_manuscript_independent {expression} to {row['comparison_declaration']} as {independent}",
        ))
        exact_types.append({"role": role, "submission": submission, "independent": independent})
    names = [*plan["named_axiom_audits"], *(row[key] for row in exact_types for key in ("submission", "independent"))]
    require(len(names) == len(set(names)), _CODE + "_AUDIT_ROSTER")
    lines.extend(f"#print axioms {name}" for name in names)
    return _module_source(_AUDIT, (("\n".join(lines) + "\n").encode("utf-8"),)), exact_types, names


def _kernel_inputs(selection, *, adopted_digest, plan_sha256, trust_raw, trust_sha256, original, now, max_age):
    prepared = prepare_manuscript_kernel(
        selection, adopted_digest=adopted_digest, trust_raw=trust_raw, trust_sha256=trust_sha256, original=original,
        now=now, max_age=max_age,
    )
    require(plan_sha256 == prepared["plan_sha256"], _CODE + "_PLAN")
    plan = prepared["plan"]
    trust = read_trust_snapshot(BytesIO(trust_raw), error_code=_CODE + "_TRUST")
    blocked = trust.withdrawn | trust.advisories
    require(plan_sha256 not in blocked, _CODE + "_RESTRICTED")
    contents = {plan_sha256: canonical(plan, LIMITS)}
    read = original_reader(original, blocked, prefix=_CODE)

    def opened(reference):
        pin, size = reference["sha256"], reference["bytes"]
        raw = read(pin, size)
        require(len(raw) == size, _CODE + "_SOURCE")
        contents[pin] = _checked_fragment(raw)
        return raw

    definitions = tuple(opened(row["source"]) for row in plan["definition_sources"])
    submission = opened(plan["candidate_source"])
    independent = opened(plan["independent_comparison_source"])
    audit, exact_types, names = _audit_source(plan)
    module_bytes = {
        _DEFINITIONS: _module_source(_DEFINITIONS, definitions),
        _SUBMISSION: _module_source(_SUBMISSION, (submission,)),
        _INDEPENDENT: _module_source(_INDEPENDENT, (independent,)),
        _AUDIT: audit,
    }
    modules = {}
    for name in _MODULES:
        raw = module_bytes[name]
        pin = raw_digest(raw)
        require(pin not in contents, _CODE + "_MODULE_ALIAS")
        require(pin not in blocked, _CODE + "_RESTRICTED")
        contents[pin] = raw
        modules[name] = {"source": {"sha256": pin, "bytes": len(raw)}, "imports": list(_IMPORTS[name])}
    files = {pin: {"path": "objects/" + pin.removeprefix("sha256:"), "sha256": pin, "bytes": len(raw)}
             for pin, raw in sorted(contents.items())}
    validate_file_inventory(files, max_files=80, max_file_bytes=LIMITS.bytes, total_limit=4 * LIMITS.bytes,
                            diagnostic_prefix=_CODE)
    invocations = [
        {"module": name, "arguments": ["-D", "debug.skipKernelTC=false", "-o", name + ".olean", name + ".lean"],
         "output_roles": {"object": name + ".olean", "stdout": name + ".stdout", "stderr": name + ".stderr",
                          "imports": name + ".imports.json", "execution": name + ".execution.json"}}
        for name in _MODULES
    ]
    manifest = {
        "format": PUBLICATION, "status": "PRISTINE_COMPARISON_INPUTS_STAGED",
        "selection_sha256": adopted_digest, "plan_sha256": plan_sha256,
        "candidate": prepared["candidate"], "approved_kernel_sha256": prepared["approval_sha256"],
        "environment": {"sha256": plan["proof_environment_sha256"],
                        "compiler_sha256": plan["compiler_sha256"], "compiler_relative_path": "toolchain/bin/lean",
                        "sysroot_relative_path": "toolchain", "local_import_roots": ["fresh-workspace"],
                        "inherit_host_imports": False, "package_libraries": []},
        "modules": modules, "invocations": invocations,
        "exact_type_declarations": exact_types, "named_axiom_audits": names,
        "allowed_axioms": plan["allowed_axioms"], "unresolved_claims": plan["unresolved_claims"],
        "kernel_checked": False, "compiler_executed": False, "scientific_use_authorized": False, "files": files,
    }
    encoded = canonical(manifest, LIMITS)
    require(raw_digest(encoded) not in blocked, _CODE + "_RESTRICTED")
    return manifest, contents


def publish_manuscript_kernel_inputs(selection, *, adopted_digest, plan_sha256, output,
                                     trust_raw, trust_sha256, original, now, max_age):
    """Write original sources and deterministic verifier inputs to a new local publication."""
    manifest, contents = _kernel_inputs(
        selection, adopted_digest=adopted_digest, plan_sha256=plan_sha256, trust_raw=trust_raw,
        trust_sha256=trust_sha256, original=original, now=now, max_age=max_age,
    )
    write_publication(output, MANIFEST, canonical(manifest, LIMITS), contents, manifest["files"])
    return manifest


def _reopen_inputs(publication, *, publication_sha256, selection, adopted_digest, plan_sha256,
                   trust_raw, trust_sha256, original, now, max_age):
    require(_digest(publication_sha256), _CODE + "_PUBLICATION_PIN")
    with open_publication(publication, MANIFEST, manifest_limit=LIMITS.bytes,
                          diagnostic_prefix=_CODE + "_PUBLICATION") as (raw, directory):
        require(raw_digest(raw) == publication_sha256, _CODE + "_PUBLICATION_PIN")
        manifest, expected = _kernel_inputs(
            selection, adopted_digest=adopted_digest, plan_sha256=plan_sha256, trust_raw=trust_raw,
            trust_sha256=trust_sha256, original=original, now=now, max_age=max_age,
        )
        require(raw == canonical(manifest, LIMITS), _CODE + "_PUBLICATION_RECONSTRUCTION")
        archive = PublishedOriginals(directory, manifest["files"], max_file_bytes=LIMITS.bytes,
                                     diagnostic_prefix=_CODE + "_PUBLICATION")
        require(all(archive.read(pin) == content for pin, content in expected.items()),
                _CODE + "_PUBLICATION_ORIGINALS")
        archive.verify_remaining()
    return manifest, expected


def reopen_manuscript_kernel_inputs(publication, **selection):
    """Reconstruct the entire selected package from independently selected originals."""
    manifest, originals = _reopen_inputs(publication, **selection)
    return manifest, {name: originals[mod["source"]["sha256"]] for name, mod in manifest["modules"].items()}


@dataclass(frozen=True)
class ManuscriptKernelWorkspace:
    """A private source-only workspace for a future verifier-owned invocation."""

    root: Path
    publication_sha256: str
    _manifest_raw: bytes
    _identity: tuple[int, int]
    _source_identities: tuple[tuple[str, tuple[int, ...]], ...]
    plan_bytes: bytes

    @property
    def manifest(self):
        return decode(self._manifest_raw, LIMITS)

    def require_pristine(self):
        """Refuse a relocated workspace, replaced originals or preexisting output."""
        self.require_inputs({})

    def require_inputs(self, compiled):
        """Verify the original sources and only the explicitly measured prior outputs."""
        code = _CODE + "_WORKSPACE"
        require(type(compiled) is dict and compiled.keys() <= self.manifest["modules"].keys(), code + "_OUTPUTS")
        try:
            directory = os.open(self.root, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC)
        except OSError as error:
            raise VerificationError(code, "The selected manuscript workspace became unavailable") from error
        try:
            identity = os.fstat(directory)
            require((identity.st_dev, identity.st_ino) == self._identity and identity.st_uid == os.getuid()
                    and stat.S_IMODE(identity.st_mode) == 0o700, code)
            sources = {name + ".lean": row["source"] for name, row in self.manifest["modules"].items()}
            inputs = {**sources, **{name + ".olean": value for name, value in compiled.items()}}
            metadata = _directory_entries(directory, inputs.keys(), code)
            for name, ref in inputs.items():
                entry = metadata[name]
                mode = stat.S_IMODE(entry.st_mode)
                safe_mode = mode == 0o600 if name in sources else not (mode & 0o7022)
                require(entry.st_size == ref["bytes"] and entry.st_uid == os.getuid() and safe_mode,
                        code + "_SOURCE", name)
                with _open_original(directory, name, entry, code) as original:
                    raw = original.read(ref["bytes"] + 1)
                require(len(raw) == ref["bytes"] and raw_digest(raw) == ref["sha256"], code + "_SOURCE", name)
            require(all(_file_identity(metadata[name]) == identity for name, identity in self._source_identities),
                    code + "_SOURCE")
            _require_same_entries(directory, metadata, code)
        finally:
            os.close(directory)


@contextmanager
def manuscript_kernel_workspace(publication, *, publication_sha256, selection, adopted_digest, plan_sha256,
                                trust_raw, trust_sha256, original, now, max_age):
    """Materialize a selected package in a private verified workspace with fresh output slots."""
    manifest, originals = _reopen_inputs(
        publication, publication_sha256=publication_sha256, selection=selection, adopted_digest=adopted_digest,
        plan_sha256=plan_sha256, trust_raw=trust_raw, trust_sha256=trust_sha256, original=original, now=now,
        max_age=max_age,
    )
    with TemporaryDirectory(prefix="scicert-manuscript-kernel-") as directory:
        root = Path(directory).resolve(strict=True)
        root.chmod(0o700)
        identity = root.stat()
        for name in _MODULES:
            raw = originals[manifest["modules"][name]["source"]["sha256"]]
            descriptor = os.open(root / (name + ".lean"), os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
            with os.fdopen(descriptor, "wb") as stream:
                os.fchmod(stream.fileno(), 0o600)
                stream.write(raw)
        sources = tuple(
            (name + ".lean", _file_identity((root / (name + ".lean")).lstat())) for name in _MODULES
        )
        workspace = ManuscriptKernelWorkspace(root, publication_sha256, canonical(manifest, LIMITS),
                                              (identity.st_dev, identity.st_ino), sources, originals[plan_sha256])
        workspace.require_pristine()
        yield workspace
