"""Fresh, statement-bound Lean execution for the W36 soundness review.

This is a bounded technical audit, not independent review or scientific
qualification. Caller-supplied receipts are deliberately not accepted: the
selected host installation must compile the exact artifact and a new theorem
whose type is the complete declared statement.
"""
from __future__ import annotations

from contextlib import nullcontext
from copy import deepcopy
from pathlib import Path
import json
import re
import subprocess
import tempfile
from time import monotonic
from typing import Any, Mapping

from ..core.budget import Budget, Limits
from ..core.codec import raw_digest
from ..core.errors import VerificationError, require
from ..core.lean_audit import ALLOWED, axiom_reports
from ..core.lean_bridge import require_compiler_success
from ..core.lean_imports import source_imports
from ..core.owned_library import MODULE as OWNED_MODULE, ordered_imports, owned_library
from ..core.proof_environment import file_hash


FORMAT = "scicert-w36-statement-review/0.1"
STATEMENT_RESULT_FORMAT = "scicert-w36-statement-review-result/0.2"
LEGACY_STATEMENT_RESULT = "scicert-w36-statement-review-result/0.1"
STANDARD_AXIOMS = ALLOWED
WRAPPER = "SciCertW36StatementBinding"
REVIEW_MODULE = "SciCertW36Original"
_FIELDS = {
    "format", "candidate", "artifact", "statement",
    "checker_sha256", "environment_sha256",
}
_LEAN_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*")
_BINDING = """
namespace SciCert.W36Binding
open Lean Elab Command Term

def bind (statement : String) (theoremName : Name) (wrapperName : Name) : CommandElabM Unit := do
  let environment ← getEnv
  let some (.thmInfo info) := environment.find? theoremName
    | throwError "unknown theorem or declaration is not a theorem: {theoremName}"
  let some originalModule := environment.getModuleIdx? `SciCertW36Original
    | throwError "missing original review module"
  unless environment.getModuleIdxFor? theoremName == some originalModule do
    throwError "theorem {theoremName} is not declared by the original review artifact"
  let statementSyntax ← match Parser.runParserCategory environment `term statement with
    | Except.ok parsed => pure parsed
    | Except.error message => throwError "statement parse failed: {message}"
  let statementType ← liftTermElabM do
    let statementType ← elabType statementSyntax
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars statementType
  let levels := info.levelParams.map Level.param
  let declaration := Declaration.thmDecl {
    name := wrapperName
    levelParams := info.levelParams
    type := statementType
    value := mkConst theoremName levels
  }
  liftCoreM <| addDecl declaration

elab "#scicert_bind_statement " statement:str " to " theoremName:ident " as " wrapperName:ident : command => do
  bind statement.getString theoremName.getId wrapperName.getId
end SciCert.W36Binding
"""


def _digest(value: Any, code: str) -> None:
    require(
        type(value) is str
        and re.fullmatch(r"sha256:[0-9a-f]{64}", value) is not None,
        code,
    )


def _candidate(value: Any) -> None:
    require(
        type(value) is dict
        and set(value) == {
            "source_digest", "build_digest", "registry_digest", "profile_digests",
        },
        "W36_CANDIDATE_FIELDS",
    )
    for field in ("source_digest", "build_digest", "registry_digest"):
        _digest(value[field], "W36_CANDIDATE_IDENTITY")
    require(
        type(value["profile_digests"]) is dict and value["profile_digests"],
        "W36_CANDIDATE_PROFILES",
    )
    for identity in value["profile_digests"].values():
        _digest(identity, "W36_CANDIDATE_PROFILE_IDENTITY")


def _audit(diagnostics: str, theorem: str) -> frozenset[str]:
    reports = axiom_reports(diagnostics, theorem)
    require(len(reports) == 1, "W36_AXIOM_AUDIT_MISSING", theorem)
    return reports[0]


def _statement_wrapper(theorem: str, expression: str) -> bytes:
    statement_literal = json.dumps(expression, ensure_ascii=False)
    return (
        f"import Lean\nimport {REVIEW_MODULE}\n\n"
        + _BINDING
        + f"\n#scicert_bind_statement {statement_literal} to {theorem} as {WRAPPER}\n"
        + f"#print axioms {theorem}\n#print axioms {WRAPPER}\n"
    ).encode("utf-8")


def _run_statement_compiler(installation, arguments, *, cwd, imports, budget, failure_code):
    budget.tick()
    remaining = budget.limits.seconds - (monotonic() - budget.started)
    require(remaining > 0, "TIME_LIMIT")
    try:
        process, _ = installation.run_compiler(
            installation.proof_command("-D", "debug.skipKernelTC=false", *arguments),
            cwd=cwd,
            timeout=remaining,
            kind="statement-review",
            local_imports=imports,
        )
    except subprocess.TimeoutExpired as error:
        raise VerificationError("TIME_LIMIT", "W36 Lean statement audit exceeded its budget") from error
    diagnostics = process.stdout + process.stderr
    require_compiler_success(process.returncode, diagnostics, failure_code)
    return diagnostics


def audit_soundness_statement(
    value: Any,
    *,
    expected_candidate: Any,
    artifacts: Mapping[str, bytes],
    installation: Any,
    allowed_axioms: frozenset[str] = STANDARD_AXIOMS,
) -> dict[str, Any]:
    """Compile an exact artifact and bind its theorem to the stated proposition.

    The artifact, candidate, checker, and environment identities are checked by
    the host. The generated wrapper makes the kernel check definitional equality
    between a theorem declared by that artifact and ``statement.expression``.
    ``#print axioms`` on both declarations audits their transitive axioms.
    The host supplies the artifact and selects the approved installation.
    """
    require(type(value) is dict and set(value) == _FIELDS, "W36_REVIEW_FIELDS")
    require(value["format"] == FORMAT, "W36_REVIEW_FORMAT")
    _candidate(value["candidate"])
    require(
        type(expected_candidate) is dict and value["candidate"] == expected_candidate,
        "W36_STALE_CANDIDATE",
    )

    artifact = value["artifact"]
    require(
        type(artifact) is dict and set(artifact) == {"path", "sha256"},
        "W36_ARTIFACT_FIELDS",
    )
    relative = artifact["path"]
    require(
        type(relative) is str and relative and not Path(relative).is_absolute()
        and ".." not in Path(relative).parts and Path(relative).suffix == ".lean",
        "W36_ARTIFACT_PATH",
    )
    _digest(artifact["sha256"], "W36_ARTIFACT_IDENTITY")
    require(isinstance(artifacts, Mapping), "W36_ARTIFACTS_REQUIRED")
    source = artifacts.get(relative)
    require(type(source) is bytes, "W36_ARTIFACT_MISSING")
    require(raw_digest(source) == artifact["sha256"], "W36_STALE_ARTIFACT")
    require(0 < len(source) <= 1_048_576, "W36_ARTIFACT_LIMIT")

    statement = value["statement"]
    require(
        type(statement) is dict
        and set(statement) == {"name", "expression", "sha256"},
        "W36_STATEMENT_FIELDS",
    )
    theorem = statement["name"]
    expression = statement["expression"]
    require(
        type(theorem) is str and _LEAN_NAME.fullmatch(theorem) is not None
        and theorem != WRAPPER,
        "W36_THEOREM_NAME",
    )
    require(
        type(expression) is str and 0 < len(expression) <= 65_536
        and "\x00" not in expression,
        "W36_STATEMENT_EXPRESSION",
    )
    _digest(statement["sha256"], "W36_STATEMENT_IDENTITY")
    require(
        raw_digest(expression.encode("utf-8")) == statement["sha256"],
        "W36_STATEMENT_BINDING",
    )
    _digest(value["checker_sha256"], "W36_CHECKER_IDENTITY")
    _digest(value["environment_sha256"], "W36_ENVIRONMENT_IDENTITY")
    require(type(allowed_axioms) is frozenset, "W36_AXIOM_POLICY")

    # These are measured from the selected installation, never accepted from a
    # review receipt. The session verifies the complete pinned environment both
    # before and after execution and rejects a changed compiler/dependency root.
    require(
        installation.compiler_digest == value["checker_sha256"],
        "W36_CHECKER_MISMATCH",
    )
    require(
        installation.proof_environment.identity == value["environment_sha256"],
        "W36_ENVIRONMENT_MISMATCH",
    )
    try:
        source_text = source.decode("utf-8")
    except UnicodeDecodeError as error:
        raise VerificationError("W36_ARTIFACT_ENCODING", "Lean source must be UTF-8") from error
    # The admitted artifact and statement cannot define elaborators or invoke
    # host commands that disable checking or terminate/fabricate the audit.
    for marker in (
        "skipKernelTC", "#eval", "#exit", "run_cmd", "run_tac",
        "elab_rules", "commandElab", "macro_rules", "macro", "syntax", "elab",
        "#scicert_bind_statement", WRAPPER,
    ):
        require(marker not in source_text, "W36_UNSAFE_ARTIFACT", marker)
        require(marker not in expression, "W36_UNSAFE_STATEMENT", marker)
    imports = source_imports(source)
    owned_roots = tuple(name for name in imports if name == "SciCert" or name.startswith("SciCert."))
    require(REVIEW_MODULE not in imports, "W36_ARTIFACT_IMPORTS")
    wrapper = _statement_wrapper(theorem, expression)
    budget = Budget(Limits(seconds=installation.timeout))
    with installation.session(budget):
        modules = ordered_imports(installation, owned_roots, budget)
        cohort = owned_library(installation, modules, (), budget) if modules else nullcontext()
        with cohort as library, tempfile.TemporaryDirectory(prefix="scicert-w36-review-") as directory:
            root = Path(directory)
            original = root / f"{REVIEW_MODULE}.lean"
            artifact_object = original.with_suffix(".olean")
            audit_source = root / "SoundnessReview.lean"
            original.write_bytes(source)
            audit_source.write_bytes(wrapper)
            local_imports = (installation.library_cache,) if library is not None else ()
            _run_statement_compiler(
                installation, ("-o", artifact_object.name, original.name),
                cwd=root, imports=local_imports, budget=budget,
                failure_code="W36_ARTIFACT_COMPILATION_REJECTED",
            )
            require(artifact_object.is_file() and not artifact_object.is_symlink(),
                    "W36_ARTIFACT_OBJECT_MISSING")
            expected_files = {original, artifact_object, audit_source}
            require(set(root.iterdir()) == expected_files, "W36_ARTIFACT_OBJECT_LAYOUT")
            require(all(path.is_file() and not path.is_symlink() for path in expected_files)
                    and original.read_bytes() == source and audit_source.read_bytes() == wrapper,
                    "W36_COMPILATION_CHANGED")
            object_sha256 = file_hash(artifact_object, tick=budget.tick)
            diagnostics = _run_statement_compiler(
                installation, (audit_source.name,), cwd=root, imports=(root, *local_imports),
                budget=budget, failure_code="W36_STATEMENT_PROOF_REJECTED",
            )
            require(set(root.iterdir()) == expected_files
                    and all(path.is_file() and not path.is_symlink() for path in expected_files)
                    and original.read_bytes() == source and audit_source.read_bytes() == wrapper
                    and file_hash(artifact_object, tick=budget.tick) == object_sha256, "W36_COMPILATION_CHANGED")
            require(ordered_imports(installation, owned_roots, budget) == modules, "W36_ARTIFACT_IMPORTS")
            compilation = {
                "module": REVIEW_MODULE,
                "object_sha256": object_sha256,
                "owned_library_manifest_sha256": library.receipt["manifest_sha256"] if library else None,
                "owned_modules": {
                    row["module"]: {key: row[key] for key in ("source_sha256", "object_sha256")}
                    for row in (library.records if library else ())
                },
            }
        theorem_axioms = _audit(diagnostics, theorem)
        wrapper_axioms = _audit(diagnostics, WRAPPER)
        require(
            theorem_axioms <= allowed_axioms and wrapper_axioms <= allowed_axioms,
            "W36_AXIOM_POLICY",
        )
        environment = installation.proof_environment.receipt()
        require(
            environment["manifest_sha256"] == value["environment_sha256"],
            "W36_ENVIRONMENT_RECEIPT",
        )

    return {
        "format": STATEMENT_RESULT_FORMAT,
        "candidate": deepcopy(value["candidate"]),
        "artifact": deepcopy(artifact),
        "statement": deepcopy(statement),
        "checker_sha256": installation.compiler_digest,
        "environment_sha256": environment["manifest_sha256"],
        "proof_environment": environment,
        "artifact_compilation": compilation,
        "wrapper_sha256": raw_digest(wrapper),
        "axioms": {
            theorem: sorted(theorem_axioms),
            WRAPPER: sorted(wrapper_axioms),
        },
        "execution": {
            "exit_code": 0,
            "skipped": False,
            "fresh_process": True,
        },
        "statement_binding": "EXACT_DEFINITIONAL_TYPE_ASCRIPTION",
        "theorem_dependency_closure_checked": True,
        "executable_checks_run": True,
        "native_kernel_checked": True,
        "independent_review_established": False,
        "information_flow_audited": False,
        "authority_boundaries_audited": False,
        "qualification_status": "NOT_QUALIFIED",
        "work_item_completed": False,
    }


COMPOSITE_FORMAT = "scicert-w36-boundary-review/0.1"
COMPOSITE_PROOFS = {
    "information_flow": (
        (
            "ScientificTerms",
            "proofs/semantic-bridge/scientific-ir/ScientificTerms.lean",
            (
                "SciCert.Scientific.denote_noninterference",
                "SciCert.Scientific.safe_noninterference",
            ),
        ),
        (
            "ScientificSubstitution",
            "proofs/semantic-bridge/scientific-ir/ScientificSubstitution.lean",
            ("SciCert.Scientific.substitution_preserves_policy",),
        ),
    ),
    "authority_boundaries": (
        (
            "CommonTests",
            "proofs/semantic-bridge/shared-framework/CommonTests.lean",
            (
                "SciCert.Scientific.Shared.legacy_effect_has_no_native_invariance_authority",
                "SciCert.Scientific.Shared.unknown_native_effect_has_no_invariance_authority",
                "SciCert.Scientific.Shared.native_declaration_cannot_hide_legacy",
                "SciCert.Scientific.Shared.native_declaration_checks_false_antecedent",
            ),
        ),
        (
            "RootTests",
            "proofs/semantic-bridge/scientific-roots/RootTests.lean",
            (
                "SciCert.Scientific.Roots.active_premise_is_declared",
                "SciCert.Scientific.Roots.conjunction_cannot_hide_physical_head",
                "SciCert.Scientific.Roots.implication_cannot_hide_physical_conclusion",
            ),
        ),
    ),
}


def audit_proof_boundaries(
    value: Any,
    *,
    expected_candidate: Any,
    backend: Any,
    budget: Any,
) -> dict[str, Any]:
    """Audit the scoped noninterference and authority proofs in the owned cohort.

    This reuses the model-graph backend's complete source/environment-bound
    library preparation. Every named theorem must occur in the compiler's own
    axiom diagnostics for its pinned source module; no review receipt or input
    verdict is reused. The result covers only the explicitly named proof scopes.
    """
    from ..core.budget import Budget
    from ..frontend.model_graph import (
        ModelGraphBackend,
        NATIVE_COHORT_MANIFEST,
        NATIVE_MODULES,
    )

    require(
        type(value) is dict
        and set(value) == {
            "format", "candidate", "cohort_sha256",
            "checker_sha256", "environment_sha256",
        },
        "W36_COMPOSITE_FIELDS",
    )
    require(value["format"] == COMPOSITE_FORMAT, "W36_COMPOSITE_FORMAT")
    _candidate(value["candidate"])
    require(
        type(expected_candidate) is dict and value["candidate"] == expected_candidate,
        "W36_STALE_CANDIDATE",
    )
    for field in ("cohort_sha256", "checker_sha256", "environment_sha256"):
        _digest(value[field], "W36_COMPOSITE_IDENTITY")
    require(
        value["candidate"]["profile_digests"].get("model-graph-native")
        == value["cohort_sha256"]
        == raw_digest(NATIVE_COHORT_MANIFEST.read_bytes()),
        "W36_COHORT_BINDING",
    )
    require(type(backend) is ModelGraphBackend, "W36_COMPOSITE_BACKEND")
    require(type(budget) is Budget, "W36_COMPOSITE_BUDGET")
    installation = backend.installation
    require(installation.compiler_digest == value["checker_sha256"], "W36_CHECKER_MISMATCH")
    require(
        installation.proof_environment.identity == value["environment_sha256"],
        "W36_ENVIRONMENT_MISMATCH",
    )
    require(backend.replay_cache is None, "W36_COMPOSITE_CACHE")
    require(backend._prepared is None, "W36_COMPOSITE_REUSED")
    root, _, _, _, _ = backend._cohort()
    with installation.session(budget):
        # Cached objects and their mutable JSON records are not independent
        # evidence. The complete cohort, including transitive imports, is fresh.
        library = backend._prepare(budget)
        records = library["method_compilations"]
        require(
            len(records) == NATIVE_MODULES
            and len({row.get("module") for row in records}) == NATIVE_MODULES,
            "W36_COMPOSITE_COHORT",
        )
        by_module = {row["module"]: row for row in records}
        reviews = {}
        for scope, modules in COMPOSITE_PROOFS.items():
            scoped = []
            for module, relative, theorem_names in modules:
                require(relative in library["source_hashes"], "W36_COMPOSITE_SOURCE")
                expected_source = raw_digest((root / relative).read_bytes())
                require(
                    library["source_hashes"][relative] == expected_source,
                    "W36_COMPOSITE_SOURCE",
                )
                row = by_module.get(module)
                require(
                    type(row) is dict
                    and row.get("outcome") == "ACCEPTED"
                    and row.get("exit_code") == 0
                    and row.get("source_sha256") == expected_source
                    and row.get("replay_cache_hit") is False,
                    "W36_COMPOSITE_COMPILATION",
                    module,
                )
                diagnostics = row.get("diagnostics")
                require(type(diagnostics) is str, "W36_AXIOM_AUDIT_MISSING", module)
                axioms = {}
                for theorem in theorem_names:
                    used = _audit(diagnostics, theorem)
                    require(used <= STANDARD_AXIOMS, "W36_AXIOM_POLICY", theorem)
                    axioms[theorem] = sorted(used)
                scoped.append({
                    "module": module,
                    "artifact": {"path": relative, "sha256": expected_source},
                    "axioms": axioms,
                })
            reviews[scope] = scoped
        environment = installation.proof_environment.receipt()
        require(
            library["proof_environment"]["manifest_sha256"]
            == environment["manifest_sha256"]
            == value["environment_sha256"],
            "W36_ENVIRONMENT_RECEIPT",
        )

    return {
        "format": "scicert-w36-boundary-review-result/0.1",
        "candidate": value["candidate"],
        "cohort_sha256": value["cohort_sha256"],
        "checker_sha256": installation.compiler_digest,
        "environment_sha256": environment["manifest_sha256"],
        "proof_environment": environment,
        "library": {
            "format": library["format"],
            "modules_compiled": len(records),
            "source_hashes": library["source_hashes"],
            "replay_cache": library["replay_cache"],
            "compiled_imports_in_tcb": True,
        },
        "reviews": reviews,
        "information_flow_audited": True,
        "authority_boundaries_audited": True,
        "audit_scope": "NAMED_NONINTERFERENCE_SUBSTITUTION_PREMISE_AND_PHYSICAL_AUTHORITY_PROOFS",
        "independent_review_established": False,
        "qualification_status": "NOT_QUALIFIED",
        "work_item_completed": False,
    }


ASSURANCE_FORMAT = "scicert-w36-assurance-result/0.1"
SOURCE_BOUND_ASSURANCE_FORMAT = "scicert-w36-assurance-result/0.2"
REFERENCE_ROLES = (
    "statement_binding", "theorem_dependencies",
    "information_flow", "authority_boundaries",
)
ASSURANCE_RESIDUAL_LIMITATIONS = (
    "Only the exact statement artifact and ten named boundary theorems are covered; whole-system soundness is not established.",
    "Aggregation validates supplied result objects and identities; it does not execute or rerun Lean or authenticate the origin of those objects.",
    "Reference artifacts are bound only by supplied bytes and SHA-256; bibliographic identity, relevance, correctness and literature authority are not established.",
    "Self-generated summaries and reports are not independent literature authority or independent review.",
    "Correctness-critical findings, broader literature/proof coverage, independent review, scientific qualification and W36 closure remain unresolved.",
)
_ENVIRONMENT_FIELDS = {
    "manifest_sha256", "platform", "trust_mode", "inventory_entries",
    "file_bytes", "validation", "imported_binaries_in_tcb",
    "source_rebuild_established", "publisher_authentication_established",
    "external_tcb", "filesystem_assumption",
}


def _canonical_relative_posix(value: Any) -> bool:
    """Return whether value is the producer's unaliased relative POSIX path."""
    return (
        type(value) is str and 0 < len(value) <= 512
        and "\x00" not in value and "\\" not in value
        and all(part not in {"", ".", ".."} for part in value.split("/"))
    )


def _assurance_fields(value: Any, fields: set[str], code: str) -> dict[str, Any]:
    require(type(value) is dict and set(value) == fields, code)
    return value


def _assurance_axioms(value: Any, theorem_names: Any) -> None:
    require(type(value) is dict and set(value) == set(theorem_names),
            "W36_ASSURANCE_AXIOM_SCOPE")
    for theorem in theorem_names:
        axioms = value[theorem]
        require(type(axioms) is list, "W36_ASSURANCE_AXIOM_SCOPE", theorem)
        require(all(
            type(axiom) is str and axiom in STANDARD_AXIOMS for axiom in axioms
        ), "W36_ASSURANCE_AXIOM_POLICY", theorem)
        require(axioms == sorted(set(axioms)), "W36_ASSURANCE_AXIOM_SCOPE", theorem)


def _assurance_environment(value: Any, expected_environment: str) -> None:
    _assurance_fields(value, _ENVIRONMENT_FIELDS, "W36_ASSURANCE_ENVIRONMENT")
    require(value["manifest_sha256"] == expected_environment,
            "W36_ASSURANCE_ENVIRONMENT")
    platform = value["platform"]
    require(
        type(platform) is dict and set(platform) == {"machine", "system"}
        and all(type(platform[key]) is str and platform[key] for key in platform),
        "W36_ASSURANCE_ENVIRONMENT",
    )
    require(
        value["trust_mode"] == "measured-binary-TCB"
        and type(value["inventory_entries"]) is int and value["inventory_entries"] > 0
        and type(value["file_bytes"]) is int and value["file_bytes"] > 0
        and value["validation"] == "complete inventory before and after verification session"
        and value["imported_binaries_in_tcb"] is True
        and value["source_rebuild_established"] is False
        and value["publisher_authentication_established"] is False
        and value["external_tcb"] == [
            "Python runtime and dependencies", "host OS, loader and hardware",
        ]
        and value["filesystem_assumption"]
        == "trusted administrator; no hostile concurrent filesystem mutation",
        "W36_ASSURANCE_ENVIRONMENT",
    )


def _validate_statement_result(value: Any) -> None:
    fields = {
        "format", "candidate", "artifact", "statement", "checker_sha256",
        "environment_sha256", "proof_environment", "wrapper_sha256", "axioms",
        "execution", "statement_binding", "theorem_dependency_closure_checked",
        "executable_checks_run", "native_kernel_checked",
        "independent_review_established", "information_flow_audited",
        "authority_boundaries_audited", "qualification_status", "work_item_completed",
    }
    require(type(value) is dict, "W36_ASSURANCE_STATEMENT_FIELDS")
    result_format = value.get("format")
    require(result_format in (LEGACY_STATEMENT_RESULT, STATEMENT_RESULT_FORMAT),
            "W36_ASSURANCE_STATEMENT_FORMAT")
    if result_format == STATEMENT_RESULT_FORMAT:
        fields.add("artifact_compilation")
    _assurance_fields(value, fields, "W36_ASSURANCE_STATEMENT_FIELDS")
    if result_format == STATEMENT_RESULT_FORMAT:
        compilation = _assurance_fields(
            value["artifact_compilation"],
            {"module", "object_sha256", "owned_library_manifest_sha256", "owned_modules"},
            "W36_ASSURANCE_COMPILATION",
        )
        modules = compilation["owned_modules"]
        require(compilation["module"] == REVIEW_MODULE and type(modules) is dict
                and len(modules) <= 1024, "W36_ASSURANCE_COMPILATION")
        _digest(compilation["object_sha256"], "W36_ASSURANCE_COMPILATION")
        if modules:
            _digest(compilation["owned_library_manifest_sha256"], "W36_ASSURANCE_COMPILATION")
        else:
            require(compilation["owned_library_manifest_sha256"] is None, "W36_ASSURANCE_COMPILATION")
        for module, hashes in modules.items():
            require(type(module) is str and OWNED_MODULE.fullmatch(module),
                    "W36_ASSURANCE_COMPILATION")
            _assurance_fields(hashes, {"source_sha256", "object_sha256"}, "W36_ASSURANCE_COMPILATION")
            for identity in hashes.values():
                _digest(identity, "W36_ASSURANCE_COMPILATION")
    _candidate(value["candidate"])
    artifact = _assurance_fields(
        value["artifact"], {"path", "sha256"}, "W36_ASSURANCE_STATEMENT_FIELDS",
    )
    relative = artifact["path"]
    require(
        type(relative) is str and relative and not Path(relative).is_absolute()
        and ".." not in Path(relative).parts and Path(relative).suffix == ".lean",
        "W36_ASSURANCE_STATEMENT_FIELDS",
    )
    _digest(artifact["sha256"], "W36_ASSURANCE_STATEMENT_FIELDS")
    statement = _assurance_fields(
        value["statement"], {"name", "expression", "sha256"},
        "W36_ASSURANCE_STATEMENT_FIELDS",
    )
    require(
        type(statement["name"]) is str
        and _LEAN_NAME.fullmatch(statement["name"]) is not None
        and statement["name"] != WRAPPER
        and type(statement["expression"]) is str and statement["expression"],
        "W36_ASSURANCE_STATEMENT_FIELDS",
    )
    _digest(statement["sha256"], "W36_ASSURANCE_STATEMENT_FIELDS")
    require(
        raw_digest(statement["expression"].encode("utf-8")) == statement["sha256"],
        "W36_ASSURANCE_STATEMENT_BINDING",
    )
    _digest(value["wrapper_sha256"], "W36_ASSURANCE_STATEMENT_FIELDS")
    if result_format == STATEMENT_RESULT_FORMAT:
        require(
            value["wrapper_sha256"] == raw_digest(_statement_wrapper(statement["name"], statement["expression"])),
            "W36_ASSURANCE_WRAPPER_BINDING",
        )
    _assurance_axioms(value["axioms"], (statement["name"], WRAPPER))
    execution = _assurance_fields(
        value["execution"], {"exit_code", "skipped", "fresh_process"},
        "W36_ASSURANCE_EXECUTION",
    )
    require(
        type(execution["exit_code"]) is int and execution["exit_code"] == 0
        and execution["skipped"] is False and execution["fresh_process"] is True,
        "W36_ASSURANCE_EXECUTION",
    )
    require(
        value["statement_binding"] == "EXACT_DEFINITIONAL_TYPE_ASCRIPTION"
        and value["theorem_dependency_closure_checked"] is True
        and value["executable_checks_run"] is True
        and value["native_kernel_checked"] is True,
        "W36_ASSURANCE_STATEMENT_PROOF",
    )
    require(
        value["independent_review_established"] is False
        and value["information_flow_audited"] is False
        and value["authority_boundaries_audited"] is False
        and value["qualification_status"] == "NOT_QUALIFIED"
        and value["work_item_completed"] is False,
        "W36_ASSURANCE_STATUS",
    )


def _validate_boundary_result(value: Any) -> None:
    from ..frontend.model_graph import NATIVE_MODULES

    _assurance_fields(value, {
        "format", "candidate", "cohort_sha256", "checker_sha256",
        "environment_sha256", "proof_environment", "library", "reviews",
        "information_flow_audited", "authority_boundaries_audited", "audit_scope",
        "independent_review_established", "qualification_status", "work_item_completed",
    }, "W36_ASSURANCE_BOUNDARY_FIELDS")
    require(value["format"] == "scicert-w36-boundary-review-result/0.1",
            "W36_ASSURANCE_BOUNDARY_FORMAT")
    _candidate(value["candidate"])
    _digest(value["cohort_sha256"], "W36_ASSURANCE_BOUNDARY_FIELDS")
    require(
        value["candidate"]["profile_digests"].get("model-graph-native")
        == value["cohort_sha256"],
        "W36_ASSURANCE_COHORT_BINDING",
    )
    library = _assurance_fields(value["library"], {
        "format", "modules_compiled", "source_hashes", "replay_cache",
        "compiled_imports_in_tcb",
    }, "W36_ASSURANCE_LIBRARY")
    require(
        library["format"] == "scicert-model-graph-native-library/0.1"
        and type(library["modules_compiled"]) is int
        and library["modules_compiled"] == NATIVE_MODULES
        and library["compiled_imports_in_tcb"] is True,
        "W36_ASSURANCE_LIBRARY",
    )
    source_hashes = library["source_hashes"]
    require(type(source_hashes) is dict, "W36_ASSURANCE_LIBRARY")
    # Validate every producer path before counting: raw aliases must not inflate
    # the apparent source inventory or select a different normalized artifact.
    for relative, identity in source_hashes.items():
        require(_canonical_relative_posix(relative), "W36_ASSURANCE_LIBRARY", relative)
        _digest(identity, "W36_ASSURANCE_LIBRARY")
    require(
        len(source_hashes) >= library["modules_compiled"],
        "W36_ASSURANCE_LIBRARY",
    )
    replay = _assurance_fields(library["replay_cache"], {
        "format", "enabled", "cache_hits", "fresh_compilations",
        "source_and_environment_bound", "object_integrity_checked_on_every_hit",
        "independent_evidence",
    }, "W36_ASSURANCE_LIBRARY")
    require(
        replay["format"] == "scicert-bounded-lean-replay/0.1"
        and replay["enabled"] is False
        and type(replay["cache_hits"]) is int and replay["cache_hits"] == 0
        and type(replay["fresh_compilations"]) is int
        and replay["fresh_compilations"] == NATIVE_MODULES
        and replay["source_and_environment_bound"] is True
        and replay["object_integrity_checked_on_every_hit"] is True
        and replay["independent_evidence"] is False,
        "W36_ASSURANCE_LIBRARY",
    )
    reviews = value["reviews"]
    require(type(reviews) is dict and set(reviews) == set(COMPOSITE_PROOFS),
            "W36_ASSURANCE_REVIEW_SCOPE")
    for scope, modules in COMPOSITE_PROOFS.items():
        rows = reviews[scope]
        require(type(rows) is list and len(rows) == len(modules),
                "W36_ASSURANCE_REVIEW_SCOPE", scope)
        for row, (module, relative, theorem_names) in zip(rows, modules):
            _assurance_fields(
                row, {"module", "artifact", "axioms"},
                "W36_ASSURANCE_REVIEW_SCOPE",
            )
            require(row["module"] == module, "W36_ASSURANCE_REVIEW_SCOPE", scope)
            artifact = _assurance_fields(
                row["artifact"], {"path", "sha256"},
                "W36_ASSURANCE_REVIEW_SCOPE",
            )
            require(artifact["path"] == relative, "W36_ASSURANCE_REVIEW_SCOPE", scope)
            _digest(artifact["sha256"], "W36_ASSURANCE_REVIEW_SCOPE")
            require(source_hashes.get(relative) == artifact["sha256"],
                    "W36_ASSURANCE_LIBRARY", relative)
            _assurance_axioms(row["axioms"], theorem_names)
    require(
        value["information_flow_audited"] is True
        and value["authority_boundaries_audited"] is True
        and value["audit_scope"]
        == "NAMED_NONINTERFERENCE_SUBSTITUTION_PREMISE_AND_PHYSICAL_AUTHORITY_PROOFS",
        "W36_ASSURANCE_BOUNDARY_PROOF",
    )
    require(
        value["independent_review_established"] is False
        and value["qualification_status"] == "NOT_QUALIFIED"
        and value["work_item_completed"] is False,
        "W36_ASSURANCE_STATUS",
    )


def _bind_assurance_references(
    references: Any, artifacts: Any,
) -> dict[str, list[dict[str, Any]]]:
    require(
        isinstance(references, Mapping) and set(references) == set(REFERENCE_ROLES),
        "W36_ASSURANCE_REFERENCE_ROLES",
    )
    require(isinstance(artifacts, Mapping), "W36_ASSURANCE_ARTIFACTS")
    bound: dict[str, list[dict[str, Any]]] = {}
    used: dict[str, str] = {}
    for role in REFERENCE_ROLES:
        entries = references[role]
        require(type(entries) is list and 0 < len(entries) <= 64,
                "W36_ASSURANCE_REFERENCE_ROLES", role)
        role_names: set[str] = set()
        bound[role] = []
        for entry in entries:
            _assurance_fields(
                entry, {"artifact", "sha256"}, "W36_ASSURANCE_REFERENCE_FIELDS",
            )
            name = entry["artifact"]
            identity = entry["sha256"]
            # Canonicalize neither lookups nor identities: reject raw aliases so
            # one normalized path cannot carry different bytes across roles.
            require(
                _canonical_relative_posix(name) and name not in role_names,
                "W36_ASSURANCE_REFERENCE_FIELDS",
            )
            _digest(identity, "W36_ASSURANCE_REFERENCE_FIELDS")
            require(name in artifacts, "W36_ASSURANCE_REFERENCE_MISSING", name)
            raw = artifacts[name]
            require(type(raw) is bytes and bool(raw), "W36_ASSURANCE_ARTIFACTS", name)
            require(raw_digest(raw) == identity, "W36_ASSURANCE_REFERENCE_DIGEST", name)
            require(used.get(name, identity) == identity,
                    "W36_ASSURANCE_REFERENCE_FIELDS", name)
            used[name] = identity
            role_names.add(name)
            bound[role].append({"artifact": name, "sha256": identity, "bytes": len(raw)})
    require(set(artifacts) == set(used), "W36_ASSURANCE_ARTIFACTS")
    return bound


def _bind_assurance_proof_sources(
    statement_result: dict[str, Any],
    boundary_result: dict[str, Any],
    proof_sources: dict[str, Any],
) -> dict[str, Any]:
    from ..frontend.model_graph import NATIVE_COHORT_MANIFEST, PACKAGE

    _assurance_fields(proof_sources, {"statement", "boundaries"}, "W36_ASSURANCE_PROOF_SOURCES")
    statement_source = proof_sources["statement"]
    statement_artifact = statement_result["artifact"]
    require(
        _canonical_relative_posix(statement_artifact["path"])
        and type(statement_source) is bytes and 0 < len(statement_source) <= 1_048_576
        and raw_digest(statement_source) == statement_artifact["sha256"],
        "W36_ASSURANCE_STATEMENT_SOURCE", statement_artifact["path"],
    )
    boundary_sources = proof_sources["boundaries"]
    source_hashes = boundary_result["library"]["source_hashes"]
    require(isinstance(boundary_sources, Mapping) and boundary_sources.keys() == source_hashes.keys(),
            "W36_ASSURANCE_BOUNDARY_SOURCES")
    manifest = NATIVE_COHORT_MANIFEST.relative_to(PACKAGE).as_posix()
    require(source_hashes.get(manifest) == boundary_result["cohort_sha256"],
            "W36_ASSURANCE_SOURCE_MANIFEST", manifest)
    for relative, digest in source_hashes.items():
        source = boundary_sources[relative]
        require(type(source) is bytes and bool(source) and raw_digest(source) == digest,
                "W36_ASSURANCE_BOUNDARY_SOURCE_DIGEST", relative)
    return {
        "statement": {**statement_artifact, "bytes": len(statement_source)},
        "boundaries": {
            "cohort_manifest": {"path": manifest, "sha256": source_hashes[manifest]},
            "checked_source_files": len(source_hashes),
        },
    }


def assemble_soundness_assurance(
    statement_result: Any,
    boundary_result: Any,
    *,
    expected_candidate: Any,
    expected_checker_sha256: Any,
    expected_environment_sha256: Any,
    references: Mapping[str, Any],
    artifacts: Mapping[str, bytes],
    proof_sources: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Assemble candidate-bound W36 evidence without executing any prover.

    The two executable results are checked for their complete scoped contracts
    and common host identities. References are only byte/digest bindings to the
    four required roles; they neither establish literature authority nor supply
    independent review. With ``proof_sources``, compare the independently
    selected statement bytes and package-relative boundary inventory to the
    audited identities and emit a source-bound result. This function never
    invokes Lean or changes W36 status.
    """
    require(type(expected_candidate) is dict, "W36_ASSURANCE_CANDIDATE")
    _candidate(expected_candidate)
    _digest(expected_checker_sha256, "W36_ASSURANCE_CHECKER_IDENTITY")
    _digest(expected_environment_sha256, "W36_ASSURANCE_ENVIRONMENT_IDENTITY")
    _validate_statement_result(statement_result)
    _validate_boundary_result(boundary_result)
    require(
        statement_result["candidate"] == boundary_result["candidate"] == expected_candidate,
        "W36_ASSURANCE_CANDIDATE",
    )
    require(
        statement_result["checker_sha256"] == boundary_result["checker_sha256"]
        == expected_checker_sha256,
        "W36_ASSURANCE_CHECKER_MISMATCH",
    )
    require(
        statement_result["environment_sha256"] == boundary_result["environment_sha256"]
        == expected_environment_sha256,
        "W36_ASSURANCE_ENVIRONMENT_MISMATCH",
    )
    _assurance_environment(statement_result["proof_environment"], expected_environment_sha256)
    _assurance_environment(boundary_result["proof_environment"], expected_environment_sha256)
    require(
        statement_result["proof_environment"] == boundary_result["proof_environment"],
        "W36_ASSURANCE_ENVIRONMENT_MISMATCH",
    )
    bound_references = _bind_assurance_references(references, artifacts)
    result = {
        "format": ASSURANCE_FORMAT,
        "status": "SCOPED_ASSURANCE_ASSEMBLED",
        "work_item": "W36",
        "work_item_status": "OPEN",
        "candidate": deepcopy(expected_candidate),
        "checker_sha256": expected_checker_sha256,
        "environment_sha256": expected_environment_sha256,
        "executable_evidence": {
            "statement": deepcopy(statement_result),
            "boundaries": deepcopy(boundary_result),
        },
        "references": bound_references,
        "reference_authority": "CONTENT_BINDING_ONLY",
        "aggregation_only": True,
        "lean_rerun": False,
        "soundness_established": False,
        "literature_authority_established": False,
        "independent_review_established": False,
        "scientific_qualification_established": False,
        "qualification_status": "NOT_QUALIFIED",
        "work_item_completed": False,
        "residual_limitations": list(ASSURANCE_RESIDUAL_LIMITATIONS),
    }
    if proof_sources is not None:
        result["proof_source_binding"] = _bind_assurance_proof_sources(
            statement_result, boundary_result, proof_sources,
        )
        result["format"] = SOURCE_BOUND_ASSURANCE_FORMAT
    return result


__all__ = [
    "FORMAT", "STATEMENT_RESULT_FORMAT", "STANDARD_AXIOMS", "COMPOSITE_FORMAT", "COMPOSITE_PROOFS",
    "ASSURANCE_FORMAT", "SOURCE_BOUND_ASSURANCE_FORMAT",
    "REFERENCE_ROLES", "ASSURANCE_RESIDUAL_LIMITATIONS",
    "audit_soundness_statement", "audit_proof_boundaries",
    "assemble_soundness_assurance",
]
