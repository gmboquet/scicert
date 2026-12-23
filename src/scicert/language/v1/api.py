"""Public, deterministic scientific-language workflow for the admitted 1.0 profiles.

The workflow composes the existing parser, typed-source compiler, reference
runtime, scientific admission adapters, and certificate verifier.  It does not
add a compiler, execution backend, proof engine, or qualification route.

Pure and admitted scientific modules use :func:`compiler.run_compiled`.
Investigation graphs execute by explicit request through :func:`simulate`,
:func:`estimate` or :func:`cycle`.
Scientific modules retain a separate admission
outcome: direct ``bind_source`` admission is not verified compilation or
scientific verification.  The compiler retains admitted scientific denotations
while executing only the checked pure prefix; the scientific verifier produces
a separately scoped result. Closed scalar-linear and bounded-mean claims lower
to a candidate proof graph and require an independent verification request. No native,
empirical, review, or qualification upgrade is inferred from any layer.

All ordinary source, admission, request, execution, verification, and replay
failures are returned as structured diagnostics.  Original source bytes and
explicit dependency bytes are required for replay; retained verdicts never
replace fresh evaluation.
"""
from __future__ import annotations

from collections.abc import Mapping
from copy import deepcopy
from fractions import Fraction
from itertools import tee
import hashlib
from typing import Any

from scicert.core.codec import canonical as request_canonical, raw_digest
from scicert.core.errors import VerificationError
from scicert.core.lean_bridge import LeanInstallation

from .exact_wire import format_rational, parse_rational
from . import compiler
from .compatibility import inspect_compatibility
from . import application_checkers as applications
from .answers import assess_answers, inspect_answers, prepare_answer_task, replay_answers
from .ast import LanguageError, export
from .execution_refusal import FORMAT as REFUSAL_FORMAT, fingerprint, validate as validate_refusal
from .modules import ModuleIdentity
from .outcome_reporting import interpret_workflow, recorded_native_bindings
from .parser import parse
from .source_review import diagnose_source, diff_sources
from .edit_dependencies import explain_change, reconstruct_impact, replay_edit_impact
from .diagnostic_report import render as render_diagnosis
from .registry import WORKFLOW_PROFILES, editor_metadata, registry, workflow_profile
from .workflow_host import ComposedWorkflowHostSelection, prepare_composed_host_selection, validate_recorded_host_binding


FORMAT = "scicert-language-public-workflow/1"
PROFILES = frozenset(WORKFLOW_PROFILES)
LAYERS = ("author", "admit", "compile", "execute", "verify", "replay")
AUTHORITY = {
    "admission_is_verified_compilation": False,
    "verified_compilation_established": False,
    "general_semantic_preservation_established": False,
    "native_execution_established": False,
    "native_proof_established": False,
    "empirical_qualification_established": False,
    "physical_qualification_established": False,
    "independent_users_or_review_established": False,
    "scientific_qualification_established": False,
    "rsi_eligibility_established": False,
    "execution_is_scientific_verification": False,
}
_RECORD_FIELDS = frozenset({
    "format", "status", "profile", "source", "module", "compiler", "request",
    "layers", "evidence", "authority", "identity",
})
_EVIDENCE_FIELDS = frozenset({"compilation", "execution", "admission", "verification"})
_ESTABLISHED_VERIFICATION = frozenset({
    "ACCEPTED", "ESTABLISHED", "BOUND_VERIFIED", "LOCAL_DECISION_VERIFIED",
})


def _digest(raw: bytes) -> str:
    return "sha256:" + hashlib.sha256(raw).hexdigest()


def _language_diagnostic(error: LanguageError, *, include_source=False) -> dict[str, Any]:
    """Keep source identities beside their spans without adding paths to a replay record."""
    result = {"code": error.code, "message": error.message, "span": export(error.span)}
    related = getattr(error, "related", None)
    # Legacy workflow records omit the source field on single-site failures.
    if (related or include_source) and hasattr(error, "source_sha256"):
        result["source_sha256"] = error.source_sha256
    if related:
        result["related"] = export(related)
    if hasattr(error, "proof_premises"):
        result["proof_premises"] = export(error.proof_premises)
    return result


def _diagnostic(error: BaseException, *, fallback: str) -> dict[str, Any]:
    if isinstance(error, LanguageError):
        return _language_diagnostic(error)
    if isinstance(error, VerificationError):
        return error.diagnostic()
    return {"code": fallback, "message": str(error) or type(error).__name__}


def _outcome(status: str, verdict: str, diagnostic=None, **details) -> dict[str, Any]:
    return {
        "status": status,
        "verdict": verdict,
        "diagnostic": diagnostic,
        **details,
    }


def _is_refusal(receipt) -> bool:
    return type(receipt) is dict and receipt.get("format") == REFUSAL_FORMAT


def _refusal_request(receipt):
    return {
        "binding": receipt["binding"], "limits": dict(receipt["limits"]), "inputs": None,
        "input_count": receipt["input_count"], "inputs_sha256": receipt["inputs_sha256"],
    }


def _execution_layer(receipt):
    verdict = "ESTABLISHED" if receipt["outcome"] == "SUCCESS" else "REJECTED"
    layer = _outcome(
        receipt["outcome"], verdict, receipt["diagnostic"],
        identity=receipt["identity"], compiled_identity=receipt["compiled_identity"],
        steps=receipt["steps"], trace_events=len(receipt["trace"]),
    )
    if _is_refusal(receipt):
        layer["work"] = dict(receipt["work"])
    return layer


def _not_attempted(reason: str) -> dict[str, Any]:
    return _outcome("NOT_ATTEMPTED", "NOT_ESTABLISHED", reason=reason)


def _unsupported(reason: str, diagnostic=None, **details) -> dict[str, Any]:
    return _outcome("UNSUPPORTED", "UNSUPPORTED", diagnostic, reason=reason, **details)


def _is_unsupported(diagnostic: Mapping[str, Any] | None) -> bool:
    code = diagnostic.get("code", "") if diagnostic else ""
    return "UNSUPPORTED" in code or code in {"UNKNOWN_FOREIGN_BINDING", "UNSUPPORTED_EXECUTION"}


def _error_outcome(error: BaseException, *, fallback: str) -> dict[str, Any]:
    diagnostic = _diagnostic(error, fallback=fallback)
    if _is_unsupported(diagnostic):
        return _unsupported(diagnostic["message"], diagnostic)
    status = "RESOURCE_LIMIT" if "RESOURCE_LIMIT" in diagnostic.get("code", "") else "REJECTED"
    return _outcome(status, "REJECTED", diagnostic)


def _source_bytes(source: bytes | str) -> bytes:
    if type(source) is str:
        return source.encode("utf-8", "strict")
    if type(source) is bytes:
        return source
    raise LanguageError("SOURCE_BYTES_REQUIRED", "root source must be original UTF-8 bytes or text")


def _sources(source: bytes | str, dependencies) -> tuple[bytes, tuple[bytes, ...]]:
    raw = _source_bytes(source)
    if isinstance(dependencies, (bytes, str)):
        raise LanguageError("DEPENDENCY_SOURCES", "dependencies must be an iterable of original source bytes")
    try:
        supplied = tuple(dependencies)
    except TypeError:
        raise LanguageError("DEPENDENCY_SOURCES", "dependencies must be a finite iterable of source bytes") from None
    if any(type(item) is not bytes for item in supplied):
        raise LanguageError("DEPENDENCY_SOURCES", "every dependency must be original source bytes")
    return raw, supplied


def _workflow_sources(source, dependencies, source_packages, policy):
    raw, pinned = _sources(source, dependencies)
    if policy is None and type(source_packages) in (tuple, list) and not source_packages:
        return raw, pinned, []
    from .source_package import _package_inputs
    combined, roster = _package_inputs(source_packages, pinned, root_source=raw, policy=policy)
    return raw, combined if roster else pinned, roster


def _request_hashes(requests) -> dict[str, str] | None:
    if requests is None:
        return {}
    if type(requests) is applications.Originals:
        return requests.identities
    if not isinstance(requests, Mapping) or any(
            type(name) is not str or type(raw) is not bytes for name, raw in requests.items()):
        return None
    return {name: raw_digest(raw) for name, raw in sorted(requests.items())}


def _attachment_identities(attachments) -> list[str] | None:
    if attachments is None:
        return []
    if not isinstance(attachments, Mapping) or any(type(name) is not str for name in attachments):
        return None
    # The embedding host may expose a lazy evidence store. Collect only
    # declared names until the full set of invocations has been admitted.
    if not applications.active() and any(type(raw) is not bytes for raw in attachments.values()):
        return None
    return sorted(attachments)


def _certificate_request_digest(request) -> str | None:
    if request is None:
        return None
    if type(request) is bytes:
        return raw_digest(request)
    try:
        return raw_digest(request_canonical(request))
    except (LanguageError, VerificationError, TypeError, ValueError, RecursionError):
        return None


def _verification_verdict(result: Mapping[str, Any]) -> str:
    if result.get("format") == "scicert-language-scientific-verification/1":
        statuses = [item.get("status") for item in result.get("results", {}).values()]
        if "REJECTED" in statuses:
            return "REJECTED"
        if any("extension_receipt" in item for item in result.get("results", {}).values()):
            return "CONDITIONAL"
        return "ESTABLISHED" if statuses and all(status in _ESTABLISHED_VERIFICATION for status in statuses) else "CONDITIONAL"
    verification = result.get("verification", {})
    return "ESTABLISHED" if verification.get("status") in _ESTABLISHED_VERIFICATION else "CONDITIONAL"


def _scientific_wire(value):
    """Retain exact verifier values as bounded JSON-compatible data."""
    if type(value) is Fraction:
        return format_rational(value)
    if isinstance(value, Mapping):
        return {key: _scientific_wire(child) for key, child in value.items()}
    if isinstance(value, (tuple, list)):
        return [_scientific_wire(child) for child in value]
    return value


def _scientific_admission(bound) -> dict[str, Any]:
    return _scientific_wire({
        "format": "scicert-language-scientific-admission/1",
        "source_sha256": bound.source_sha256,
        "module": bound.module,
        "version": bound.version,
        "context_identity": bound.context.identity,
        **({"module_lock_sha256": bound.module_lock_sha256} if bound.module_lock_sha256 else {}),
        "bindings": [
            {"name": item.name, "category": item.category, "profile": item.profile,
             **({"application_version": item.application_version} if item.application_version else {})}
            for item in bound.bindings
        ],
        "obligations": list(bound.obligations),
        "authority": bound.authority,
        "admission_is_verified_compilation": False,
        "verification_separate_from_admission": True,
    })


def _base_record(raw: bytes, dependencies: tuple[bytes, ...]) -> dict[str, Any]:
    try:
        implementation = compiler.implementation_identity()
    except (LanguageError, OSError):
        implementation = None
    return {
        "format": FORMAT,
        "status": "COMPLETED",
        "profile": None,
        "source": {
            "sha256": _digest(raw),
            "byte_length": len(raw),
            "dependencies": [
                {"sha256": _digest(item), "byte_length": len(item)} for item in dependencies
            ],
        },
        "module": None,
        "compiler": {"implementation": implementation, "identity": None, "module_lock_sha256": None},
        "request": {
            "binding": None,
            "inputs": None,
            "limits": None,
            "certificate": None,
            "certificate_supplied_sha256": None,
            "verification_requests_sha256": None,
            "attachments": None,
        },
        "layers": {},
        "evidence": {name: None for name in sorted(_EVIDENCE_FIELDS)},
        "authority": dict(AUTHORITY),
    }


def verify_compiled(source, artifact, *, dependencies=(), request=None, requests=None,
                    attachments=None, bindings=None, backend="exact-rational", proof_backend=None):
    """Check source correspondence and verify the scientific payload of a compiled study."""
    raw = _source_bytes(source)
    if isinstance(dependencies, (bytes, str)):
        raise LanguageError("DEPENDENCY_SOURCES", "dependencies must be an iterable of original source bytes")
    validation_deps, admission_deps = tee(dependencies)
    compiled = compiler.validate_compilation(raw, artifact, validation_deps, bindings=bindings)
    payload = compiled.get("scientific")
    if payload is None:
        raise LanguageError("SCIENTIFIC_VERIFICATION_UNSUPPORTED", "Compiled program has no scientific declarations")
    compiler._require_executable_study(compiled)
    scientific_ir = {key: value for key, value in payload.items() if key != "source_blocks"}
    from . import certificates
    if scientific_ir.get("profile") == certificates.PROFILE:
        if requests or attachments:
            raise LanguageError("WORKFLOW_REQUEST_PROFILE", "Scalar certificate accepts one independent request")
        return certificates._certify_claims(scientific_ir, request, backend=backend, proof_backend=proof_backend)
    from .physical_source import PROFILE as PHYSICAL_SOURCE_PROFILE

    native_binding = any(
        item.get("profile") == "affine_measure_transport" or applications.native(item.get("profile"))
        or (item.get("profile") == PHYSICAL_SOURCE_PROFILE and item["value"].get("domains") == [])
        for item in scientific_ir.get("bindings", []))
    if (request is not None or backend != "exact-rational" or
            proof_backend is not None and not native_binding):
        raise LanguageError("WORKFLOW_REQUEST_PROFILE", "The requested verification backend or target has no consumer in this profile")
    from . import scientific
    admitted = scientific.bind_source(raw, dependencies=tuple(admission_deps), bindings=bindings)
    if compiler.canonical(scientific_ir) != compiler.canonical(scientific.compilation_evidence(admitted)):
        raise LanguageError("COMPILED_SOURCE_MISMATCH", "The scientific denotations presented to the verifier differ from the compiled artifact")
    return scientific.verify_module(admitted, attachments=attachments, requests=requests,
                                    proof_backend=proof_backend)


def _selected_workflow_kernel(backend):
    if isinstance(backend, LeanInstallation):
        return {"environment_sha256": backend.proof_environment.identity,
                "compiler_sha256": backend.compiler_digest}
    return None


def _run(raw: bytes, dependencies: tuple[bytes, ...], *, inputs, binding, limits,
         request, requests, attachments, producer_host, proof_backend, meter) -> dict[str, Any]:
    """Evaluate all applicable layers once, without adding a replay verdict."""
    record = _base_record(raw, dependencies)
    if producer_host is not None:
        from .producer_host import ProducerHost
        if type(producer_host) is not ProducerHost:
            raise LanguageError("PRODUCER_HOST", "expected a registry reconstructed from independent host originals")
    binding_options = {"bindings": producer_host.bindings} if producer_host is not None else {}
    if producer_host is not None:
        record["request"]["producer_host"] = producer_host.evidence()
    layers = record["layers"]
    evidence = record["evidence"]
    record["request"]["verification_requests_sha256"] = _request_hashes(requests)
    record["request"]["attachments"] = _attachment_identities(attachments)
    record["request"]["certificate_supplied_sha256"] = _certificate_request_digest(request)
    selected_kernel = _selected_workflow_kernel(proof_backend)
    if selected_kernel is not None:
        record["request"]["native_backend"] = selected_kernel

    try:
        if producer_host is not None:
            producer_host.check_confirmation_scope(raw)
        module = parse(raw)
        identity = ModuleIdentity.from_module(module)
        record["module"] = {**identity.export(), "identity": identity.identity}
        categories = [item["category"] for item in module.declarations if item.kind == "scientific"]
        from .scientific_study_graph import PROFILE as STUDY_GRAPH

        route = workflow_profile(module)
        record["profile"] = route
        layers["author"] = _outcome(
            "PARSED", "ESTABLISHED",
            declaration_count=len(module.declarations),
            scientific_declaration_count=len(categories),
            scientific_categories=categories,
            source_sha256=module.source_sha256,
        )
    except (LanguageError, VerificationError, TypeError, ValueError, RecursionError, OverflowError) as error:
        layers["author"] = _error_outcome(error, fallback="AUTHOR_FAILED")
        for name in ("admit", "compile", "execute", "verify"):
            layers[name] = _not_attempted("authoring did not produce a source-bound module")
        record["status"] = "REJECTED"
        return record

    if route == "exact-computation/1":
        record["request"].update({"binding": "result" if binding is None else binding})
        layers["admit"] = _outcome(
            "ADMITTED", "ESTABLISHED", profile=route,
            scientific_admission="NOT_APPLICABLE",
        )
    elif route == "owned-scientific-denotations/v1":
        from . import scientific
        try:
            bound = scientific.bind_source(raw, dependencies=dependencies, **binding_options)
            evidence["admission"] = _scientific_admission(bound)
            layers["admit"] = _outcome(
                "ADMITTED", "ESTABLISHED", profile=route,
                binding_count=len(bound.bindings),
                obligation_count=len(bound.obligations),
                verified_compilation_established=False,
            )
        except (LanguageError, VerificationError, TypeError, ValueError, RecursionError, OverflowError) as error:
            bound = None
            layers["admit"] = _error_outcome(error, fallback="SCIENTIFIC_ADMISSION_FAILED")

    # Always invoke the actual compiler.  In particular, never relabel scientific
    # admission as a compilation artifact and never execute via run_source here.
    try:
        artifact = compiler.compile_source(raw, dependencies=dependencies, **binding_options)
        if producer_host is not None:
            producer_host.check_confirmation_scope(raw, artifact["execution_plan"]["module_lock_sha256"])
        evidence["compilation"] = artifact
        record["compiler"].update({
            "implementation": artifact["implementation"],
            "identity": artifact["identity"],
            "module_lock_sha256": artifact["execution_plan"]["module_lock_sha256"],
        })
        layers["compile"] = _outcome(
            "COMPILED_TYPED_SOURCE", "CONDITIONAL",
            identity=artifact["identity"],
            backend=artifact["execution_plan"]["backend"],
            authority=artifact["authority"],
        )
    except (LanguageError, VerificationError, TypeError, ValueError, RecursionError, OverflowError) as error:
        artifact = None
        outcome = _error_outcome(error, fallback="COMPILATION_FAILED")
        if route != "exact-computation/1" and outcome["verdict"] == "UNSUPPORTED":
            outcome["reason"] = "this scientific profile has no typed-source compiler adapter; admission and verification remain separate"
        layers["compile"] = outcome

    if route == "symbolic-questions/1":
        if artifact is None:
            layers["admit"] = deepcopy(layers["compile"])
        else:
            layers["admit"] = _outcome("ADMITTED", "ESTABLISHED", profile=route,
                                       question_count=len(artifact["questions"]),
                                       **({"investigation_identity": artifact["investigation"]["identity"],
                                           "execution_established": False}
                                          if "investigation" in artifact else {}),
                                       answer_established=False, improvement_established=False)
    if route == STUDY_GRAPH:
        if artifact is None:
            layers["admit"] = deepcopy(layers["compile"])
        else:
            graph = artifact["scientific"]
            layers["admit"] = _outcome("CLASSIFIED_GRAPH", "CONDITIONAL", profile=route,
                                       graph_node_count=len(graph["nodes"]), execution_authorized=False)
    if route == "scalar-linear-bounded-mean/v1":
        if artifact is None:
            layers["admit"] = deepcopy(layers["compile"])
        else:
            claims = artifact["scientific"]
            evidence["admission"] = {
                "profile": claims["profile"], "source_sha256": claims["source_sha256"],
                "claims": claims["lineage"]["claims"], "targets": claims["targets"],
                "independent_request_required": True,
            }
            layers["admit"] = _outcome("ADMITTED", "ESTABLISHED", profile=route,
                                       verified_compilation_established=False)
    if route == STUDY_GRAPH and binding is None and inputs is None and limits is None:
        layers["execute"] = _not_attempted("a classified scientific graph needs a qualified method")
    elif route == "symbolic-questions/1" and binding is None and inputs is None and limits is None:
        layers["execute"] = _not_attempted("questions are symbolic and have no default answer binding")
    elif (artifact is not None and route == "owned-scientific-denotations/v1"
            and binding is None and inputs is None and limits is None
            and all(item.kind in ("import", "scientific") for item in module.declarations)):
        layers["execute"] = _not_attempted("the source declares only scientific bindings")
    elif artifact is not None:
        try:
            if binding is None:
                binding = artifact["execution_plan"].get("claim_center_binding", "result")
            receipt = compiler.run_compiled(
                raw, artifact, dependencies=dependencies, inputs=inputs,
                binding=binding, limits=limits, _meter=meter, **binding_options,
            )
            calls = None
            if _is_refusal(receipt):
                validate_refusal(receipt)
                # An empty retained trace says nothing about attempted producer calls.
                record["request"].update(_refusal_request(receipt))
            else:
                if producer_host is not None:
                    calls = producer_host.witnesses(receipt["trace"])
                record["request"].update({
                    "binding": receipt["binding"], "inputs": receipt["inputs"], "limits": receipt["limits"],
                })
            evidence["execution"] = receipt
            layers["execute"] = _execution_layer(receipt)
            if calls is not None:
                layers["execute"]["producer_calls"] = calls
        except (LanguageError, VerificationError, TypeError, ValueError, RecursionError, OverflowError) as error:
            layers["execute"] = _error_outcome(error, fallback="EXECUTION_FAILED")
    elif route == "exact-computation/1":
        layers["execute"] = _not_attempted("no validated typed-source compilation was produced")
    else:
        layers["execute"] = _unsupported(
            "this scientific profile has no public compiled execution route; adapter-local evaluation is retained only in verification evidence"
        )

    if ((request is not None and route != "scalar-linear-bounded-mean/v1")
            or (requests is not None and requests != {} and route != "owned-scientific-denotations/v1")
            or (attachments is not None and attachments != {} and route != "owned-scientific-denotations/v1")
            or (proof_backend is not None and route != "owned-scientific-denotations/v1")):
        layers["verify"] = _error_outcome(
            LanguageError("WORKFLOW_REQUEST_PROFILE", "The supplied verification target, evidence, or backend has no consumer in this source profile"),
            fallback="SCIENTIFIC_VERIFICATION_FAILED",
        )
    elif route == STUDY_GRAPH:
        layers["verify"] = _not_attempted("a classified scientific graph needs authorized method and evidence consumers")
    elif route == "symbolic-questions/1":
        layers["verify"] = _not_attempted("typed question contracts leave their evidence obligations open")
    elif route == "exact-computation/1":
        layers["verify"] = _unsupported(
            "the exact-computation profile has no scientific verification profile",
            request_admitted=False,
        )
    elif route == "owned-scientific-denotations/v1":
        if bound is None or artifact is None:
            layers["verify"] = _not_attempted("scientific admission failed")
        else:
            try:
                result = verify_compiled(raw, artifact, dependencies=dependencies, attachments=attachments,
                                         requests=requests, proof_backend=proof_backend, **binding_options)
                evidence["verification"] = _scientific_wire(result)
                layers["verify"] = _outcome(
                    "VERIFICATION_COMPLETED", _verification_verdict(result),
                    context_identity=result["context_identity"],
                    compiled_identity=artifact["identity"],
                    results={name: item.get("status") for name, item in result["results"].items()},
                    authority=result["authority"],
                )
            except (LanguageError, VerificationError, TypeError, ValueError, RecursionError, OverflowError) as error:
                layers["verify"] = _error_outcome(error, fallback="SCIENTIFIC_VERIFICATION_FAILED")
    elif artifact is None:
        layers["verify"] = _not_attempted("no admitted claim program was produced")
    else:
        try:
            result = verify_compiled(raw, artifact, dependencies=dependencies, request=request, **binding_options)
            evidence["verification"] = result
            record["request"]["certificate"] = deepcopy(result["evidence"]["request"])
            layers["verify"] = _outcome(
                result["verification"].get("status", "UNKNOWN"), _verification_verdict(result),
                request_sha256=result["evidence"]["request_sha256"],
                source_sha256=result["evidence"]["source_sha256"],
                proof_roots=result["evidence"]["program"]["roots"],
                compiled_identity=artifact["identity"],
                authority=result["evidence"]["authority"],
            )
        except (LanguageError, VerificationError, TypeError, ValueError, RecursionError, OverflowError) as error:
            layers["verify"] = _error_outcome(error, fallback="CERTIFICATE_VERIFICATION_FAILED")

    decisive = [layers[name]["verdict"] for name in ("author", "admit", "compile", "verify")]
    if "REJECTED" in decisive:
        record["status"] = "REJECTED"
    elif proof_backend is not None and layers["verify"]["verdict"] == "UNSUPPORTED":
        record["status"] = "UNSUPPORTED"
    elif layers["execute"]["verdict"] == "REJECTED":
        record["status"] = "EXECUTION_FAILED"
    elif (layers["admit"]["verdict"] == "UNSUPPORTED"
          or route == "exact-computation/1" and layers["compile"]["verdict"] == "UNSUPPORTED"
          or layers["verify"]["status"] == "NOT_ATTEMPTED" and layers["compile"]["verdict"] == "UNSUPPORTED"):
        record["status"] = "UNSUPPORTED"
    return record


def _replay_scientific(raw: bytes, expected, *, dependencies, requests, attachments,
                       proof_backend=None, **binding_options) -> dict[str, Any]:
    from . import scientific
    rebound = scientific.bind_source(raw, dependencies=dependencies, **binding_options)
    fresh = _scientific_wire(scientific.verify_module(
        rebound, attachments=attachments, requests=requests, proof_backend=proof_backend))
    if compiler.canonical(fresh) != compiler.canonical(expected):
        raise LanguageError("WORKFLOW_REPLAY_MISMATCH", "scientific admission or verification evidence changed")
    return fresh


def _replay_evidence(raw: bytes, dependencies: tuple[bytes, ...], evidence, *,
                     inputs, request, requests, attachments, producer_host,
                     proof_backend=None) -> dict[str, Any]:
    """Invoke the profile's real replay route and return its fresh evidence."""
    binding_options = {"bindings": producer_host.bindings} if producer_host is not None else {}
    if not isinstance(evidence, Mapping):
        raise LanguageError("WORKFLOW_ARTIFACT", "workflow evidence must be an object")
    execution = evidence.get("execution")
    verification = evidence.get("verification")
    replayed = {}
    if isinstance(verification, Mapping) and verification.get("format") == "scicert-language-certificate/1":
        from . import certificates
        fresh = certificates.replay_certificate(raw, request, deepcopy(verification), dependencies=dependencies)
        if compiler.canonical(fresh["evidence"]) != compiler.canonical(verification["evidence"]):
            raise LanguageError("WORKFLOW_REPLAY_MISMATCH", "certificate evidence changed")
        replayed["verification"] = fresh
    elif verification is not None:
        replayed["verification"] = _replay_scientific(
            raw, verification, dependencies=dependencies, requests=requests, attachments=attachments,
            proof_backend=proof_backend, **binding_options,
        )
    if execution is not None:
        fresh = compiler.replay_source(
            raw, deepcopy(execution), dependencies=dependencies, inputs=inputs, **binding_options,
        )
        if compiler.canonical(fresh) != compiler.canonical(execution):
            raise LanguageError("WORKFLOW_REPLAY_MISMATCH", "compiled execution evidence changed")
        replayed["execution"] = fresh
    if replayed:
        return replayed
    raise LanguageError("WORKFLOW_REPLAY_UNSUPPORTED", "no replayable execution or verification evidence was retained")


def _replay_success(evidence: Mapping[str, Any]) -> dict[str, Any]:
    details = {"fresh_evaluation": True}
    execution = evidence.get("execution")
    verification = evidence.get("verification")
    if execution is not None:
        details.update({
            "source_sha256": execution["source_sha256"],
            "compiled_identity": execution["compiled_identity"],
            "execution_identity": execution["identity"],
        })
        if _is_refusal(execution):
            details.update(execution_outcome=execution["outcome"], execution_established=False)
    if isinstance(verification, Mapping) and verification.get("format") == "scicert-language-certificate/1":
        details.update({
            "source_sha256": verification["evidence"]["source_sha256"],
            "request_sha256": verification["evidence"]["request_sha256"],
            "proof_roots": verification["evidence"]["program"]["roots"],
        })
    elif verification is not None:
        details.update({
            "source_sha256": verification["source_sha256"],
            "context_identity": verification["context_identity"],
        })
    return _outcome("REPLAYED", "ESTABLISHED", **details)


def _check_refusal(record):
    """A resealed wrapper cannot present a terminal as a successful execution."""
    receipt = record["evidence"]["execution"]
    request = record["request"]
    if not _is_refusal(receipt) and not (type(request) is dict and "inputs_sha256" in request):
        return
    validate_refusal(receipt)
    expected = _refusal_request(receipt)
    if (record["status"] not in ("EXECUTION_FAILED", "REJECTED", "UNSUPPORTED", "REPLAY_REJECTED")
            or type(record["source"]) is not dict or record["source"].get("sha256") != receipt["source_sha256"]
            or type(record["compiler"]) is not dict
            or record["compiler"].get("identity") != receipt["compiled_identity"]
            or record["compiler"].get("module_lock_sha256") != receipt["module_lock_sha256"]
            or type(request) is not dict or not expected.keys() <= request.keys()
            or compiler.canonical({key: request[key] for key in expected}) != compiler.canonical(expected)
            or compiler.canonical(record["layers"]["execute"]) != compiler.canonical(_execution_layer(receipt))):
        raise LanguageError("WORKFLOW_ARTIFACT", "Execution refusal differs from the workflow or its input commitments")
    replay = record["layers"]["replay"]
    if (type(replay) is not dict or
            replay.get("verdict") == "ESTABLISHED" and (
                replay.get("execution_established") is not False
                or replay.get("execution_outcome") != receipt["outcome"]
                or replay.get("execution_identity") != receipt["identity"])):
        raise LanguageError("WORKFLOW_ARTIFACT", "Replay of a refusal establishes no execution result")
    compilation = record["evidence"]["compilation"]
    if compilation is None:
        if (record["status"] != "REPLAY_REJECTED" or "omitted_workflow_sha256" not in request
                or any(record["evidence"][name] is not None for name in ("verification", "admission"))
                or any(type(layer) is not dict or layer.get("verdict") != "REJECTED"
                       for layer in record["layers"].values())):
            raise LanguageError("WORKFLOW_ARTIFACT", "Missing evidence cannot establish a workflow claim")
    elif (type(compilation) is not dict or "omitted_workflow_sha256" in request
          or compilation.get("identity") != receipt["compiled_identity"]
          or compilation.get("source_sha256") != receipt["source_sha256"]
          or type(compilation.get("execution_plan")) is not dict
          or compilation["execution_plan"].get("module_lock_sha256") != receipt["module_lock_sha256"]):
        raise LanguageError("WORKFLOW_ARTIFACT", "Execution refusal differs from the retained compilation")


def _core(record: Mapping[str, Any]) -> dict[str, Any]:
    if type(record) is not dict or set(record) != _RECORD_FIELDS or record.get("format") != FORMAT:
        raise LanguageError("WORKFLOW_ARTIFACT", "expected a complete public workflow record")
    if type(record.get("layers")) is not dict or set(record["layers"]) != set(LAYERS):
        raise LanguageError("WORKFLOW_ARTIFACT", "workflow layers are incomplete or unknown")
    if type(record.get("evidence")) is not dict or set(record["evidence"]) != _EVIDENCE_FIELDS:
        raise LanguageError("WORKFLOW_ARTIFACT", "workflow evidence fields are incomplete or unknown")
    core = {key: deepcopy(value) for key, value in record.items() if key not in {"identity", "status"}}
    core["layers"] = {name: deepcopy(value) for name, value in record["layers"].items() if name != "replay"}
    body = {key: deepcopy(value) for key, value in record.items() if key != "identity"}
    if compiler.digest(body) != record["identity"]:
        raise LanguageError("WORKFLOW_IDENTITY", "workflow content identity does not match")
    _check_refusal(record)
    return core


_EMPIRICAL_DECISIONS = frozenset({
    "LOCAL_DECISION_VERIFIED", "OPEN", "OUTSIDE_TOLERANCE", "REJECTED", "WITHIN_TOLERANCE",
})
_EMPIRICAL_DECISION_PROFILES = frozenset({"interval_validation", "real_validation"})
_OBSERVATION_WITNESS_FORMATS = {
    "public_observation": "scicert-real-observation-witness/0.1",
    "public_interval_observation": "scicert-interval-observation-witness/0.1",
}


def _scientific_results(record: Mapping[str, Any]) -> dict[str, Any]:
    """Validate the admitted scientific result roster before projecting findings."""
    verification = record["evidence"]["verification"]
    if record["profile"] != "owned-scientific-denotations/v1":
        return {}
    status = record["layers"]["verify"]["status"]
    if status != "VERIFICATION_COMPLETED":
        if verification is None and status in {"NOT_ATTEMPTED", "REJECTED", "RESOURCE_LIMIT", "UNSUPPORTED"}:
            return {}
        raise LanguageError("WORKFLOW_ARTIFACT", "Unexpected evidence for the recorded verification status")
    if (type(verification) is not dict
            or verification.get("format") != "scicert-language-scientific-verification/1"):
        raise LanguageError("WORKFLOW_ARTIFACT", "Missing or malformed scientific verification evidence")
    results = verification.get("results")
    if type(results) is not dict:
        raise LanguageError("WORKFLOW_ARTIFACT", "Scientific verification requires a results object")
    admission = record["evidence"]["admission"]
    bindings = admission.get("bindings") if type(admission) is dict else None
    if type(bindings) is not list:
        raise LanguageError("WORKFLOW_ARTIFACT", "Scientific admission requires a binding roster")
    source = record["source"]
    module = record["module"]
    if (type(source) is not dict or type(source.get("sha256")) is not str
            or type(module) is not dict or type(module.get("name")) is not str
            or type(module.get("version")) is not str or type(admission.get("context_identity")) is not str):
        raise LanguageError("WORKFLOW_ARTIFACT", "Invalid source or scientific admission identity")
    for field, identity in {
        "source_sha256": source["sha256"],
        "module": module["name"],
        "version": module["version"],
        "context_identity": admission["context_identity"],
        "module_lock_sha256": admission.get("module_lock_sha256"),
    }.items():
        if admission.get(field) != identity or verification.get(field) != identity:
            raise LanguageError("WORKFLOW_ARTIFACT", f"Scientific evidence has a mismatched {field}")
    categories = {}
    profiles = {}
    versions = {}
    for binding in bindings:
        if (type(binding) is not dict or type(binding.get("name")) is not str
                or not binding["name"] or type(binding.get("category")) is not str
                or type(binding.get("profile")) is not str or not binding["profile"]):
            raise LanguageError("WORKFLOW_ARTIFACT", "Malformed admitted scientific binding")
        if binding["name"] in categories:
            raise LanguageError("WORKFLOW_ARTIFACT", "Duplicate admitted scientific binding")
        categories[binding["name"]] = binding["category"]
        profiles[binding["name"]] = binding["profile"]
        versions[binding["name"]] = binding.get("application_version")
    if set(results) != set(categories):
        raise LanguageError("WORKFLOW_ARTIFACT", "Scientific results must exactly match admitted bindings")
    for name, finding in results.items():
        if type(finding) is not dict:
            raise LanguageError("WORKFLOW_ARTIFACT", "Malformed scientific finding")
        witness_format = _OBSERVATION_WITNESS_FORMATS.get(profiles[name])
        observation_witness = (
            categories[name] == "observation" and witness_format is not None
            and finding.get("format") == witness_format and "status" not in finding
        )
        if type(finding.get("status")) is not str and not observation_witness:
            raise LanguageError("WORKFLOW_ARTIFACT", "Malformed scientific finding")
        binding = finding.get("language_binding")
        if type(binding) is not dict or any(binding.get(field) != value for field, value in {
            "name": name,
            "category": categories[name],
            "profile": profiles[name],
            "source_sha256": source["sha256"],
            "module_lock_sha256": admission.get("module_lock_sha256"),
        }.items()):
            raise LanguageError("WORKFLOW_ARTIFACT", f"Finding {name!r} does not match its admitted source binding")
        agreement = finding.get("empirical_agreement")
        decision = finding.get("empirical_decision")
        application = applications.profile(profiles[name])
        if versions[name] is not None or "extension_receipt" in finding:
            applications.inspect(finding, application, versions[name])
        decision_profile = (profiles[name] in _EMPIRICAL_DECISION_PROFILES
                            or application is not None and application.empirical)
        if "empirical_agreement" in finding and type(agreement) is not bool:
            raise LanguageError("WORKFLOW_ARTIFACT", "Empirical agreement must be a boolean")
        if "empirical_decision" in finding and not decision_profile:
            raise LanguageError("WORKFLOW_ARTIFACT", "This profile does not produce empirical decisions")
        if categories[name] == "observation" and type(agreement) is not bool:
            raise LanguageError("WORKFLOW_ARTIFACT", "Observation results require boolean empirical agreement")
        if decision_profile and decision not in _EMPIRICAL_DECISIONS:
            raise LanguageError("WORKFLOW_ARTIFACT", "Empirical profile requires a recognized empirical decision")
        if decision_profile and (
                (decision in {"REJECTED", "OUTSIDE_TOLERANCE"} and agreement is True)
                or (decision in {"LOCAL_DECISION_VERIFIED", "WITHIN_TOLERANCE"} and agreement is False)):
            raise LanguageError("WORKFLOW_ARTIFACT", "Empirical decision and agreement are inconsistent")
    return results


def _empirical_outcome(results: Mapping[str, Any]) -> dict[str, Any]:
    """Project validated empirical findings without promoting them to qualification."""
    findings = {}
    decisions = []
    agreements = []
    for name, finding in results.items():
        projected = {}
        if "empirical_decision" in finding:
            projected["decision"] = finding["empirical_decision"]
            decisions.append(finding["empirical_decision"])
        if "empirical_agreement" in finding:
            projected["agreement"] = finding["empirical_agreement"]
            agreements.append(finding["empirical_agreement"])
        if projected:
            findings[name] = projected
    if any(decision in {"REJECTED", "OUTSIDE_TOLERANCE"} for decision in decisions):
        status = "REJECTED"
    elif False in agreements:
        status = "DISAGREEMENT_OBSERVED"
    elif findings:
        status = "EVALUATED"
    else:
        status = "NOT_EVALUATED"
    return {
        "status": status,
        "findings": findings,
        "qualification_established": False,
    }


def _statistical_outcome(results: Mapping[str, Any]) -> dict[str, Any]:
    """Report the current statistical-procedure contract at its conditional scope."""
    findings = {}
    for name, finding in results.items():
        if finding["language_binding"]["profile"] != "statistical_procedure":
            continue
        total = finding.get("risk_total")
        try:
            risk = parse_rational(total)
        except LanguageError as error:
            raise LanguageError("WORKFLOW_ARTIFACT", f"Invalid statistical risk for {name!r}") from error
        if (finding["status"] != "OPEN" or finding.get("contract_shape_checked") is not True
                or finding.get("study_sampling") not in ("actual", "hypothetical")
                or finding.get("coverage_scope") not in (
                    "NOT_ESTABLISHED", "MODEL_CONDITIONAL_JOINT_COVERAGE_NATIVE_REPLAY_REQUIRED",
                )
                or total != format_rational(risk) or not 0 <= risk <= 1):
            raise LanguageError("WORKFLOW_ARTIFACT", f"Invalid statistical scope for {name!r}")
        findings[name] = {
            "source_sha256": finding["language_binding"]["source_sha256"],
            "study_sampling": finding["study_sampling"],
            "risk_total": total,
            "coverage_scope": finding["coverage_scope"],
        }
    return {"status": "OPEN" if findings else "NOT_EVALUATED", "findings": findings}


def _outcome_summary(record: Mapping[str, Any], results: Mapping[str, Any]) -> dict[str, Any]:
    """Project each outcome at the authority of its own evidence."""
    execution = record["layers"]["execute"]
    verification = record["layers"]["verify"]
    formal_status, formal_verdict = verification["status"], verification["verdict"]
    if record["profile"] == "owned-scientific-denotations/v1" and formal_status == "VERIFICATION_COMPLETED":
        formal_status, formal_verdict = "BINDING_SCOPED", "NOT_ESTABLISHED"
    execution_receipt = record["evidence"]["execution"]
    native_bindings = recorded_native_bindings(record, results)
    return {
        "execution": {
            "status": execution["status"],
            "verdict": execution["verdict"],
            "binding": execution_receipt.get("binding") if isinstance(execution_receipt, dict) else None,
            "value": execution_receipt.get("value") if isinstance(execution_receipt, dict) else None,
        },
        "formal": {
            "status": formal_status,
            "verdict": formal_verdict,
            "native_proof_established": False,
            "verified_compilation_established": False,
            **({"recorded_native_bindings": native_bindings} if native_bindings else {}),
        },
        "statistical": _statistical_outcome(results),
        "empirical": _empirical_outcome(results),
        "qualification": {
            "status": "NOT_QUALIFIED",
            "scientific_established": False,
            "physical_established": False,
            "rsi_eligibility_established": False,
        },
    }


def _limitations(record: Mapping[str, Any]) -> list[str]:
    """State the remaining boundaries shown by every read-only workflow summary."""
    limitations = [
        "Inspection is record-only; replay-workflow or replay_workflow must recheck the source and evidence.",
        "Typed-source compilation and source-to-certificate lowering do not establish general semantic preservation.",
        "Empirical findings, physical adequacy, scientific qualification, and RSI eligibility remain separate from execution and formal evidence.",
    ]
    receipt = record["evidence"]["execution"]
    if _is_refusal(receipt):
        limitations.append("Reproducing an execution refusal establishes no value. Replay requires the original typed inputs.")
    if record["profile"] == "symbolic-questions/1":
        limitations.append("The question is open. Checking expressions or running a helper establishes no answer or improvement.")
    elif record["profile"] == "exact-computation/1":
        limitations.append("The exact-computation profile has no scientific claim verification or empirical evaluation route.")
    elif record["profile"] == "scalar-linear-bounded-mean/v1":
        limitations.append(
            "The scalar-linear/bounded-mean bridge and observed arithmetic remain host-checked; sampling and physical adequacy require separate evidence."
        )
    elif record["profile"] == "owned-scientific-denotations/v1":
        limitations.append(
            "Read any formal evidence at its individual binding scope. Scientific admission and local empirical checks do not discharge native proof, external producer, regime, review, or intended-use obligations."
        )
    else:
        limitations.append("The recorded profile is not an established full-language or scientific-qualification route.")
    return limitations


def _check_recorded_verification(record: Mapping[str, Any]) -> None:
    """Require a verification layer consistent with the retained evidence profile."""
    verification = record["evidence"]["verification"]
    layer = record["layers"]["verify"]
    if (type(layer) is not dict or type(layer.get("status")) is not str
            or type(layer.get("verdict")) is not str):
        raise LanguageError("WORKFLOW_ARTIFACT", "Malformed verify layer")
    if verification is None:
        absent_verdicts = {
            "NOT_ATTEMPTED": "NOT_ESTABLISHED",
            "UNSUPPORTED": "UNSUPPORTED",
            "REJECTED": "REJECTED",
            "RESOURCE_LIMIT": "REJECTED",
        }
        if absent_verdicts.get(layer["status"]) != layer["verdict"]:
            raise LanguageError("WORKFLOW_ARTIFACT", "Verification verdict requires recorded verification evidence")
        return

    if record["profile"] == "owned-scientific-denotations/v1":
        # The scientific projection checks the admitted roster and finding identities.
        return
    from .certificates import FORMAT as certificate_format, PROFILE as certificate_profile

    if (record["profile"] != certificate_profile or type(verification) is not dict
            or verification.get("format") != certificate_format
            or type(verification.get("evidence")) is not dict
            or type(verification.get("verification")) is not dict):
        raise LanguageError("WORKFLOW_ARTIFACT", "Verification evidence does not match the workflow profile")
    report = verification["verification"]
    if (type(report.get("status")) is not str or layer["status"] != report["status"]
            or layer["verdict"] != _verification_verdict(verification)):
        raise LanguageError("WORKFLOW_ARTIFACT", "Verification layer differs from the recorded certificate result")


def inspect_workflow(record: dict[str, Any]) -> dict[str, Any]:
    """Inspect a retained public workflow or composed conditional proof publication."""
    from .workflow_native import FORMAT as COMPOSED_REVIEW_FORMAT, inspect_composed_native_review

    if type(record) is dict and record.get("format") == COMPOSED_REVIEW_FORMAT:
        return inspect_composed_native_review(record)
    _core(record)
    for name in LAYERS:
        layer = record["layers"][name]
        if (type(layer) is not dict or type(layer.get("status")) is not str
                or type(layer.get("verdict")) is not str):
            raise LanguageError("WORKFLOW_ARTIFACT", f"Malformed {name} layer")
    authority = record["authority"]
    if (type(authority) is not dict or set(authority) != set(AUTHORITY)
            or any(type(authority[name]) is not bool for name in AUTHORITY)
            or authority != AUTHORITY):
        raise LanguageError("WORKFLOW_ARTIFACT", "Unsupported or resealed workflow authority")
    _check_recorded_verification(record)
    results = _scientific_results(record)
    summary = {
        "format": FORMAT, "identity": record["identity"], "profile": record["profile"],
        "status": record["status"], "layers": record["layers"], "results": results,
        "outcomes": _outcome_summary(record, results), "interpretation": interpret_workflow(record, results),
        "limitations": _limitations(record),
        "authority": record["authority"], "record_only": True, "replay_performed": False,
    }
    request = record["request"]
    if type(request) is dict and "host_selection" in request:
        validate_recorded_host_binding(request["host_selection"])
        summary["recorded_host_selection"] = deepcopy(request["host_selection"])
    if type(request) is dict and "module_lock_original_sha256" in request:
        summary["recorded_module_lock_original_sha256"] = request["module_lock_original_sha256"]
    return summary


def _same_core(fresh: Mapping[str, Any], supplied: Mapping[str, Any]) -> bool:
    fresh_core = _core(fresh)
    supplied_core = _core(supplied)
    return compiler.canonical(fresh_core) == compiler.canonical(supplied_core)


def _bounded_refusal(record, body):
    """Keep the terminal, withholding claims whose workflow evidence cannot fit."""
    receipt = record["evidence"]["execution"]
    diagnostic = {
        "code": "WORKFLOW_RESOURCE_LIMIT",
        "message": "Full workflow evidence exceeded the record budget. Replay the execution refusal separately.",
    }
    layers = {name: _outcome("RESOURCE_LIMIT", "REJECTED", diagnostic) for name in LAYERS}
    layers["execute"] = _execution_layer(receipt)
    bounded = {
        "format": FORMAT, "status": "REPLAY_REJECTED", "profile": record["profile"],
        "source": {"sha256": receipt["source_sha256"]}, "module": None,
        "compiler": {"identity": receipt["compiled_identity"], "module_lock_sha256": receipt["module_lock_sha256"]},
        "request": {**_refusal_request(receipt), "omitted_workflow_sha256": fingerprint(body)},
        "layers": layers, "authority": dict(AUTHORITY),
        "evidence": {"compilation": None, "admission": None, "verification": None, "execution": receipt},
    }
    bounded["identity"] = compiler.digest(bounded)
    compiler.canonical(bounded)
    return bounded


def _finalize(record: dict[str, Any], replay: dict[str, Any], *, meter=None) -> dict[str, Any]:
    record["layers"]["replay"] = replay
    if replay["verdict"] == "REJECTED":
        record["status"] = "REPLAY_REJECTED"
    # Replay finalizes an already finalized fresh record.  Identity always
    # covers the content body, never a previous identity field.
    body = {key: value for key, value in record.items() if key != "identity"}
    refusal = _is_refusal(record["evidence"]["execution"])
    try:
        record["identity"] = compiler.digest(body)
        compiler.canonical(record)  # Include the identity field in the final byte budget.
    except LanguageError as error:
        if error.code != "ARTIFACT_RESOURCE_LIMIT":
            raise
        if not refusal:
            from .execution_refusal import publication_failure
            execution = record["evidence"]["execution"]
            if meter is None or execution is None or execution.get("format") != compiler.RECEIPT_FORMAT:
                raise
            refused = publication_failure(execution, meter, "workflow_publication", error.code)
            record = {**record, "evidence": {**record["evidence"], "execution": refused}}
        return _bounded_refusal(record, body)
    return record


def _input_failure(source, error):
    try:
        raw = _source_bytes(source)
    except (TypeError, ValueError, UnicodeError):
        raw = b""
    record = _base_record(raw, ())
    record["layers"]["author"] = _error_outcome(error, fallback="SOURCE_TYPE")
    for name in ("admit", "compile", "execute", "verify"):
        record["layers"][name] = _not_attempted("workflow source inputs were rejected")
    record["status"] = "REJECTED"
    return record


def review_composed_native_workflow(
    source, request, workflow, module_lock, selection, *, dependencies=(), expected_selection_sha256,
    host_selection, proof_backend,
):
    """Review one independently pinned governed composition with its selected native backend."""
    from .workflow_native import review

    return review(
        source, request, workflow, module_lock, selection, dependencies=dependencies,
        expected_selection_sha256=expected_selection_sha256, host_selection=host_selection,
        proof_backend=proof_backend,
    )


def certify_composed_workflow(source, request, module_lock, *, expected_lock_sha256, host_selection,
                              proof_backend, dependencies=()):
    """Certify an original host-selected study and retain its governed workflow for fresh review."""
    from .workflow_native import certify

    return certify(
        source, request, module_lock, dependencies=dependencies, expected_lock_sha256=expected_lock_sha256,
        host_selection=host_selection, proof_backend=proof_backend,
    )


def _selected_lock_pin(original, expected_digest):
    from .modules import MAX_LOCK_BYTES

    if original is None and expected_digest is None:
        return None
    if (type(original) is not bytes or not 0 < len(original) <= MAX_LOCK_BYTES
            or type(expected_digest) is not str or raw_digest(original) != expected_digest):
        raise LanguageError("MODULE_LOCK_SELECTION", "Supply the original module lock and its approved raw SHA-256")
    return expected_digest


def run_workflow(source: bytes | str, *, dependencies=(), source_packages=(), source_package_policy=None, inputs=None, binding=None,
                 limits=None, request=None, requests=None, attachments=None, producer_host=None,
                 proof_backend=None, host_selection=None, module_lock=None, module_lock_sha256=None) -> dict[str, Any]:
    """Author, admit, compile, execute, verify, and self-replay fresh source.

    ``request`` is the independently adopted scalar-linear/bounded-mean request.
    ``requests`` supplies original verification request bytes by scientific block name.
    ``attachments`` maps canonical SHA-256 names to original evidence bytes.
    ``source_packages`` supplies independently selected, locally loaded source package snapshots.
    ``source_package_policy`` requires active, independently reviewed source manifests
    for all imported external source libraries.
    ``producer_host`` supplies independently pinned foreign bindings and their originals.
    ``host_selection`` binds the bounded composed certificate to an independently
    approved installed candidate and current trust, with the source-default execution.
    An optional ``module_lock`` and ``module_lock_sha256`` independently pin
    the exact original import graph for execution and replay.
    Pure inputs use the exact values accepted by the existing compiler API.

    The returned dictionary is deterministic exact JSON data.  A scientific
    ``OPEN`` result and a failed execution receipt are outcomes, not exceptions.
    Ordinary invalid inputs are represented in the responsible layer.
    """
    try:
        lock_pin = _selected_lock_pin(module_lock, module_lock_sha256)
        raw, pinned, roster = _workflow_sources(source, dependencies, source_packages, source_package_policy)
        if lock_pin is not None:
            from .modules import validate_lock

            validate_lock(raw, module_lock, pinned)
        host_binding = None
        if host_selection is not None:
            if (type(host_selection) is not ComposedWorkflowHostSelection or roster or source_package_policy is not None
                    or inputs is not None or binding is not None or limits is not None or requests or attachments
                    or producer_host is not None or proof_backend is not None):
                raise LanguageError("COMPOSED_WORKFLOW_HOST_SCOPE",
                                    "The host selection covers the original composed request and source-default execution")
            host_binding = host_selection.bind(raw, pinned, request)
    except (LanguageError, VerificationError, TypeError, ValueError, UnicodeError) as error:
        return _finalize(_input_failure(source, error), _unsupported("no replayable evidence was produced"))
    from .research_record import ACTIVE, note_origin
    book = ACTIVE.get()
    if book is not None:
        if roster:
            book.document("package", roster)
            from .modules import resolve
            book.document("applied-lock", resolve(raw, pinned).lock)
        for original in pinned:
            if _digest(original) not in book.objects:
                book.add("dependency" if book.operation == "workflow" else "workflow-dependency", original)
        if type(request) is bytes:
            note_origin("request", request)
        if type(requests) is dict:
            for label, original in requests.items():
                if type(label) is str and type(original) is bytes:
                    note_origin("request", original, slot=label)
        if type(attachments) is dict:
            for label, original in attachments.items():
                if type(label) is str and type(original) is bytes:
                    note_origin("asset-origin", original, slot=label)
    return _run_resolved_workflow(raw, pinned, roster, source_package_policy=source_package_policy,
                                  inputs=inputs, binding=binding, limits=limits, request=request, requests=requests,
                                  attachments=attachments, producer_host=producer_host, proof_backend=proof_backend,
                                  host_binding=host_binding, original_lock_pin=lock_pin)


def _run_resolved_workflow(raw, pinned, roster, *, source_package_policy=None, inputs=None, binding=None,
                           limits=None, request=None, requests=None, attachments=None, producer_host=None,
                           proof_backend=None, host_binding=None, original_lock_pin=None):
    """Execute and replay the same resolved source closure used by subsequent native checks."""
    meter = {}
    record = _run(raw, pinned, meter=meter, inputs=inputs, binding=binding, limits=limits,
                  request=request, requests=requests, attachments=attachments,
                  producer_host=producer_host, proof_backend=proof_backend)
    if roster:
        record["source"]["source_packages"] = roster
    if original_lock_pin is not None:
        record["request"]["module_lock_original_sha256"] = original_lock_pin
    if host_binding is not None:
        record["request"]["host_selection"] = host_binding
    try:
        verify_verdict = record["layers"].get("verify", {}).get("verdict")
        if proof_backend is not None and verify_verdict in {"REJECTED", "UNSUPPORTED"}:
            replay = _not_attempted("explicitly requested native verification did not succeed")
        elif record["evidence"]["execution"] is None and record["evidence"]["verification"] is None:
            replay = _unsupported("no replayable evidence was produced")
        else:
            fresh = _replay_evidence(
                raw, pinned, record["evidence"], inputs=inputs, request=request,
                requests=requests, attachments=attachments, producer_host=producer_host,
                proof_backend=proof_backend,
            )
            if source_package_policy is not None and source_package_policy.authorize(roster) != roster:
                raise LanguageError("SOURCE_PACKAGE_ADMISSION", "package admission changed during execution")
            replay = _replay_success(fresh)
    except (LanguageError, VerificationError, TypeError, ValueError, RecursionError, OverflowError) as error:
        replay = _error_outcome(error, fallback="REPLAY_FAILED")
    return _finalize(record, replay, meter=meter)


def replay_workflow(source: bytes | str, workflow: dict[str, Any], *, dependencies=(), source_packages=(), source_package_policy=None, inputs=None,
                    request=None, requests=None, attachments=None, producer_host=None,
                    proof_backend=None, host_selection=None, module_lock=None, module_lock_sha256=None) -> dict[str, Any]:
    """Re-evaluate current input and reject stale or altered workflow evidence.

    Pure binding names, limits, and inline inputs are recovered from the
    supplied execution receipt. For a terminal refusal with nonempty inputs,
    supply the original typed inputs separately. A certificate request is used
    only when separately supplied to replay, never from the candidate record. Dependencies, scientific
    request bytes, and attachments remain explicit replay inputs.
    """
    old_request = workflow.get("request") if isinstance(workflow, dict) else None
    old_producer = old_request.get("producer_host") if type(old_request) is dict else None
    archived_readout = old_producer.get("readout_publication") if type(old_producer) is dict else None
    from .producer_host import ProducerHost

    current_readout = (producer_host.evidence().get("readout_publication")
                       if type(producer_host) is ProducerHost else None)
    if archived_readout != current_readout:
        error = LanguageError("PRODUCER_READOUT_SELECTION", "Replay requires the same independently selected readout")
        return _finalize(_input_failure(source, error), _error_outcome(error, fallback="REPLAY_FAILED"))
    try:
        lock_pin = _selected_lock_pin(module_lock, module_lock_sha256)
        recorded_lock = old_request.get("module_lock_original_sha256") if type(old_request) is dict else None
        if recorded_lock != lock_pin:
            raise LanguageError("MODULE_LOCK_SELECTION", "Replay requires the same independently selected original lock")
    except LanguageError as error:
        return _finalize(_input_failure(source, error), _error_outcome(error, fallback="REPLAY_FAILED"))
    if (type(old_request) is dict and "native_backend" in old_request
            and old_request["native_backend"] != _selected_workflow_kernel(proof_backend)):
        error = LanguageError("WORKFLOW_NATIVE_BACKEND", "Replay requires the original proof environment and compiler")
        return _finalize(_input_failure(source, error), _error_outcome(error, fallback="REPLAY_FAILED"))
    recorded_host = type(old_request) is dict and "host_selection" in old_request
    if recorded_host and host_selection is None:
        error = LanguageError("COMPOSED_WORKFLOW_HOST_SELECTION", "Replay requires the independently selected host originals")
        return _finalize(_input_failure(source, error), _error_outcome(error, fallback="REPLAY_FAILED"))
    old_source = workflow.get("source") if isinstance(workflow, dict) else None
    old_packages = old_source.get("source_packages") if isinstance(old_source, dict) else None
    if (source_package_policy is None and type(old_packages) is list
            and any(type(row) is dict and "admission" in row for row in old_packages)):
        diagnostic = LanguageError("SOURCE_PACKAGE_POLICY", "replay requires the host's source package admission policy")
        return _finalize(_input_failure(source, diagnostic), _error_outcome(diagnostic, fallback="REPLAY_FAILED"))
    if not isinstance(dependencies, (bytes, str)):
        try:
            # Fresh evaluation and old-receipt replay must consume the same
            # pinned bytes even when the caller supplies a one-shot iterator.
            dependencies = tuple(dependencies)
        except TypeError:
            pass
    if type(source_packages) is list:
        from .modules import MAX_MODULES
        source_packages = tuple(source_packages[:MAX_MODULES + 1])
    replay_packages = source_packages
    if type(source_packages) is not tuple:
        try:
            source_packages, replay_packages = tee(source_packages)
        except (TypeError, LanguageError):
            pass
    old_evidence = workflow.get("evidence", {}) if isinstance(workflow, dict) else {}
    old_execution = old_evidence.get("execution") if isinstance(old_evidence, Mapping) else None
    binding = limits = None
    fresh_inputs = inputs
    if host_selection is None:
        binding = old_execution.get("binding", "result") if isinstance(old_execution, Mapping) else None
        limits = old_execution.get("limits") if isinstance(old_execution, Mapping) else None
        if fresh_inputs is None and isinstance(old_execution, Mapping) and isinstance(old_execution.get("inputs"), Mapping):
            try:
                fresh_inputs = {name: compiler.decode_value(value) for name, value in old_execution["inputs"].items()}
            except (LanguageError, TypeError, ValueError, RecursionError):
                # Fresh evaluation and the actual replay route will retain the
                # concrete failure; malformed stored inputs are never trusted.
                fresh_inputs = None
    # This fresh run is intentional even when the old record is malformed: a
    # changed current input must never be answered by replaying a cached value.
    fresh = run_workflow(
        source, dependencies=dependencies, source_packages=source_packages, source_package_policy=source_package_policy,
        inputs=fresh_inputs, binding=binding, limits=limits,
        request=request, requests=requests, attachments=attachments, producer_host=producer_host,
        proof_backend=proof_backend, host_selection=host_selection,
        module_lock=module_lock, module_lock_sha256=module_lock_sha256,
    )
    if host_selection is not None and "host_selection" not in fresh["request"]:
        return _finalize(fresh, deepcopy(fresh["layers"]["author"]))
    if lock_pin is not None and "module_lock_original_sha256" not in fresh["request"]:
        return _finalize(fresh, deepcopy(fresh["layers"]["author"]))
    try:
        raw, pinned, roster = _workflow_sources(source, dependencies, replay_packages, source_package_policy)
        old_core = _core(workflow)
        _check_recorded_verification(old_core)
        if _is_refusal(old_execution):
            if old_evidence["compilation"] is None:
                raise LanguageError("WORKFLOW_RESOURCE_LIMIT", "Replay the execution refusal separately")
            if inputs is None and old_execution["input_count"]:
                raise LanguageError("REPLAY_INPUTS_REQUIRED", "Resupply original typed inputs for this refusal")
        new_core = _core(fresh)
        if (type(old_core["source"]) is not dict or old_core["source"].get("source_packages", []) != roster
                or new_core["source"].get("source_packages", []) != roster):
            raise LanguageError("WORKFLOW_REPLAY_MISMATCH", "the current source package selection or its admission changed")
        if (not isinstance(old_core["request"], dict)
                or old_core["request"].get("producer_host") != new_core["request"].get("producer_host")):
            raise LanguageError("WORKFLOW_REPLAY_MISMATCH", "The independently supplied producer registry or its originals changed")
        producer_selection = new_core["request"].get("producer_host", {})
        if "confirmation_access" in producer_selection and fresh["evidence"]["compilation"] is None:
            raise LanguageError("CAMPAIGN_CONFIRMATION_EXECUTION", "The adopted confirmation execution could not be reconstructed")
        if new_core["request"].get("host_selection") != old_core["request"].get("host_selection"):
            raise LanguageError("COMPOSED_WORKFLOW_HOST_SELECTION", "The original host selection differs from this replay")
        preserve_failed_native = (proof_backend is not None and
                                  fresh["layers"]["verify"]["verdict"] in {"REJECTED", "UNSUPPORTED"})
        if not preserve_failed_native:
            replayed = _replay_evidence(
                raw, pinned, old_evidence, inputs=inputs, request=request,
                requests=requests, attachments=attachments, producer_host=producer_host,
                proof_backend=proof_backend,
            )
        if (compiler.canonical(old_core) != compiler.canonical(new_core)
                or workflow["status"] != fresh["status"]
                or compiler.canonical(workflow["layers"]["replay"]) != compiler.canonical(fresh["layers"]["replay"])):
            raise LanguageError(
                "WORKFLOW_REPLAY_MISMATCH",
                "current source, inputs, module, compiler, requests, layers, or evidence differ from the supplied workflow",
            )
        if source_package_policy is not None and source_package_policy.authorize(roster) != roster:
            raise LanguageError("SOURCE_PACKAGE_ADMISSION", "package admission changed during replay")
        replay = (deepcopy(fresh["layers"]["replay"]) if preserve_failed_native
                  else _replay_success(replayed))
    except (LanguageError, VerificationError, TypeError, ValueError, RecursionError, OverflowError) as error:
        replay = _error_outcome(error, fallback="REPLAY_FAILED")
    return _finalize(fresh, replay)


def revise(source, *, record, dependencies=(), selected=None, freeze_only=False):
    """Compare two source-defined development transitions in a fresh private record."""
    from .development_comparison import develop
    return develop(source, record=record, dependencies=dependencies,
                   selected=selected, freeze_only=freeze_only)


def native_proposal_review(source, strategy, dependencies=()):
    """Reuse the existing native study comparator for external development proposals."""
    from .native_proposal_review import bind
    return bind(source, strategy, dependencies)


def scientific_proposal_policy(source, dependencies=()):
    """Separate the proposed scientific modes from their bounded selection procedure."""
    from .scientific_proposals import prepare
    return prepare(source, dependencies)


def preview_study_proposal(source, *, proposal=None, dependencies=()):
    """Use the study command's source-only bounded menu and candidate retyping."""
    from .studies.proposal import inspect

    from .studies.program import preflight_study

    raw = _source_bytes(source)
    preflight_study(raw, proposal=True)
    return inspect(raw, dependencies, proposal=proposal)


def scientific_proposal(opportunity, **controls):
    """Host-only opportunity. No default agent or assessor."""
    from .proposal_exchange import exchange
    return exchange(opportunity, **controls)


def author_session(journal, source, dependencies=(), **policy):
    """Host factory for a bounded source-only author session. No execution capability."""
    from .agent_session import AgentSession
    return AgentSession(journal, source, dependencies, **policy)


__all__ = [
    "registry", "editor_metadata", "diagnose_source", "render_diagnosis",
    "diff_sources", "explain_change", "reconstruct_impact", "replay_edit_impact",
    "author_session", "revise", "scientific_proposal_policy", "scientific_proposal", "native_proposal_review",
    "preview_study_proposal", "study_source", "study_file", "simulate", "estimate", "cycle",
    "assess_answers", "inspect_answers", "prepare_answer_task", "replay_answers",
    "AUTHORITY", "FORMAT", "LAYERS", "PROFILES", "inspect_compatibility", "certify_composed_workflow", "inspect_workflow", "replay_workflow",
    "prepare_composed_host_selection", "review_composed_native_workflow", "run_workflow", "verify_compiled",
]


def cycle(source: bytes, *, dependencies=(), binding=None, receipt=None) -> dict:
    """Compare a declared change with its baseline in an authored scenario.

    Replay uses the original source and imports. This interface has no reader
    for held observations, independent scoring, or feedback to an editor.
    """
    from .graph_cycle import cycle as compare_scenario

    return compare_scenario(source, dependencies=dependencies, binding=binding, receipt=receipt)


def estimate(source: bytes, *, dependencies=(), binding=None, inventory=None, access=None, receipt=None) -> dict:
    """Run or replay a declared feasible-set search against fit evidence.

    Supply original source and dependency bytes even on replay. Custody mode
    requires fresh host access. Held comparisons belong to a separate assessment.
    Retained alternatives include possibilities the available work could not exclude.
    """
    from .graph_inference import estimate as search

    return search(source, dependencies=dependencies, binding=binding, inventory=inventory,
                  access=access, receipt=receipt)


def simulate(source: bytes, *, dependencies=(), binding=None, inventory=None, access=None,
             directory=None, resume=None, pause_after=None, segment_size=32, receipt=None) -> dict:
    """Execute an explicit investigation simulation or reconstruct a saved calculation.

    Use source and dependency bytes for both operations. Source scenarios
    need no reader. Custody mode requires the independent host inventory and
    prediction access. A checked study schedule alone grants no authority.
    """
    from .graph_runtime import simulate as execute

    return execute(source, dependencies=dependencies, binding=binding, inventory=inventory, access=access,
                   directory=directory, resume=resume, pause_after=pause_after, segment_size=segment_size,
                   receipt=receipt)


def _study_plan_locks(plan, parent, module_lock, module_lock_sha256, parent_module_lock, parent_module_lock_sha256):
    if _selected_lock_pin(module_lock, module_lock_sha256) is not None and not plan:
        raise LanguageError("STUDY_PHASE", "Select a graph module lock only for plan inspection")
    if _selected_lock_pin(parent_module_lock, parent_module_lock_sha256) is not None and (
            not plan or parent is None):
        raise LanguageError("STUDY_PHASE", "Select the previous graph lock only with a parent plan")


def study_source(source, *, asset=None, plan=False, parent=None, receipt=None,
                 dependencies=None, parent_dependencies=None,
                 module_lock=None, module_lock_sha256=None,
                 parent_module_lock=None, parent_module_lock_sha256=None,
                 original=None, develop=None, freeze_only=False, selected=None, **controls):
    """Study original bytes without permitting adjacent filesystem access.

    Omitted parent modules inherit the explicit current originals. Pass ()
    for a parent with its own installed closure and no supplied originals.
    For graph plans, pair module_lock and parent_module_lock bytes with
    their own approved raw SHA-256 values. Locks never supply dependencies.
    For a reviewed plan, pass adopted_plan bytes and adopted_plan_sha256
    together and repeat the same pair for issue, assessment and replay.
    """
    from .studies import encoded
    from .studies.program import execute_program, _module_originals
    from .studies.source_plan import inspect_study

    if "data_root" in controls:
        raise LanguageError("STUDY_PHASE", "Use study_file with a data root or supply an in-memory asset reader")
    _study_plan_locks(plan, parent, module_lock, module_lock_sha256, parent_module_lock, parent_module_lock_sha256)
    if parent_dependencies is not None and (not plan or parent is None):
        raise LanguageError("STUDY_PHASE", "Compare library sources with a parent plan")
    if (controls.get("adopted_plan") is None) != (controls.get("adopted_plan_sha256") is None):
        raise LanguageError("STUDY_PHASE", "Supply the reviewed original plan and its approved SHA-256 together")
    if type(plan) is not bool or type(freeze_only) is not bool:
        raise LanguageError("STUDY_PHASE", "Use explicit Boolean phase options")
    if sum((plan, original is not None, develop is not None)) > 1:
        raise LanguageError("STUDY_PHASE", "Use one phase at a time")
    if plan or develop is not None or original is not None:
        from .studies.program import preflight_study

        preflight_study(source, plan=plan, original=original, develop=develop, receipt=receipt,
                        issue_only=controls.get("issue_only", False), issued=controls.get("issued"),
                        proof_backend=controls.get("proof_backend"),
                        locks=module_lock is not None or parent_module_lock is not None)
        dependencies = _module_originals(dependencies, controls.pop("archive_dependencies", None))
        if dependencies and (develop is not None or original is not None):
            raise LanguageError("STUDY_PHASE", "Separate equation dependencies from development and data-only prediction")
    if develop is not None:
        if asset is not None or controls or receipt is not None or parent is not None:
            raise LanguageError("STUDY_PHASE", "Separate editor development from prediction, scoring and replay")
        from .research_record import note_originals
        from ...core.errors import VerificationError
        note_originals(source)
        try:
            return revise(source, record=develop, selected=selected, freeze_only=freeze_only)
        except VerificationError as error:
            raise LanguageError(error.code, "Use a complete bounded development policy and its unchanged selection") from error
    if selected is not None or freeze_only:
        raise LanguageError("STUDY_PHASE", "Use selection and freeze options only with --develop")
    if original is not None:
        if (asset is not None or parent is not None or controls.get("issue_only") is not True
                or set(controls) - {"issue_only", "proof_backend"}):
            raise LanguageError("STUDY_PHASE", "An exact data-only map is restricted to --issue-only")
        from .studies.typed_prediction import issue
        report = issue(source, original, proof_backend=controls.get("proof_backend"))
        if receipt is not None and encoded(report) != encoded(receipt):
            raise LanguageError("STUDY_REPLAY_MISMATCH", "The predictor, declared inputs or result changed")
        return report
    if parent is not None and not plan:
        raise LanguageError("STUDY_PHASE", "Use plan=True to inspect the previous source")
    if plan:
        if asset is not None or controls:
            raise LanguageError("STUDY_PHASE", "Source inspection has no execution or data capabilities")
        report = inspect_study(source, parent=parent, dependencies=dependencies, parent_dependencies=parent_dependencies,
                               expected_lock=module_lock, parent_lock=parent_module_lock)
        if receipt is not None and encoded(report) != encoded(receipt):
            raise LanguageError("STUDY_REPLAY_MISMATCH", "The authored study plan changed")
        return report

    def missing(key, node):
        raise LanguageError("STUDY_ASSET", f"Missing authorized original for {key}", node.span)

    try:
        return execute_program(source, missing if asset is None else asset, receipt=receipt,
                               dependencies=dependencies, **controls)
    except LanguageError:
        raise
    except (ArithmeticError, ValueError, KeyError, TypeError, RecursionError) as error:
        raise LanguageError("STUDY_CONTRACT", str(error)) from error


def study_file(path, *, plan=False, parent=None, receipt=None, dependencies=None, parent_dependencies=None,
               data_root=None,
               module_lock=None, module_lock_sha256=None, parent_module_lock=None, parent_module_lock_sha256=None,
               **controls):
    """Read opted-in adjacent modules at the source location for each study independently.

    For an unpacked evidence study, data_root selects the sole directory of
    declared input files for issue, assessment and replay. Omit it to keep
    the adjacent-data convention. Access follows the evidence stage.
    """
    if data_root is not None and (plan or any(k in controls for k in ("develop", "original", "selected", "freeze_only"))):
        raise LanguageError("STUDY_PHASE", "Select a data root only for evidence issuance and assessment")
    from pathlib import Path
    from .studies.adjacent import originals, module_sources
    from .studies.program import run_file, _read_source, _module_originals

    if type(plan) is not bool:
        raise LanguageError("STUDY_PHASE", "Use a Boolean plan flag")
    _study_plan_locks(plan, parent, module_lock, module_lock_sha256, parent_module_lock, parent_module_lock_sha256)
    if (parent is not None and not plan) or (parent_dependencies is not None and parent is None):
        raise LanguageError("STUDY_PHASE", "Compare library sources only with a parent plan")
    if (controls.get("adopted_plan") is None) != (controls.get("adopted_plan_sha256") is None):
        raise LanguageError("STUDY_PHASE", "Supply the reviewed original plan and its approved SHA-256 together")
    path = Path(path)
    if plan:
        explicit = _module_originals(dependencies, controls.pop("archive_dependencies", None))
        if controls:
            raise LanguageError("STUDY_PHASE", "Source inspection has no execution or data capabilities")
        from .studies.program import preflight_study

        source = _read_source(path)
        preflight_study(source, plan=True, receipt=receipt, modules=bool(explicit),
                        locks=module_lock is not None or parent_module_lock is not None)
        selected = originals(path, source, explicit)
        previous = prior = None
        if parent is not None:
            parent = Path(parent)
            previous = _read_source(parent)
            # Never treat a sibling found beside the candidate as an original
            # beside its parent. Inherit only the caller's explicit inputs.
            supplied = explicit if parent_dependencies is None else module_sources(parent_dependencies)
            preflight_study(previous, plan=True, modules=bool(supplied), locks=parent_module_lock is not None)
            prior = originals(parent, previous, supplied)
        return study_source(source, plan=True, receipt=receipt, parent=previous,
                            dependencies=selected, parent_dependencies=prior,
                            module_lock=module_lock, module_lock_sha256=module_lock_sha256,
                            parent_module_lock=parent_module_lock, parent_module_lock_sha256=parent_module_lock_sha256)
    if any(k in controls for k in ("develop", "original", "selected", "freeze_only")):
        return study_source(_read_source(path), receipt=receipt, dependencies=dependencies, **controls)
    return run_file(path, receipt=receipt, dependencies=dependencies, data_root=data_root, **controls)
