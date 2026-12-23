"""Source-bound formal inputs and scoped replay for scientific-language review."""

from ..core.budget import Limits
from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..core.identity import build_identity, registry_identity
from ..core.lean_audit import ALLOWED
from ..core.lean_bridge import LeanInstallation
from ..language.v1 import compiler_native, compiler_worker
from ..language.v1.certificates import decode_diagnostic_document
from ..language.v1.modules import MAX_LOCK_BYTES, MAX_MODULES, MAX_SOURCE_BYTES
from ..policy.trust_snapshot import TrustSnapshot
from .attestations import require_independent_reviewer
from .geolean_handoff_common import authenticate, fields, original_reader
from .planned_artifacts import canonical_path
from .workload_measurement import _digest


FORMAT = "scicert-w54-ordered-worker-review/1"
CANDIDATE = "W39-LANG03-coupled-diffusion"
_SELECTION_LIMITS = Limits(bytes=65_536, depth=24, nodes=10_000)
_SOURCE_ROLE = "original_language_1_0_source"
_REQUEST_ROLE = "original_compiler_input_request"
_EVENT_ARGUMENT = {
    "call": "function",
    "return": "function",
    "parallel_start": "tasks",
    "task_start": "index",
    "task_success": "index",
    "iteration": "iteration",
    "binding": "name",
}


W39_REVIEW_INPUT_FORMAT = "scicert-w54-w39-review-inputs/1"
_W39_ROLES = {
    "W39-LANG01": ("input_identities", (
        "original_source", "case_registration", "language_grammar", "acceptance_findings",
    )),
    "W39-LANG02": ("inputs", (
        "division_original", "while_limit_original", "failure_request", "success_request", "acceptance_findings",
    )),
    "W39-LANG03": ("original_inputs", (
        "original_language_1_0_source", "original_compiler_input_request", "archived_lowering_and_expected_value",
    )),
}


def _selected(raw, expected_sha256, code):
    require(type(raw) is bytes and 0 < len(raw) <= _SELECTION_LIMITS.bytes
            and raw_digest(raw) == expected_sha256, code)
    document = decode(raw, _SELECTION_LIMITS)
    require(type(document) is dict, code)
    return document


def _original(raw, role, reference, limit):
    code = "W54_LANGUAGE_WORKER_ORIGINAL"
    require(type(raw) is bytes and 0 < len(raw) <= limit, code, path=role)
    pin = raw_digest(raw)
    require(type(reference) is dict and type(reference.get("bytes")) is int
            and reference["bytes"] == len(raw) and reference.get("sha256") == pin, code, path=role)
    return pin


def bind_w39_review_originals(requests, *, expected_request_digests, original, restricted=frozenset()):
    """Bind the three registered W39 review requests before formal intake.

    The host independently selects the exact request digests. The original
    reader resolves each material by its raw content digest. This step makes
    the proof request reproducible and retains its pending obligations.
    """
    code = "W54_LANGUAGE_FORMAL_REQUEST"
    fields(requests, _W39_ROLES, code)
    fields(expected_request_digests, _W39_ROLES, code)
    read = original_reader(original, restricted, prefix="W54_LANGUAGE_FORMAL")
    bound = {}
    for check, (selector, roles) in _W39_ROLES.items():
        expected_pin = expected_request_digests[check]
        require(type(expected_pin) is str and expected_pin not in restricted, code, path=check)
        request = _selected(requests[check], expected_pin, code)
        request_task = f"PROOF-REQUEST-{check}"
        formal_task = f"GL-{check}"
        handoff = formal_task + "-HANDOFF"
        intake = f"GEOLEAN-IN-{check}"
        publication = f"{check}-PUBLISH-INPUTS"
        require(request.get("format") == "scicert-formal-proof-request/1"
                and request.get("task_id") == request_task
                and request.get("formal_task") == formal_task
                and request.get("requested_handoff") == handoff
                and request.get("scicert_intake_task") == intake
                and request.get("original_publication_task") == publication, code, path=check)
        candidate = request.get("candidate")
        require(type(candidate) is dict and candidate.get("language_version") == "1.0"
                and type(candidate.get(selector)) is dict, code, path=check)
        references = candidate[selector]
        materials = {}
        for role in roles:
            locator = f"{check}/{role}"
            reference = fields(references.get(role), ("path", "bytes", "sha256", "revision"), code)
            size, digest = reference["bytes"], reference["sha256"]
            require(type(reference["path"]) is str and canonical_path(reference["path"])
                    and type(size) is int and 0 < size <= MAX_SOURCE_BYTES
                    and type(reference["revision"]) is str and reference["revision"], code, path=locator)
            require(len(read(digest, limit=size)) == size, "W54_LANGUAGE_FORMAL_LENGTH", path=locator)
            materials[role] = reference
        require({role for role, ref in references.items() if type(ref) is dict and "sha256" in ref}
                == set(roles), code, path=check)

        proposition = request.get("proposition")
        pending = request.get("pending_inputs")
        require(type(proposition) is dict and type(proposition.get("premises")) is list
                and proposition["premises"] and type(proposition.get("formal_requirements")) is list
                and proposition["formal_requirements"] and type(pending) is list
                and pending, code, path=check)
        bound[check] = {
            "request_task": request_task,
            "request_sha256": expected_pin,
            "originals": materials,
            "proposition": proposition,
            "pending_inputs": pending,
            "original_publication_task": publication,
            "geolean_handoff": handoff,
            "scicert_intake_task": intake,
        }
    return {
        "format": W39_REVIEW_INPUT_FORMAT,
        "status": "ORIGINAL_REQUESTS_BOUND",
        "checks": bound,
        "validation_state": "NOT_RUN",
    }


def review_ordered_worker(
    target_request: bytes,
    independent_reference: bytes,
    *,
    expected_target_sha256: str,
    expected_reference_sha256: str,
    source: bytes,
    input_request: bytes,
    certificate: bytes,
    proof_backend,
    proof_source,
):
    """Replay the adopted discrete target against host-selected byte digests.

    Host policy supplies the two expected digests and the approved proof
    installation. The certificate supplies no trusted review decisions.
    """
    target_code = "W54_LANGUAGE_WORKER_TARGET"
    request = _selected(target_request, expected_target_sha256, target_code)
    candidate = request.get("candidate")
    require(request.get("format") == "scicert-formal-proof-request/1"
            and request.get("task_id") == "PROOF-REQUEST-W39-LANG03"
            and type(candidate) is dict and candidate.get("id") == CANDIDATE
            and candidate.get("language_version") == "1.0"
            and candidate.get("translation_receipt_format") == compiler_native.CERTIFICATE_FORMAT,
            target_code)
    target = fields(candidate.get("target"), (
        "binding", "type", "scheduler_indices", "status", "value",
        "reference_steps", "reference_ordered_events",
    ), target_code)
    require((target["binding"], target["type"], target["status"]) == ("result", "Array<State>", "SUCCESS"),
            target_code)
    require(type(target["reference_steps"]) is int and type(target["reference_ordered_events"]) is int
            and type(target["scheduler_indices"]) is list
            and all(type(index) is int for index in target["scheduler_indices"]), target_code)
    originals = candidate.get("original_inputs")
    require(type(originals) is dict, target_code)
    original_pins = {
        _SOURCE_ROLE: _original(source, _SOURCE_ROLE, originals.get(_SOURCE_ROLE), MAX_SOURCE_BYTES),
        _REQUEST_ROLE: _original(input_request, _REQUEST_ROLE, originals.get(_REQUEST_ROLE), 16_384),
    }

    reference_code = "W54_LANGUAGE_WORKER_REFERENCE"
    reference = _selected(independent_reference, expected_reference_sha256, reference_code)
    require(reference.get("task_id") == "SCL-T22-REFERENCE-FIXTURE"
            and reference.get("candidate") == CANDIDATE
            and reference.get("originals") == {role: originals[role] for role in original_pins},
            reference_code)
    expected = fields(reference.get("expected"), (
        "status", "value", "steps", "failure_span", "trace_fields", "trace",
    ), reference_code)
    expected_trace = expected["trace"]
    require(expected["trace_fields"] == ["event", "original_start_byte", "event_argument"]
            and type(expected_trace) is list
            and all(type(row) is list and len(row) == 3 and type(row[0]) is str
                    and row[0] in _EVENT_ARGUMENT and type(row[1]) is int
                    and type(row[2]) is (str if row[0] in {"call", "return", "binding"} else int)
                    for row in expected_trace)
            and type(expected["steps"]) is int
            and expected["status"] == target["status"] and expected["value"] == target["value"]
            and expected["steps"] == target["reference_steps"] and expected["failure_span"] is None
            and len(expected_trace) == target["reference_ordered_events"]
            and [row[2] for row in expected_trace if row[0] == "task_success"] == target["scheduler_indices"],
            reference_code)

    require(type(certificate) is bytes, "BYTE_INPUT_REQUIRED")
    artifact = decode_diagnostic_document(certificate)
    require(type(artifact) is dict, "W54_LANGUAGE_WORKER_CERTIFICATE")
    evidence = artifact.get("evidence")
    require(type(evidence) is dict and evidence.get("profile") == compiler_worker.PROFILE,
            "W54_LANGUAGE_WORKER_PROFILE")
    replay = compiler_native.replay_native(
        source, artifact, input_request=input_request, proof_backend=proof_backend, proof_source=proof_source,
    )
    proof = replay["verification"]
    require(proof["accepted"] is True and proof["kernel_checked"] is True
            and proof["per_input_kernel_proof"] is True
            and proof["method_audits"].keys() == set(compiler_worker.METHODS)
            and proof["input_audits"].keys() == set(compiler_worker.INPUTS)
            and all(audit["printed"] is True and audit["passed"] is True
                    for audits in (proof["method_audits"], proof["input_audits"]) for audit in audits.values()),
            "W54_LANGUAGE_WORKER_PROOF")
    execution = replay["evidence"]["execution"]
    outcome_code = "W54_LANGUAGE_WORKER_OUTCOME"
    require(all(execution[key] == expected[key] for key in ("status", "value", "steps", "failure_span")),
            outcome_code)
    trace = execution["trace"]
    require(all(event["event"] in _EVENT_ARGUMENT for event in trace), outcome_code)
    projected = [[event["event"], event["span"][0], event[_EVENT_ARGUMENT[event["event"]]]] for event in trace]
    require(projected == expected_trace, outcome_code)

    return {
        "format": FORMAT,
        "status": "SCOPED_TRANSLATION_REVIEWED",
        "candidate": CANDIDATE,
        "profile": compiler_worker.PROFILE,
        "target_request_sha256": expected_target_sha256,
        "independent_reference_sha256": expected_reference_sha256,
        "originals": original_pins,
        "certificate_sha256": raw_digest(certificate),
        "binding": target["binding"],
        "type": target["type"],
        "execution": execution,
        "proof": proof,
        "authority": replay["authority"],
    }


RECORD_MODULE_REVIEW = "scicert-w54-record-module-review/1"
RECORD_MODULE_TARGET = "scicert-w54-record-module-review-target/1"
RECORD_MODULE_REFERENCE = "scicert-w54-record-module-independent-reference/1"
_RECORD_OPTIONS = ("source", "dependency", "lock", "input_request", "reference")
_RECORD_CODE = "W54_LANGUAGE_RECORD_MODULE"


def review_record_module(target, certificate, *, expected_target_sha256, original, proof_backend, proof_source):
    """Independently select a nominal record-module target and recheck a fresh proof."""
    from ..language.v1 import compiler_record_modules

    selected = fields(_selected(target, expected_target_sha256, _RECORD_CODE + "_TARGET"),
                      ("format", "profile", "originals"), _RECORD_CODE + "_TARGET")
    profile = "canonical-locked-concrete-record-modules/1"
    require(selected["format"] == RECORD_MODULE_TARGET and selected["profile"] == profile,
            _RECORD_CODE + "_PROFILE")
    refs = fields(selected["originals"], _RECORD_OPTIONS, _RECORD_CODE + "_ORIGINALS")
    entries = {role: fields(ref, ("sha256", "bytes"), _RECORD_CODE + "_ORIGINALS") for role, ref in refs.items()}
    read = original_reader(original, {expected_target_sha256}, prefix=_RECORD_CODE)
    originals = {role: read(ref["sha256"], MAX_SOURCE_BYTES if role in ("source", "dependency") else _SELECTION_LIMITS.bytes)
                 for role, ref in entries.items()}
    require(len({raw_digest(raw) for raw in originals.values()}) == len(originals)
            and all(type(ref["bytes"]) is int and ref["bytes"] == len(originals[role])
                    for role, ref in entries.items()), _RECORD_CODE + "_ORIGINALS")
    expected = fields(decode(originals["reference"], _SELECTION_LIMITS),
                      ("format", "value", "method_audits", "input_audits"), _RECORD_CODE + "_REFERENCE")
    _, methods = compiler_record_modules.requirements()
    inputs = compiler_record_modules.INPUTS
    require(expected["format"] == RECORD_MODULE_REFERENCE and type(expected["value"]) is dict
            and expected["method_audits"] == sorted(methods) and expected["input_audits"] == sorted(inputs),
            _RECORD_CODE + "_REFERENCE")

    require(type(certificate) is bytes, "BYTE_INPUT_REQUIRED")
    artifact = decode_diagnostic_document(certificate)
    require(type(artifact) is dict and type(artifact.get("evidence")) is dict
            and artifact["evidence"].get("profile") == profile, _RECORD_CODE + "_PROFILE")
    result = compiler_native.replay_native(
        originals["source"], artifact, dependencies=(originals["dependency"],),
        module_lock=originals["lock"], input_request=originals["input_request"],
        proof_backend=proof_backend, proof_source=proof_source,
    )
    checked = result["verification"]
    require(checked["accepted"] is checked["kernel_checked"] is checked["per_input_kernel_proof"] is True
            and checked["method_audits"].keys() == set(methods) and checked["input_audits"].keys() == set(inputs)
            and all(audit["printed"] is True and audit["passed"] is True
                    for group in (checked["method_audits"], checked["input_audits"]) for audit in group.values()),
            _RECORD_CODE + "_PROOF")
    execution = result["evidence"]["execution"]
    require(execution["status"] == "SUCCESS" and execution["value"] == expected["value"],
            _RECORD_CODE + "_REFERENCE_DISAGREEMENT")
    return {
        "format": RECORD_MODULE_REVIEW, "status": "SCOPED_TRANSLATION_REVIEWED", "profile": profile,
        "target_sha256": expected_target_sha256, "certificate_sha256": raw_digest(certificate),
        "originals": entries, "execution": execution, "proof": checked, "authority": result["authority"],
    }


AFFINE_REVIEW_SELECTION = "scicert-w54-affine-call-review-selection/1"
AFFINE_REVIEW_REFERENCE = "scicert-w54-affine-call-independent-reference/1"
AFFINE_REVIEW_STATEMENT = "scicert-w54-affine-call-review-statement/1"
AFFINE_REVIEW_RESULT = "scicert-w54-affine-call-review/1"
PIPELINE_REVIEW_SELECTION = "scicert-w54-affine-pipeline-review-selection/1"
PIPELINE_REVIEW_REFERENCE = "scicert-w54-affine-pipeline-independent-reference/1"
PIPELINE_REVIEW_STATEMENT = "scicert-w54-affine-pipeline-review-statement/1"
PIPELINE_REVIEW_RESULT = "scicert-w54-affine-pipeline-review/1"
ARRAY_REVIEW_SELECTION = "scicert-w54-closed-array-review-selection/1"
ARRAY_REVIEW_REFERENCE = "scicert-w54-closed-array-independent-reference/1"
ARRAY_REVIEW_STATEMENT = "scicert-w54-closed-array-review-statement/1"
ARRAY_REVIEW_RESULT = "scicert-w54-closed-array-review/1"
SELECTED_COMPILATION = "scicert-w54-selected-compilation-review/1"
SELECTED_COMPILATION_REFERENCE = "scicert-w54-selected-compilation-reference/1"
SELECTED_COMPILATION_STATEMENT = "scicert-w54-selected-compilation-review-statement/1"
SELECTED_COMPILATION_RESULT = "scicert-w54-selected-compilation-review-result/1"
_SELECTED_COMPILATION_CODE = "W54_LANGUAGE_SELECTED_COMPILATION"
_COMPILATION_CONTEXT = (
    "candidate", "profile", "source_sha256", "reference_sha256", "producer", "reviewer",
    "proof_environment_sha256", "compiler_sha256",
)
_COMPILATION_NOT_ESTABLISHED = ("general_parser_correctness", "optimization", "effectful_execution", "ffi",
                                "scientific_validation", "full_language_review")


def affine_call_review_statement(selection):
    """Return the detached signing body for the selected affine reference."""
    return {"format": AFFINE_REVIEW_STATEMENT, **{field: selection[field] for field in _COMPILATION_CONTEXT}}


def affine_pipeline_review_statement(selection):
    """Return the detached signing body for the selected affine pipeline reference."""
    return {"format": PIPELINE_REVIEW_STATEMENT, **{field: selection[field] for field in _COMPILATION_CONTEXT}}


def closed_array_review_statement(selection):
    """Return the detached signing body for a selected finite array reference."""
    return {"format": ARRAY_REVIEW_STATEMENT, **{field: selection[field] for field in _COMPILATION_CONTEXT}}


def selected_compilation_review_statement(selection):
    """Return the approval body for the original program and reference closure."""
    return {"format": SELECTED_COMPILATION_STATEMENT,
            **{field: selection[field] for field in (*_COMPILATION_CONTEXT, "originals", "limits")}}


def review_affine_call(selection, certificate, *, expected_selection_sha256, original, trust, now, max_age,
                       proof_backend, proof_source):
    """Authenticate the independent affine-call reference before checking the candidate proof."""
    return _review_compilation(selection, certificate, expected_selection_sha256=expected_selection_sha256,
                               original=original, trust=trust, now=now, max_age=max_age,
                               proof_backend=proof_backend, proof_source=proof_source, profile="affine")


def review_affine_pipeline(selection, certificate, *, expected_selection_sha256, original, trust, now, max_age,
                           proof_backend, proof_source):
    """Authenticate the independent affine pipeline reference and replay its original ordered calls."""
    return _review_compilation(selection, certificate, expected_selection_sha256=expected_selection_sha256,
                               original=original, trust=trust, now=now, max_age=max_age,
                               proof_backend=proof_backend, proof_source=proof_source, profile="pipeline")


def review_closed_array(selection, certificate, *, expected_selection_sha256, original, trust, now, max_age,
                        proof_backend, proof_source):
    """Authenticate the independent array target and replay exact shape, reduction and result proofs."""
    return _review_compilation(selection, certificate, expected_selection_sha256=expected_selection_sha256,
                               original=original, trust=trust, now=now, max_age=max_age,
                               proof_backend=proof_backend, proof_source=proof_source, profile="array")


def _authenticated_compilation(selected, certificate, *, expected_selection_sha256, original, trust, now, max_age,
                               signing_body, code, extra_originals=()):
    candidate = {"checker_build": build_identity(), "registry_digest": registry_identity()}
    require(selected["candidate"] == candidate, code + "_CANDIDATE")
    require(isinstance(trust, TrustSnapshot) and trust.fresh(now, max_age), code + "_TRUST")
    blocked = trust.withdrawn | trust.advisories
    source_pin, reference_pin, envelope = (selected[key] for key in (
        "source_sha256", "reference_sha256", "attestation_sha256",
    ))
    certificate_pin = raw_digest(certificate) if type(certificate) is bytes else None
    pins = (expected_selection_sha256, source_pin, reference_pin, envelope, certificate_pin, *extra_originals)
    require(all(map(_digest, pins)) and len(set(pins)) == len(pins), code + "_ALIASES")
    environment = (selected["proof_environment_sha256"], selected["compiler_sha256"])
    require(all(map(_digest, environment)), code + "_ENVIRONMENT")
    context = {trust.identity(), *candidate.values(), *environment}
    require(context.isdisjoint(pins) and blocked.isdisjoint(context | set(pins)), code + "_RESTRICTED")
    issuers = trust.issuers
    reviewer, producer = selected["reviewer"], selected["producer"]
    require(all(type(name) is str and name in issuers for name in (reviewer, producer)), code + "_ISSUERS")
    require_independent_reviewer(issuers, reviewer, producer)
    for name in (reviewer, producer):
        key = issuers[name]["public_key"]
        require(blocked.isdisjoint({name, "issuer:" + name, key, "issuer-key:" + key,
                                    raw_digest(bytes.fromhex(key))}), code + "_RESTRICTED")
    read = original_reader(original, blocked, prefix=code)
    approval_time, approval = authenticate(
        envelope, signing_body(selected), signer=reviewer, purpose="review", subject=reference_pin,
        trust=trust, now=now, max_age=max_age, read=read, occupied=context | set(pins), prefix=code,
    )
    return read, blocked, {"certificate_sha256": certificate_pin, "approval_time": approval_time, **approval}


def _check_installation(proof_backend, selected, code):
    require(type(proof_backend) is LeanInstallation
            and getattr(proof_backend.proof_environment, "identity", None) == selected["proof_environment_sha256"]
            and proof_backend.compiler_digest == selected["compiler_sha256"], code + "_ENVIRONMENT")


def _check_compilation_proof(proof, selected, *, method_names, input_names, axioms, blocked, code):
    candidate = selected["candidate"]
    require(proof["accepted"] is proof["kernel_checked"] is proof["per_input_kernel_proof"] is True
            and proof["input_command"]["returncode"] == 0
            and proof["input_command"]["compiler_sha256"] == selected["compiler_sha256"]
            and proof["proof_environment"]["manifest_sha256"] == selected["proof_environment_sha256"]
            and proof["checker_build"] == candidate["checker_build"] and proof["registry"] == candidate["registry_digest"]
            and set(proof["method_audits"]) == set(method_names) and set(proof["input_audits"]) == set(input_names),
            code + "_PROOF")
    require(all(audit["printed"] is True and audit["passed"] is True and set(audit["axioms"]) <= set(axioms)
                for group in (proof["method_audits"], proof["input_audits"]) for audit in group.values()), code + "_AXIOMS")
    require(blocked.isdisjoint({proof["proof_source_sha256"], proof["proof_object_sha256"],
                                *proof["method_sources"].values(), *proof["helper_sources"].values()}), code + "_RESTRICTED")


def _prepare_selected_compilation(selection, certificate, *, expected_selection_sha256, original, trust, now, max_age):
    from ..language.v1.compiler import MAX_WIRE_BYTES, decode_json, decode_value

    code = _SELECTED_COMPILATION_CODE
    selected = fields(_selected(selection, expected_selection_sha256, code + "_SELECTION"),
                      ("format", *_COMPILATION_CONTEXT, "originals", "limits", "attestation_sha256"), code + "_SELECTION")
    require(selected["format"] == SELECTED_COMPILATION and type(selected["profile"]) is str
            and selected["profile"], code + "_SELECTION")
    supplied = fields(selected["originals"], ("dependencies", "module_lock", "inputs", "input_request"), code + "_ORIGINALS")
    dependencies = supplied["dependencies"]
    require(type(dependencies) is list and len(dependencies) < MAX_MODULES
            and bool(dependencies) == (supplied["module_lock"] is not None), code + "_ORIGINALS")
    extra_pins = (*dependencies, *(supplied[role] for role in ("module_lock", "inputs", "input_request")
                                   if supplied[role] is not None))
    read, blocked, approval = _authenticated_compilation(
        selected, certificate, expected_selection_sha256=expected_selection_sha256, original=original, trust=trust,
        now=now, max_age=max_age, signing_body=selected_compilation_review_statement,
        code=code, extra_originals=extra_pins,
    )
    expected = fields(decode_json(read(selected["reference_sha256"], MAX_WIRE_BYTES)), (
        "format", "source_sha256", "profile", "module", "bindings", "execution", "method_audits", "input_audits",
        "approved_axioms",
    ), code + "_REFERENCE")
    require((expected["format"], expected["source_sha256"], expected["profile"])
            == (SELECTED_COMPILATION_REFERENCE, selected["source_sha256"], selected["profile"]), code + "_REFERENCE")
    for role in ("method_audits", "input_audits", "approved_axioms"):
        names = expected[role]
        require(type(names) is list and all(type(name) is str and 0 < len(name) <= 256 for name in names)
                and names == sorted(set(names)), code + "_REFERENCE", path=role)
    require(bool(expected["method_audits"]) and bool(expected["input_audits"])
            and set(expected["approved_axioms"]) <= ALLOWED, code + "_REFERENCE")

    attributes = {
        "dependencies": tuple(read(pin, MAX_SOURCE_BYTES) for pin in dependencies),
        "module_lock": None if supplied["module_lock"] is None else read(supplied["module_lock"], MAX_LOCK_BYTES),
        "input_request": None if supplied["input_request"] is None else read(supplied["input_request"], 16_384),
        "limits": selected["limits"],
    }
    if supplied["inputs"] is not None:
        inputs = decode_json(read(supplied["inputs"], 16_384))
        require(type(inputs) is dict, code + "_INPUTS")
        attributes["inputs"] = {name: decode_value(value) for name, value in inputs.items()}
    source = read(selected["source_sha256"], MAX_SOURCE_BYTES)
    artifact = decode_diagnostic_document(certificate)
    require(type(artifact) is dict and type(artifact.get("evidence")) is dict
            and artifact["evidence"].get("profile") == selected["profile"], code + "_PROFILE")
    rebuilt = compiler_native.validate_native_evidence(source, artifact, **attributes)
    compilation = rebuilt["compilation"]
    require(compilation["module"] == expected["module"] and compilation["bindings"] == expected["bindings"]
            and rebuilt["execution"] == expected["execution"], code + "_REFERENCE_DISAGREEMENT")
    return selected, expected, approval, blocked, source, attributes, artifact, rebuilt


def _selected_compilation_finding(selected, expected, approval, blocked, artifact, rebuilt, proof, *,
                                  selection_sha256, trust):
    _check_compilation_proof(
        proof, selected, method_names=expected["method_audits"], input_names=expected["input_audits"],
        axioms=expected["approved_axioms"], blocked=blocked, code=_SELECTED_COMPILATION_CODE,
    )
    return {
        "format": SELECTED_COMPILATION_RESULT, "status": "SCOPED_COMPILATION_REVIEWED",
        "selection_sha256": selection_sha256, "trust_snapshot": trust.identity(),
        **{field: selected[field] for field in (*_COMPILATION_CONTEXT, "originals", "limits")}, **approval,
        "compilation": {name: rebuilt[name] for name in (
            "typed_ir_sha256", "execution_plan_sha256", "module_lock_sha256", "compilation_identity",
        )},
        "execution": rebuilt["execution"], "proof": proof, "authority": artifact["authority"],
        "outstanding_review": list(_COMPILATION_NOT_ESTABLISHED),
    }


def review_selected_compilation(selection, certificate, *, expected_selection_sha256, original, trust, now, max_age,
                                proof_backend, proof_source):
    """Review one native compiler profile against separately approved program originals."""
    selected, expected, approval, blocked, source, attributes, artifact, rebuilt = _prepare_selected_compilation(
        selection, certificate, expected_selection_sha256=expected_selection_sha256, original=original,
        trust=trust, now=now, max_age=max_age,
    )
    _check_installation(proof_backend, selected, _SELECTED_COMPILATION_CODE)
    replay = compiler_native.replay_native(source, artifact, proof_backend=proof_backend, proof_source=proof_source,
                                          **attributes)
    return _selected_compilation_finding(
        selected, expected, approval, blocked, artifact, rebuilt, replay["verification"],
        selection_sha256=expected_selection_sha256, trust=trust,
    )


def reopen_observed_compilation(selection, certificate, observation, *, expected_selection_sha256,
                                original, trust, now, max_age):
    """Reconstruct a compiler observation already authenticated by its independent reviewer."""
    from ..core.lean_audit import audit

    selected, expected, approval, blocked, source, attributes, artifact, rebuilt = _prepare_selected_compilation(
        selection, certificate, expected_selection_sha256=expected_selection_sha256, original=original,
        trust=trust, now=now, max_age=max_age,
    )
    record = decode_diagnostic_document(observation)
    code = _SELECTED_COMPILATION_CODE + "_OBSERVATION"
    require(type(record) is dict and type(record.get("proof")) is dict, code)
    proof = record["proof"]
    require(record == _selected_compilation_finding(
        selected, expected, approval, blocked, artifact, rebuilt, proof,
        selection_sha256=expected_selection_sha256, trust=trust,
    ), code)
    methods = proof["method_compilations"]
    require(type(methods) is list and all(type(row) is dict and type(row.get("diagnostics")) is str for row in methods)
            and type(proof["input_diagnostics"]) is str, code)
    require(proof["method_audits"] == audit("\n".join(row["diagnostics"] for row in methods), expected["method_audits"])
            and proof["input_audits"] == audit(proof["input_diagnostics"], expected["input_audits"]), code)
    generated = compiler_native.render_native_proof(
        rebuilt, original_source=source, original_inputs=attributes.get("inputs"),
        original_input_request=attributes["input_request"], original_dependencies=attributes["dependencies"],
        original_module_lock=attributes["module_lock"],
    ).encode("utf-8")
    read = original_reader(original, blocked, prefix=code)
    require(read(proof["proof_source_sha256"]) == generated, code)
    read(proof["proof_object_sha256"])
    return record


def _review_compilation(selection, certificate, *, expected_selection_sha256, original, trust, now, max_age,
                        proof_backend, proof_source, profile):
    from ..language.v1 import compiler_arrays, compiler_calls, compiler_pipeline

    if profile == "array":
        code = "W54_LANGUAGE_ARRAY_REVIEW"
        compiler = compiler_arrays
        selection_format, reference_format = ARRAY_REVIEW_SELECTION, ARRAY_REVIEW_REFERENCE
        result_format, status = ARRAY_REVIEW_RESULT, "SCOPED_CLOSED_ARRAY_REVIEWED"
        signing_body = closed_array_review_statement
        pass_audits = {
            "original_module": ("source_bytes",),
            "typed_array_lowering": ("typed_translation",),
            "execution_preservation": ("source_replay", "ir_replay", "meaning_preservation"),
            "serialized_result": ("serialized_values", "conclusion"),
        }
    elif profile == "pipeline":
        code = "W54_LANGUAGE_PIPELINE_REVIEW"
        compiler = compiler_pipeline
        selection_format, reference_format = PIPELINE_REVIEW_SELECTION, PIPELINE_REVIEW_REFERENCE
        result_format, status = PIPELINE_REVIEW_RESULT, "SCOPED_AFFINE_PIPELINE_REVIEWED"
        signing_body = affine_pipeline_review_statement
        lowering_name, lowering_audit = "pipeline_lowering", "pipeline_translation"
    else:
        code = "W54_LANGUAGE_AFFINE_REVIEW"
        compiler = compiler_calls
        selection_format, reference_format = AFFINE_REVIEW_SELECTION, AFFINE_REVIEW_REFERENCE
        result_format, status = AFFINE_REVIEW_RESULT, "SCOPED_AFFINE_CALL_REVIEWED"
        signing_body = affine_call_review_statement
        lowering_name, lowering_audit = "call_lowering", "call_translation"
    if profile != "array":
        pass_audits = {
            "original_module": ("original_files", "adopted_imports", "adopted_exports"),
            "function_elaboration": ("function_translation",),
            lowering_name: (lowering_audit,),
            "execution_preservation": ("source_replay", "ir_replay", "meaning_preservation", "conclusion"),
        }
    selected = fields(_selected(selection, expected_selection_sha256, code + "_SELECTION"),
                      ("format", *_COMPILATION_CONTEXT, "attestation_sha256"), code + "_SELECTION")
    require(selected["format"] == selection_format and selected["profile"] == compiler.PROFILE, code + "_CANDIDATE")
    read, blocked, approval = _authenticated_compilation(
        selected, certificate, expected_selection_sha256=expected_selection_sha256, original=original, trust=trust,
        now=now, max_age=max_age, signing_body=signing_body, code=code,
    )
    _check_installation(proof_backend, selected, code)
    source_pin, reference_pin = selected["source_sha256"], selected["reference_sha256"]
    expected = fields(decode(read(reference_pin, _SELECTION_LIMITS.bytes), _SELECTION_LIMITS), (
        "format", "source_sha256", "module", "bindings", "passes", "approved_axioms", "execution",
    ), code + "_REFERENCE")
    passes = {name: [compiler_native.INPUT_NAMESPACE + "." + audit for audit in audits]
              for name, audits in pass_audits.items()}
    axioms = expected["approved_axioms"]
    require(expected["format"] == reference_format and expected["source_sha256"] == source_pin
            and expected["passes"] == passes and type(axioms) is list
            and all(type(name) is str and name in ALLOWED for name in axioms)
            and sorted(set(axioms)) == axioms, code + "_REFERENCE")
    source = read(source_pin, MAX_SOURCE_BYTES)
    artifact = decode_diagnostic_document(certificate)
    require(type(artifact) is dict and type(artifact.get("evidence")) is dict
            and artifact["evidence"].get("profile") == compiler.PROFILE, code + "_PROFILE")
    rebuilt = compiler_native.validate_native_evidence(source, artifact)
    compiled = rebuilt["compilation"]
    require(not compiled.get("foreign_bindings") and not compiled["inputs"]
            and len(compiled["lock"]["modules"]) == 1 and not compiled["lock"]["modules"][0]["imports"],
            code + "_PROFILE")
    if profile == "array":
        plan = compiled["execution_plan"]
        require(plan["backend"] == "host-reference-interpreter/1"
                and plan["semantics"] == "checked-linked-source-ast/1"
                and plan["native_execution_established"] is False, code + "_BACKEND")
        _, method_names = compiler_arrays.requirements()
        profile_audits = {"array_method_audits": compiler_arrays.LAWS, "execution_backend": plan["backend"]}
    else:
        require(compiler_calls.uses_affine(rebuilt), code + "_PROFILE")
        _, method_names = compiler.proof_requirements(rebuilt)
        profile_audits = {"affine_method_audits": compiler_native.AFFINE_AUDITS}
    require(compiled["module"] == expected["module"] and compiled["bindings"] == expected["bindings"]
            and rebuilt["execution"] == expected["execution"], code + "_REFERENCE_DISAGREEMENT")
    replay = compiler_native.replay_native(source, artifact, proof_backend=proof_backend, proof_source=proof_source)
    proof = replay["verification"]
    _check_compilation_proof(proof, selected, method_names=method_names, input_names=compiler.INPUTS,
                             axioms=axioms, blocked=blocked, code=code)
    return {
        "format": result_format, "status": status, "candidate": selected["candidate"],
        "profile": selected["profile"], "selection_sha256": expected_selection_sha256, "source_sha256": source_pin,
        "reference_sha256": reference_pin, "trust_snapshot": trust.identity(),
        "reviewer": selected["reviewer"], "producer": selected["producer"], **approval,
        "passes": passes, **profile_audits,
        "compilation": {name: rebuilt[name] for name in ("typed_ir_sha256", "execution_plan_sha256",
                                                         "module_lock_sha256", "compilation_identity")},
        "execution": replay["evidence"]["execution"], "proof": proof, "authority": replay["authority"],
        "outstanding_review": list(_COMPILATION_NOT_ESTABLISHED),
    }
