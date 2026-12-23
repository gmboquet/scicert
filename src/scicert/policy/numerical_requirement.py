"""Use-scoped assessment of registered numerical targets.

The registered criterion identifies the source, original material, checker,
two authorities and exact intended-use statement. The endpoint and its bounds
come exclusively from a fresh public source workflow, including its replay.
"""
from collections.abc import Mapping
import re

from scicert.core.budget import Limits
from scicert.core.codec import canonical, decode, digest, raw_digest
from scicert.core.errors import RESOURCE_CODES, VerificationError, require
from scicert.core.types import unit_type
from scicert.evidence.attestations import attachment_bytes, verify_attestation
from scicert.language.v1 import modules, scientific
from scicert.language.v1.api import run_workflow
from scicert.language.v1.ast import LanguageError
from scicert.numerics import routed_inventory
from scicert.numerics.rational import format_q, rational
from .gates import gate
from . import calibration_family_requirement as family, dissipative_mean_requirement as mean, reduction_requirement as reduction
from .trust_snapshot import TrustSnapshot

METHOD = "source-routed-inventory-endpoint/v1"
FORMAT = "scicert-numerical-use-criterion/1"
_FORMATS = {METHOD: FORMAT, reduction.METHOD: reduction.FORMAT,
            reduction.NATIVE_METHOD: reduction.NATIVE_FORMAT, **mean.FORMATS, family.METHOD: family.FORMAT}
_WORKFLOW_LIMITS = RESOURCE_CODES | {"ARTIFACT_RESOURCE_LIMIT", "MODULE_RESOURCE_LIMIT", "SCIENTIFIC_ATTACHMENT_LIMIT"}
METRIC = "routed-inventory-endpoint-enclosure/v1"
REVIEW_MEDIA = "application/vnd.scicert.numerical-review"
_ROLES = {"adopter": ("protocol-commitment", "ADOPT_SCOPED_CRITERION"),
          "reviewer": ("review", "ACCEPT_SCOPED_CRITERION")}
_LIMITS = Limits()
_AUTHORITY = {"numerical_property_only": True, "native_proof_established": False, "empirical_validation_established": False,
              "physical_qualification_established": False, "training_admission_authorized": False,
              "checkpoint_promotion_authorized": False, "mathematical_truth_asserted": False,
              "signer_organizational_independence_established": False}


def _fields(obj, keys):
    require(type(obj) is dict and set(obj) == set(keys), "NUMERICAL_CRITERION_FIELDS")


def _hash(value):
    require(type(value) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", value), "NUMERICAL_CRITERION_DIGEST")
    return value


def _interval(value, *, max_bits=_LIMITS.input_integer_bits):
    require(type(value) is list and len(value) == 2, "NUMERICAL_CRITERION_INTERVAL")
    lo, hi = (rational(v, max_bits) for v in value)
    require(lo <= hi, "NUMERICAL_CRITERION_INTERVAL")
    return lo, hi


def requirement_id(criterion: bytes) -> str:
    require(type(criterion) is bytes and len(criterion) <= _LIMITS.bytes, "NUMERICAL_CRITERION_ORIGINAL")
    return "numerical:" + raw_digest(criterion)[7:]


def approval_statement(criterion: bytes, role: str, *, method=METHOD):
    require(role in _ROLES, "NUMERICAL_CRITERION_ROLE")
    require(type(method) is str and method in _FORMATS, "NUMERICAL_CRITERION_METHOD")
    return {"format": "scicert-numerical-use-approval/1", "method": method, "requirement": requirement_id(criterion),
            "criterion": raw_digest(criterion), "role": role, "action": _ROLES[role][1]}


def _criterion(raw, method=METHOD):
    doc = decode(raw)
    _fields(doc, ("format", "subject", "target", "adopter", "reviewer", "valid_from", "valid_until"))
    require(type(method) is str and method in _FORMATS, "NUMERICAL_CRITERION_METHOD")
    memory = method in reduction.METHODS
    require(doc["format"] == _FORMATS[method], "NUMERICAL_CRITERION_FORMAT")
    subject, target = doc["subject"], doc["target"]
    subject_keys = {"source", "dependencies", "binding", "request", "originals", "checker_build"}
    if method == reduction.NATIVE_METHOD:
        subject_keys.add("error_certificate")
    if method in (*mean.NATIVE_METHODS, family.METHOD):
        subject_keys.add("proof_environment")
    _fields(subject, subject_keys)
    if method in (*mean.NATIVE_METHODS, family.METHOD):
        _hash(subject["proof_environment"])
    if method == reduction.NATIVE_METHOD:
        _hash(subject["error_certificate"])
    for key in ("source", "request", "checker_build"):
        _hash(subject[key])
    for key, limit in (("dependencies", modules.MAX_MODULES - 1), ("originals", scientific.MAX_ATTACHMENTS)):
        roster = subject[key]
        require(type(roster) is list and len(roster) <= limit and all(_hash(x) for x in roster)
                and roster == sorted(set(roster)), "NUMERICAL_CRITERION_ROSTER")
    labels = [doc["adopter"], doc["reviewer"], subject["binding"]]
    if method == family.METHOD:
        family.validate_target(target)
    elif method in mean.METHODS:
        mean.validate_target(target, method=method)
    else:
        _fields(target, reduction.TARGET_FIELDS if memory else
                ("claim", "intended_use", "field", "target", "unit", "window", "time_unit", "time_datum",
                 "frame", "metric", "admissible_interval", "maximum_width"))
        for key in ("claim", "intended_use", "frame", "time_datum"):
            _hash(target[key])
        labels.extend((target["quantity" if memory else "field"], target["target"]))
        unit_type(target["unit"])
        a, b = _interval(target["window"])
        require(a < b and target["time_unit"] == "s", "NUMERICAL_CRITERION_METRIC")
        if memory:
            reduction.validate_target(target)
        else:
            _interval(target["admissible_interval"])
            require(target["metric"] == METRIC and rational(target["maximum_width"]) >= 0, "NUMERICAL_CRITERION_METRIC")
    for name in labels:
        require(type(name) is str and name and name.strip() == name, "NUMERICAL_CRITERION_LABEL")
    require(type(doc["valid_from"]) is int and type(doc["valid_until"]) is int and
            0 <= doc["valid_from"] <= doc["valid_until"], "NUMERICAL_CRITERION_TIME")
    return doc


def _approved(raw, doc, roles, store, trust, now, max_age, method=METHOD):
    issuers = trust.issuers
    require(all(doc[r] in issuers for r in _ROLES) and len({issuers[doc[r]]["public_key"] for r in _ROLES}) == 2,
            "NUMERICAL_CRITERION_ROLE_SEPARATION")
    roots = set()
    for role, envelope in roles.items():
        name = doc[role]
        issuer = issuers[name]
        require(type(envelope) is dict and envelope.get("signer_id") == name
                and all(type(envelope.get(k)) is dict and type(envelope[k].get("sha256")) is str
                        for k in ("payload", "signature")), "NUMERICAL_CRITERION_SIGNER")
        require(issuer["valid_from"] <= now <= issuer["valid_until"], "NUMERICAL_CRITERION_ISSUER_EXPIRED")
        body = verify_attestation(envelope, store, issuers, subject=raw_digest(raw), purpose=_ROLES[role][0],
                                  evaluation_time=now, max_age=max_age, withdrawn=trust.withdrawn | trust.advisories)
        require(body == approval_statement(raw, role, method=method), "NUMERICAL_CRITERION_APPROVAL")
        roots.update((name, raw_digest(bytes.fromhex(issuer["public_key"])), envelope["signature"]["sha256"],
                      envelope["payload"]["sha256"], raw_digest(canonical(envelope)),
                      digest({"kind": "attestation", "schema_version": "0.2", "payload": envelope})))
    require(roles["adopter"]["issued_at"] <= roles["reviewer"]["issued_at"], "NUMERICAL_CRITERION_REVIEW_ORDER")
    return roots


def _file(store, pin, limit=_LIMITS.bytes):
    value = store.get(pin)
    require(type(value) is bytes, "NUMERICAL_REQUIREMENT_ORIGINAL_MISSING")
    require(len(value) <= limit, "BYTE_LIMIT")
    require(raw_digest(value) == pin, "NUMERICAL_REQUIREMENT_ORIGINAL_CHANGED")
    return value


def _check_originals(request, originals):
    """Require the complete scientific file inventory, including all forcing stages."""
    q = decode(request)
    require(type(q) is dict and q.get("format") == routed_inventory.REQUEST, "NUMERICAL_CRITERION_REQUEST")
    law_id, schedule_id = (_hash(q.get(key)) for key in ("routing_law_digest", "forcing_schedule_digest"))
    require(law_id in originals and schedule_id in originals, "NUMERICAL_CRITERION_ROSTER")
    law, schedule = decode(originals[law_id]), decode(originals[schedule_id])
    require(type(law) is dict and type(law.get("stages")) is list and all(type(s) is dict for s in law["stages"])
            and type(schedule) is dict and type(schedule.get("receiver_requests")) is list, "NUMERICAL_CRITERION_ROSTER")
    required = {law_id, schedule_id, _hash(law.get("model_digest")), _hash(law.get("data_digest")),
                _hash(schedule.get("pde_request_digest")), _hash(schedule.get("trajectory_digest"))}
    required.update(_hash(s.get("receiver_grid_digest")) for s in law["stages"])
    required.update(_hash(pin) for pin in schedule["receiver_requests"])
    require(required == originals.keys(), "NUMERICAL_CRITERION_ROSTER")


def _rerun(subject, store, method=METHOD, *, target=None, roots=None, trust=None):
    source = _file(store, subject["source"], modules.MAX_SOURCE_BYTES)
    dependencies = [_file(store, key, modules.MAX_SOURCE_BYTES) for key in subject["dependencies"]]
    require(len(source) + sum(map(len, dependencies)) <= modules.MAX_TOTAL_BYTES, "MODULE_RESOURCE_LIMIT")
    request = _file(store, subject["request"])
    originals = {}
    total = 0
    for key in subject["originals"]:
        raw = _file(store, key, scientific.MAX_ATTACHMENT_BYTES)
        total += len(raw)
        require(total <= scientific.MAX_TOTAL_ATTACHMENT_BYTES, "SCIENTIFIC_ATTACHMENT_LIMIT")
        originals[key] = raw
    profile = "routed_inventory"
    if method == family.METHOD:
        profile = family.PROFILE
        admission = family.check_originals(request, originals, target)
        if roots is not None:
            roots.update(admission.identities)
            _current(roots, trust)
    elif method in mean.METHODS:
        profile = mean.PROFILE
        mean.check_originals(request, originals, target)
    elif method in reduction.METHODS:
        profile = reduction.PROFILE
        reduction.check_originals(request, originals)
    else:
        _check_originals(request, originals)
    binding = subject["binding"]
    workflow = run_workflow(source, dependencies=dependencies, requests={binding: request}, attachments=originals)
    layers = workflow["layers"]
    if method == family.METHOD or method in mean.METHODS:
        for layer in layers.values():
            diagnostic = layer.get("diagnostic")
            if isinstance(diagnostic, dict) and diagnostic.get("code") in _WORKFLOW_LIMITS:
                raise VerificationError(diagnostic["code"], diagnostic.get("message", ""))
    require(layers["verify"]["status"] == "VERIFICATION_COMPLETED" and layers["replay"]["status"] == "REPLAYED"
            and layers["verify"]["verdict"] != "REJECTED", "NUMERICAL_WORKFLOW_UNVERIFIED")
    # An inference-only program can omit the optional pure 'result' projection.
    # Its compiled numerical binding must still verify and replay successfully.
    execution = layers["execute"]
    compiled = workflow["evidence"]["compilation"]
    no_projection = ("result" not in compiled["execution_plan"]["entry_points"] and
                     (execution.get("diagnostic") or {}).get("code") == "UNKNOWN_NAME")
    require(execution["status"] == "SUCCESS" or no_projection, "NUMERICAL_WORKFLOW_EXECUTION")
    verification = workflow["evidence"]["verification"]
    entry = verification["results"].get(binding)
    require(type(entry) is dict and entry["language_binding"]["category"] == "inference"
            and entry["language_binding"]["profile"] == profile
            and verification["source_sha256"] == subject["source"] and entry["request_sha256"] == subject["request"],
            "NUMERICAL_CRITERION_BINDING")
    require(verification["checker_build"] == entry["checker_build"] == subject["checker_build"], "NUMERICAL_CRITERION_CHECKER")
    report = entry[profile.rsplit(".", 1)[-1]]
    if method == family.METHOD:
        family.bind_report(report, request, admission)
    return workflow, report


def _decision(report, target):
    require(report["format"] == routed_inventory.RESULT and all(canonical(report[k]) == canonical(target[k]) for k in
            ("target", "field", "unit", "window", "time_unit", "time_datum", "frame")), "NUMERICAL_CRITERION_TARGET")
    if not report["inventory_enclosure_established"]:
        require(report["status"] == "INCONCLUSIVE_UPSTREAM" and report["endpoint_interval"] is None, "NUMERICAL_CRITERION_RESULT")
        return gate("candidate", "UNRESOLVED", "A forcing stage lacks a verified continuum enclosure"), None
    require(report["status"] in ("ENCLOSURE_WITHIN_TOLERANCE", "ENCLOSURE_TOO_WIDE"), "NUMERICAL_CRITERION_RESULT")
    lo, hi = _interval(report["endpoint_interval"], max_bits=_LIMITS.arithmetic_bits)
    width = hi - lo
    low_limit, high_limit = _interval(target["admissible_interval"])
    if hi < low_limit or lo > high_limit:
        verdict = gate("candidate", "VIOLATED", "The verified endpoint lies outside the adopted interval")
    elif width > rational(target["maximum_width"]) or report["status"] == "ENCLOSURE_TOO_WIDE":
        verdict = gate("candidate", "UNRESOLVED", "The numerical enclosure falls short of the adopted precision")
    elif lo < low_limit or hi > high_limit:
        verdict = gate("candidate", "UNRESOLVED", "The enclosure crosses a boundary of the admissible interval")
    else:
        verdict = gate("candidate", "SATISFIED", "The entire endpoint enclosure meets the adopted range and precision")
    return verdict, format_q(width)


def _current(dependencies, trust):
    require(not dependencies.intersection(trust.withdrawn | trust.advisories), "NUMERICAL_DEPENDENCY_WITHDRAWN_OR_ADVISED")


def _failure(error, method=METHOD):
    state = "INADMISSIBLE"
    if error.code in {"NUMERICAL_TRUST_STALE", "NUMERICAL_CRITERION_EXPIRED", "NUMERICAL_CRITERION_ISSUER_EXPIRED", "STALE_ATTESTATION"}:
        state = "STALE"
    elif error.code in {"NUMERICAL_REQUIREMENT_ORIGINAL_MISSING", "ATTACHMENT_MISSING"}:
        state = "MISSING"
    elif (method == family.METHOD or method in mean.METHODS) and error.code in _WORKFLOW_LIMITS:
        state = "UNRESOLVED"
    return {**gate("candidate", state, error.code), "method": method, "selected_requirement_satisfied": False, **_AUTHORITY}


def evaluate_numerical_gate(criterion, *, registered_id, claim, scope, adoption, review, attachments, trust, now, max_age,
                            method=METHOD, native_backend=None):
    """Evaluate a host-selected criterion for the exact claim and intended-use statement."""
    result = _evaluate_source_gate(criterion, registered_id=registered_id, claim=claim, scope=scope, adoption=adoption,
                                   review=review, attachments=attachments, trust=trust, now=now, max_age=max_age, method=method)
    if method == reduction.NATIVE_METHOD and result["state"] == "SATISFIED":
        from .native_reduction import missing_proof
        return missing_proof(result, "A selected native certificate and constructive witness require a checked assessment case")
    if method in mean.NATIVE_METHODS:
        return _mean_proof(result, attachments, native_backend, trust)
    if method == family.METHOD:
        return _family_proof(result, attachments, native_backend, trust)
    return result


def _mean_proof(result, attachments, backend, trust):
    if result.get("criterion_status") in ("established", "witnessed-violation", "excluded"):
        from .native_dissipative_mean import bind_proof
        return bind_proof(result, result["subject"], attachments, backend, trust)
    return result


def _family_proof(result, attachments, backend, trust):
    if result.get("criterion_status") in ("established", "witnessed-violation"):
        from .native_calibration_family import bind_proof
        return bind_proof(result, result["subject"], attachments, backend, trust)
    return result


def _evaluate_source_gate(criterion, *, registered_id, claim, scope, adoption, review, attachments, trust, now, max_age, method):
    try:
        require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), "NUMERICAL_TRUST_STALE")
        require(isinstance(attachments, Mapping), "NUMERICAL_REQUIREMENT_ORIGINAL_MISSING")
        require(registered_id == requirement_id(criterion), "NUMERICAL_CRITERION_UNREGISTERED")
        doc = _criterion(criterion, method)
        require(doc["valid_from"] <= now <= doc["valid_until"], "NUMERICAL_CRITERION_EXPIRED")
        subject, target = doc["subject"], doc["target"]
        require((target["claim"], target["intended_use"]) == (claim, scope), "NUMERICAL_CRITERION_SCOPE")
        roots = _approved(criterion, doc, {"adopter": adoption, "reviewer": review}, attachments, trust, now, max_age, method)
        if method == family.METHOD:
            roots.add(target["protocol_digest"])
        else:
            roots.update((target["model_digest" if method in mean.METHODS else "frame"], target["time_datum"]))
        roots.update((raw_digest(criterion), registered_id, claim, scope,
                      subject["source"], subject["request"], subject["checker_build"], *subject["dependencies"], *subject["originals"]))
        if method == reduction.NATIVE_METHOD:
            roots.add(subject["error_certificate"])
        if method in (*mean.NATIVE_METHODS, family.METHOD):
            roots.add(subject["proof_environment"])
        _current(roots, trust)
        workflow, report = _rerun(subject, attachments, method, target=target, roots=roots, trust=trust)
        if method == family.METHOD:
            roots.update(family.dependencies(report))
        witness = raw_digest(canonical(report))
        implementation = workflow["compiler"]["implementation"]
        roots.update((witness, workflow["identity"], workflow["compiler"]["identity"],
                      raw_digest(canonical(implementation)), *implementation.values()))
        lock = workflow["compiler"]["module_lock_sha256"]
        if lock is not None:
            roots.add(lock)
        _current(roots, trust)
        if method == family.METHOD:
            verdict, detail = family.decision(report, target)
        elif method in mean.METHODS:
            verdict, detail = mean.decision(report, target)
        elif method in reduction.METHODS:
            verdict, detail = reduction.decision(report, target)
            if method == reduction.NATIVE_METHOD:
                detail["knot_count"] = len(report["knots"])
        else:
            verdict, width = _decision(report, target)
            detail = {"endpoint_interval":report["endpoint_interval"], "enclosure_width":width}
        return {**verdict, "method": method, "requirement": registered_id, "criterion": raw_digest(criterion),
                "target": target, "subject": subject, "evaluated_at": now, "trust_snapshot": trust.identity(),
                "authority_dependencies": sorted(roots), "recomputed_witness": witness, "workflow_identity": workflow["identity"],
                "numerical_status": report["status"], **detail,
                "selected_requirement_satisfied": verdict["state"] == "SATISFIED", **_AUTHORITY}
    except (VerificationError, LanguageError) as error:
        return _failure(error, method)


def assess_evidence(verifier, specification, reference, policy, attachments, trust, now, *, case=None):
    """Read existing core evidence, protocol, review and inventory attachments."""
    method = specification["method"]
    try:
        expected = specification["requirement_ids"]
        require(len(expected) == 1 and type(expected[0]) is str and re.fullmatch(r"numerical:[0-9a-f]{64}", expected[0]),
                "NUMERICAL_CRITERION_UNREGISTERED")
        ev = verifier.payload(reference)
        require(ev["evidence_type"] == "solution-verification" and ev["observations"] == []
                and ev["claim"] == specification["required_statement"] and ev["scope"] == policy["intended_use"]
                and ev["protocol"]["kind"] == "attestation", "NUMERICAL_CRITERION_SCOPE")
        refs = ev["artifacts"]
        reviews = [r for r in refs if r["media_type"] == REVIEW_MEDIA]
        require(len(reviews) == 1, "NUMERICAL_CRITERION_REVIEW")
        files = {r["sha256"]: attachment_bytes(r, attachments) for r in refs}
        require(len(files) == len(refs), "NUMERICAL_CRITERION_DUPLICATE_ARTIFACT")
        criterion = _file(files, "sha256:" + expected[0].split(":", 1)[1])
        review = decode(files[reviews[0]["sha256"]])
        adoption = verifier.payload(ev["protocol"])
        for key in ("payload", "signature"):
            ref = adoption[key]
            files[ref["sha256"]] = attachment_bytes(ref, attachments)
        attachment_bytes(ev["limitations"], attachments)
        roots = set(verifier.graph.order(reference)) | set(files) | {ev["limitations"]["sha256"]}
        _current(roots, trust)
        result = _evaluate_source_gate(criterion, registered_id=expected[0], claim=ev["claim"]["digest"],
                                       scope=ev["scope"]["digest"], adoption=adoption, review=review, attachments=files,
                                       trust=trust, now=now, max_age=specification["max_age_seconds"], method=method)
        if method == reduction.NATIVE_METHOD and result["state"] == "SATISFIED":
            from .native_reduction import require_proof
            result = require_proof(verifier, case, policy, trust, result)
        if method in mean.NATIVE_METHODS:
            backend = verifier.proof_backend if verifier.backend == "strict-lean" else None
            result = _mean_proof(result, files, backend, trust)
        if method == family.METHOD:
            backend = verifier.proof_backend if verifier.backend == "strict-lean" else None
            result = _family_proof(result, files, backend, trust)
        if "authority_dependencies" in result:
            result["authority_dependencies"] = sorted(roots.union(result["authority_dependencies"]))
        return result
    except (VerificationError, LanguageError) as error:
        return _failure(error, method)
