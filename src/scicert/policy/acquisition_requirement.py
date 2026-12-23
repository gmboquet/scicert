"""Registered intended-use gate for a source-bound held-out acquisition discrepancy.

The host chooses a content-addressed requirement ID through its policy inventory.
An adopter and a different reviewer sign the criterion using SciCert attestations.
Each decision reopens the selected source and every required acquisition original.
"""
from collections.abc import Mapping
import re

from scicert.core.codec import canonical, decode, digest, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.types import unit_type
from scicert.evidence.attestations import attachment_bytes, verify_attestation
from scicert.language.v1 import scientific
from scicert.language.v1.ast import LanguageError
from scicert.numerics.rational import rational

from .gates import gate, threshold_interval
from .trust_snapshot import TrustSnapshot

METHOD = "source-acquisition-heldout-excess/v1"
FORMAT = "scicert-acquisition-use-criterion/1"
METRIC = "held-out-interval-excess-error/v1"
REVIEW_MEDIA = "application/vnd.scicert.acquisition-review"
_AUTHORITY = {"physical_qualification_established": False, "training_admission_authorized": False,
              "checkpoint_promotion_authorized": False, "prospective_holdout_custody_established": False,
              "publisher_authenticated": False, "mathematical_truth_asserted": False,
              "signer_organizational_independence_established": False}
_ROLES = {"adopter": ("protocol-commitment", "ADOPT_SCOPED_CRITERION"), "reviewer": ("review", "ACCEPT_SCOPED_CRITERION")}


def _fields(document, keys):
    require(type(document) is dict and set(document) == set(keys), "ACQUISITION_CRITERION_FIELDS")


def _hash(value):
    require(type(value) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", value), "ACQUISITION_CRITERION_DIGEST")
    return value


def requirement_id(criterion: bytes) -> str:
    """Value to register in the existing policy's requirement inventory and validation gate."""
    require(type(criterion) is bytes, "ACQUISITION_CRITERION_ORIGINAL")
    return "acquisition:" + raw_digest(criterion)[7:]


def approval_statement(criterion: bytes, role: str):
    require(role in _ROLES, "ACQUISITION_CRITERION_ROLE")
    return {"format": "scicert-acquisition-use-approval/1", "method": METHOD, "requirement": requirement_id(criterion),
            "criterion": raw_digest(criterion), "role": role, "action": _ROLES[role][1]}


def _criterion(raw):
    document = decode(raw)
    _fields(document, ("format", "subject", "target", "adopter", "reviewer", "valid_from", "valid_until"))
    require(document["format"] == FORMAT, "ACQUISITION_CRITERION_FORMAT")
    subject, target = document["subject"], document["target"]
    _fields(subject, ("source", "dependencies", "binding", "dataset", "request", "originals", "checker_build"))
    _fields(target, ("claim", "scope", "intended_use", "study", "regime", "frame", "unit", "reference_unit",
                     "metric", "maximum_excess", "minimum_evaluable"))
    for value in (subject["source"], subject["dataset"], subject["request"], subject["checker_build"], target["claim"], target["scope"]):
        _hash(value)
    for key in ("dependencies", "originals"):
        values = subject[key]
        require(type(values) is list and len(values) <= scientific.MAX_ATTACHMENTS and
                all(_hash(x) for x in values) and values == sorted(set(values)), "ACQUISITION_CRITERION_ROSTER")
    require(subject["dataset"] in subject["originals"], "ACQUISITION_CRITERION_ROSTER")
    for text in (subject["binding"], document["adopter"], document["reviewer"], target["intended_use"],
                 target["study"], target["regime"], target["frame"], target["reference_unit"]):
        require(type(text) is str and text and text.strip() == text, "ACQUISITION_CRITERION_LABEL")
    require(target["metric"] == METRIC and rational(target["maximum_excess"]) >= 0 and
            type(target["minimum_evaluable"]) is int and target["minimum_evaluable"] > 0, "ACQUISITION_CRITERION_METRIC")
    unit_type(target["unit"])
    require(type(document["valid_from"]) is int and type(document["valid_until"]) is int and
            0 <= document["valid_from"] <= document["valid_until"], "ACQUISITION_CRITERION_TIME")
    return document


def _file(store, identity):
    raw = store.get(identity)
    require(type(raw) is bytes, "ACQUISITION_REQUIREMENT_ORIGINAL_MISSING")
    require(raw_digest(raw) == identity, "ACQUISITION_REQUIREMENT_ORIGINAL_CHANGED")
    return raw


def _signatures(raw, doc, roles, attachments, trust, now, max_age):
    issuers = trust.issuers
    require(all(doc[r] in issuers for r in _ROLES) and len({issuers[doc[r]]["public_key"] for r in _ROLES}) == 2,
            "ACQUISITION_CRITERION_ROLE_SEPARATION")
    roots = set()
    for role, envelope in roles.items():
        signer, purpose = doc[role], _ROLES[role][0]
        require(type(envelope) is dict and envelope.get("signer_id") == signer and
                all(type(envelope.get(k)) is dict and type(envelope[k].get("sha256")) is str for k in ("payload", "signature")),
                "ACQUISITION_CRITERION_SIGNER")
        require(issuers[signer]["valid_from"] <= now <= issuers[signer]["valid_until"], "ACQUISITION_SIGNER_EXPIRED")
        statement = verify_attestation(envelope, attachments, issuers, subject=raw_digest(raw), purpose=purpose,
                                       evaluation_time=now, max_age=max_age, withdrawn=trust.withdrawn | trust.advisories)
        require(statement == approval_statement(raw, role), "ACQUISITION_CRITERION_APPROVAL")
        roots.update((signer, raw_digest(bytes.fromhex(issuers[signer]["public_key"])),
                      envelope["payload"]["sha256"], envelope["signature"]["sha256"], raw_digest(canonical(envelope)),
                      digest({"kind": "attestation", "schema_version": "0.2", "payload": envelope})))
    require(roles["adopter"]["issued_at"] <= roles["reviewer"]["issued_at"], "ACQUISITION_CRITERION_REVIEW_ORDER")
    return roots


def _assess(raw, registered_id, claim, scope, roles, store, trust, now, max_age):
    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), "ACQUISITION_TRUST_STALE")
    require(isinstance(store, Mapping), "ACQUISITION_REQUIREMENT_ORIGINAL_MISSING")
    require(registered_id == requirement_id(raw), "ACQUISITION_CRITERION_UNREGISTERED")
    doc = _criterion(raw)
    require(doc["valid_from"] <= now <= doc["valid_until"], "ACQUISITION_CRITERION_EXPIRED")
    subject, target = doc["subject"], doc["target"]
    require((target["claim"], target["scope"]) == (claim, scope), "ACQUISITION_CRITERION_SCOPE")
    roots = _signatures(raw, doc, roles, store, trust, now, max_age)
    roots.update((registered_id, raw_digest(raw), claim, scope, subject["source"], subject["request"], subject["checker_build"],
                  *subject["dependencies"], *subject["originals"]))
    require(not roots.intersection(trust.withdrawn | trust.advisories), "ACQUISITION_DEPENDENCY_WITHDRAWN_OR_ADVISED")
    request = _file(store, subject["request"])
    named = scientific.bind_source(_file(store, subject["source"]), dependencies=tuple(_file(store, i) for i in subject["dependencies"])).binding(subject["binding"])
    require(named.category == "validation" and named.profile == "acquisition_validation", "ACQUISITION_CRITERION_BINDING")
    acquisition = named.value
    require(acquisition["dataset_digest"] == subject["dataset"] and all(acquisition[k] == target[k] for k in ("study", "regime", "frame", "unit")),
            "ACQUISITION_CRITERION_TARGET")
    result = named.verify(attachments={i: _file(store, i) for i in subject["originals"]}, request=request)
    require(result["checker_build"] == subject["checker_build"], "ACQUISITION_CRITERION_CHECKER")
    report, protocol = result["acquisition_validation"], decode(request)["protocol"]
    require(report["originals"] == subject["originals"] and report["observation_output_unit"] == target["reference_unit"] and
            protocol["intended_use"] == target["intended_use"] and protocol["regimes"] == [target["regime"]] and
            protocol["discrepancy_threshold"] == target["maximum_excess"], "ACQUISITION_CRITERION_TARGET")
    interval = report["held_out_excess_interval"]
    if report["status"] == "REJECTED":
        verdict = gate("candidate", "VIOLATED", "The held-out validation rejected the adopted requirement")
    elif (report["status"] == "OPEN" or report["missing_held_out_count"] or interval is None
          or report["evaluable_held_out_count"] < target["minimum_evaluable"]):
        verdict = gate("candidate", "UNRESOLVED", "Held-out observations or validation assumptions leave the requirement unresolved")
    else:
        require(report["status"] == "LOCAL_DECISION_VERIFIED", "ACQUISITION_CRITERION_RESULT")
        verdict = threshold_interval(rational(interval[0]), rational(interval[1]), rational(target["maximum_excess"]))
    witness = raw_digest(canonical(result))
    roots.add(witness)
    require(witness not in trust.withdrawn | trust.advisories, "ACQUISITION_DEPENDENCY_WITHDRAWN_OR_ADVISED")
    return {**verdict, "id": "candidate", "method": METHOD, "requirement": registered_id, "criterion": raw_digest(raw),
            "target": target, "subject": subject, "evaluated_at": now, "trust_snapshot": trust.identity(),
            "authority_dependencies": sorted(roots), "recomputed_witness": witness,
            "frame_definition": report["acquisition_support"]["frame_definition"],
            "validation_status": report["status"], "held_out_excess_interval": interval,
            "evaluable_count": report["evaluable_held_out_count"], "missing_count": report["missing_held_out_count"],
            "selected_requirement_satisfied": verdict["state"] == "SATISFIED", **_AUTHORITY}


def _failure(error):
    if error.code in {"ACQUISITION_TRUST_STALE", "ACQUISITION_CRITERION_EXPIRED", "ACQUISITION_SIGNER_EXPIRED", "STALE_ATTESTATION"}:
        state = "STALE"
    elif error.code in {"ACQUISITION_REQUIREMENT_ORIGINAL_MISSING", "ATTACHMENT_MISSING"}:
        state = "MISSING"
    else:
        state = "INADMISSIBLE"
    return {**gate("candidate", state, error.code), "method": METHOD, "selected_requirement_satisfied": False, **_AUTHORITY}


def evaluate_acquisition_gate(criterion, *, registered_id, claim, scope, adoption, review, attachments, trust, now, max_age):
    """Evaluate one host-registered gate using the originals addressed by the signed criterion."""
    try:
        return _assess(criterion, registered_id, claim, scope, {"adopter": adoption, "reviewer": review},
                       attachments, trust, now, max_age)
    except (VerificationError, LanguageError) as error:
        return _failure(error)


def assess_evidence(verifier, specification, reference, policy, attachments, trust, now):
    """Adapt a core validation evidence object to the registered qualification gate."""
    try:
        evidence = verifier.payload(reference)
        expected = specification["requirement_ids"]
        require(len(expected) == 1 and type(expected[0]) is str and re.fullmatch(r"acquisition:[0-9a-f]{64}", expected[0]),
                "ACQUISITION_CRITERION_UNREGISTERED")
        require(evidence["evidence_type"] == "validation" and evidence["observations"] == []
                and evidence["claim"] == specification["required_statement"] and evidence["scope"] == policy["intended_use"]
                and evidence["protocol"]["kind"] == "attestation", "ACQUISITION_CRITERION_SCOPE")
        refs = evidence["artifacts"]
        review_refs = [r for r in refs if r["media_type"] == REVIEW_MEDIA]
        require(len(review_refs) == 1, "ACQUISITION_CRITERION_REVIEW")
        files = {r["sha256"]: attachment_bytes(r, attachments) for r in refs}
        require(len(files) == len(refs), "ACQUISITION_CRITERION_DUPLICATE_ARTIFACT")
        criterion = _file(files, "sha256:" + expected[0].split(":", 1)[1])
        review = decode(files[review_refs[0]["sha256"]])
        adoption = verifier.payload(evidence["protocol"])
        for field in ("payload", "signature"):
            ref = adoption[field]
            files[ref["sha256"]] = attachment_bytes(ref, attachments)
        attachment_bytes(evidence["limitations"], attachments)
        dependencies = set(verifier.graph.order(reference)) | set(files) | {evidence["limitations"]["sha256"]}
        require(not dependencies.intersection(trust.withdrawn | trust.advisories), "ACQUISITION_DEPENDENCY_WITHDRAWN_OR_ADVISED")
        result = evaluate_acquisition_gate(criterion, registered_id=expected[0], claim=evidence["claim"]["digest"],
                                           scope=evidence["scope"]["digest"], adoption=adoption, review=review,
                                           attachments=files, trust=trust, now=now, max_age=specification["max_age_seconds"])
        if "authority_dependencies" in result:
            result["authority_dependencies"] = sorted(dependencies.union(result["authority_dependencies"]))
        return result
    except (VerificationError, LanguageError) as error:
        return _failure(error)
