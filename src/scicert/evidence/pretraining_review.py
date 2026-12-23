"""Reproduce the scoped evaluator boundary before a trainer update is required."""

from io import BytesIO
from pathlib import Path
from tempfile import TemporaryDirectory

from ..campaign.lineage import TrainingLineage
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.identity import build_identity, registry_identity
from ..policy import evaluator_review
from ..policy.installed_training import REPORT as INSTALLED_AUDIT
from ..policy.training_admission import AdmissionCustody
from ..policy.trust_snapshot import read_trust_snapshot
from .attestations import require_independent_reviewer, verify_attestation
from .geolean_handoff_common import fields
from .host_originals import HostOriginals
from .rsi_acceptance_host import APPROVAL_LIMITS, _envelopes, _evaluator_registry, _records, _stage_trust


SELECTION = "scicert-pretraining-review-selection/1"
REPORT = "scicert-pretraining-review/1"
ADOPTION = "scicert-pretraining-operator-adoption/1"
_CODE = "PRETRAINING_REVIEW"
_REQUIRED = {
    "format", "candidate", "trust_snapshot", "max_trust_age", "lineage", "record", "admission",
    "protocol", "covariance_source", "admission_issuer_ids", "review_issuer_ids", "producers", "installed_audit",
}
_OPTIONAL = {"evaluator_registry", "reviews", "scientific_adoption"}


def adoption_statement(material, protocol_sha256, candidate, operator_sha256):
    """Bind a domain decision to the implemented operator and original thresholds."""
    contract = decode(material.contract)
    request = decode(material.request)
    return {
        "format": ADOPTION, "candidate": candidate, "generation": contract["generation_id"],
        "request_sha256": raw_digest(material.request), "reward_contract_sha256": raw_digest(material.contract),
        "review_protocol_sha256": protocol_sha256, "operator_sha256": operator_sha256,
        "profile": contract["required_profile"], "credit_scope": contract["credit_scope"],
        "ceilings": contract["ceilings"], "target_id": request.get("target_id"), "target": request.get("target"),
    }


def _read_installed_audit(originals, ref, *, candidate, record, material, blocked):
    audit = decode(originals.read(ref), APPROVAL_LIMITS)
    code = _CODE + "_INSTALLED_AUDIT"
    require(type(audit) is dict and audit.get("format") == INSTALLED_AUDIT and audit.get("candidate") == candidate
            and type(audit.get("originals")) is dict and type(audit.get("result")) is dict, code)
    wheel = audit["originals"].get("wheel")
    result = audit["result"]
    authority = decode(material.authority)
    require(type(wheel) is str and len(wheel) == 71 and wheel.startswith("sha256:")
            and all(ch in "0123456789abcdef" for ch in wheel[7:]) and wheel not in blocked
            and type(authority) is dict and type(authority.get("generation_id")) is str
            and result.get("generation") == authority["generation_id"], code)
    rows = result.get("admitted_rows")
    selected = decode(record)
    contract = decode(material.contract)
    record_pin = raw_digest(record)
    request_pin, contract_pin = raw_digest(material.request), raw_digest(material.contract)
    require(type(rows) is list and any(
        type(row) is dict and row.get("record_bytes") == record_pin
        and row.get("record") == selected["record_digest"]
        and row.get("scope") == contract["credit_scope"] and row.get("task") == contract["task_id"]
        and type(row.get("request")) is list and request_pin in row["request"]
        and type(row.get("contract")) is list and contract_pin in row["contract"]
        for row in rows
    ), code)
    return {"report_sha256": ref["sha256"], "wheel_sha256": wheel}


def _read_adoption(originals, selected, *, material, protocol_pin, candidate, trust, now, age, producers):
    code = _CODE + "_SCIENTIFIC_ADOPTION"
    fields(selected, ("owner", "operator", "attestation", "attachments"), code)
    owner = selected["owner"]
    issuers = trust.issuers
    unavailable = trust.withdrawn | trust.advisories
    require(type(owner) is str and owner in issuers and issuers[owner]["valid_from"] <= now <= issuers[owner]["valid_until"], code)
    require_independent_reviewer(issuers, owner, *producers)
    key = issuers[owner]["public_key"]
    require(unavailable.isdisjoint({raw_digest(bytes.fromhex(key)), protocol_pin, *candidate.values()}), code)
    operator = originals.read(selected["operator"])
    require(bool(operator), code)
    statement = adoption_statement(material, protocol_pin, candidate, raw_digest(operator))
    envelope = decode(originals.read(selected["attestation"]))
    require(type(envelope) is dict and envelope.get("signer_id") == owner, code)
    body = verify_attestation(
        envelope, originals.material(selected["attachments"]), issuers, subject=raw_digest(canonical(statement)),
        purpose="review", evaluation_time=now, max_age=age, withdrawn=unavailable,
    )
    require(body == statement, code)
    return {"owner": owner, "attestation_sha256": selected["attestation"]["sha256"], "statement": statement}


def review_selected(selection_path: Path, expected_sha256: str, *, now: int, expected_trust=None, max_age=None):
    """Read the exact fit-only custody, then reproduce controls and selected reviews."""
    with selection_path.open("rb") as stream:
        raw = stream.read(APPROVAL_LIMITS.bytes + 1)
    require(0 < len(raw) <= APPROVAL_LIMITS.bytes and raw_digest(raw) == expected_sha256, _CODE + "_SELECTION")
    doc = decode(raw, APPROVAL_LIMITS)
    require(type(doc) is dict and _REQUIRED <= doc.keys() <= _REQUIRED | _OPTIONAL
            and doc["format"] == SELECTION, _CODE + "_SELECTION")
    checker = build_identity()
    candidate = {"source_digest": checker, "build_digest": checker, "registry_digest": registry_identity()}
    require(doc["candidate"] == candidate, _CODE + "_CANDIDATE")

    folder = selection_path.resolve(strict=True).parent
    trust_originals = HostOriginals(folder, diagnostic_prefix=_CODE)
    trust = read_trust_snapshot(BytesIO(trust_originals.read(doc["trust_snapshot"])))
    age = doc["max_trust_age"]
    require(trust.fresh(now, age), _CODE + "_CURRENT_TRUST")
    require(expected_trust is None or trust.identity() == expected_trust.identity(), _CODE + "_CURRENT_TRUST")
    if max_age is not None:
        age = min(age, max_age)
    blocked = trust.withdrawn | trust.advisories
    require(blocked.isdisjoint({expected_sha256, doc["trust_snapshot"]["sha256"], *candidate.values()}), _CODE + "_WITHDRAWN")
    originals = HostOriginals(folder, diagnostic_prefix=_CODE, unavailable=blocked)
    record = originals.read(doc["record"])
    row = decode(record)
    require(type(row) is dict and all(type(row.get(key)) is str for key in ("record_id", "record_digest")), _CODE + "_RECORD")
    protocol = originals.read(doc["protocol"])
    covariance = originals.read(doc["covariance_source"])
    issuers = trust.issuers
    producers = doc["producers"]
    require(type(producers) is list and producers and all(type(name) is str and name in issuers for name in producers)
            and len(producers) == len(set(producers)), _CODE + "_PRODUCER_IDENTITIES")
    admission_trust = _stage_trust(trust, doc["admission_issuer_ids"])
    review_trust = _stage_trust(trust, doc["review_issuer_ids"])
    options = {"protocol": protocol, "adopted_digest": doc["protocol"]["sha256"], "covariance_source": covariance,
               "review_trust": review_trust, "now": now, "max_age": age}
    with TemporaryDirectory(prefix="scicert-pretraining-review-") as directory:
        work = Path(directory)
        lineage = originals.database(doc["lineage"], work / "lineage.sqlite")
        registry = _evaluator_registry(originals, work / "evaluator.sqlite", doc.get("evaluator_registry"),
                                       trust=admission_trust, now=now, max_age=age)
        custody = AdmissionCustody(TrainingLineage(lineage, evaluator_registry=registry), admission_trust, now, age)
        material = _records(originals, {row["record_id"]: doc["admission"]}, custody, candidate, None)[row["record_id"]]
        installed = _read_installed_audit(originals, doc["installed_audit"], candidate=candidate,
                                          record=record, material=material, blocked=blocked)
        generation = decode(material.generation_manifest)
        request = decode(material.request)
        require(type(generation) is dict and type(request) is dict, _CODE + "_ORIGINAL_POLICY")
        producers = set(producers) | {value for value in (generation.get("evaluator_id"), request.get("publisher"))
                                     if type(value) is str and value in issuers}
        signed_review = None
        if "reviews" in doc:
            selected = fields(doc["reviews"], ("signatures", "attachments"), _CODE + "_REVIEW")
            signatures = _envelopes(originals, selected["signatures"])
            signed_review = evaluator_review.verify_evaluator_review(
                record, material, signatures=signatures, attachments=originals.material(selected["attachments"]), **options,
            )
            controls = signed_review["controls"]
        else:
            controls = evaluator_review.reproduce_boundary_controls(record, material, **options)
        for name in decode(protocol)["reviewers"].values():
            require_independent_reviewer(issuers, name, *producers)
        adoption = (_read_adoption(originals, doc["scientific_adoption"], material=material,
                                   protocol_pin=options["adopted_digest"], candidate=candidate, trust=trust,
                                   now=now, age=age, producers=producers)
                    if "scientific_adoption" in doc else None)

    accepted_scope = signed_review is not None and signed_review["both_reviewers_accept_scoped_boundary"] and adoption is not None
    return {"format": REPORT, "status": "REVIEWED_SCOPED" if accepted_scope else "OPEN", "candidate": candidate,
            "selection_sha256": expected_sha256, "installed_audit": installed, "trust_snapshot": trust.identity(),
            "evaluated_at": now, "controls": controls, "decisions": signed_review["decisions"] if signed_review else {},
            "scientific_adoption": adoption, "empirical_qualification_established": False,
            "training_release_authorized": False}
