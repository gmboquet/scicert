"""Bind identified measurements and an intended-use review to the selected originals."""
from collections.abc import Mapping

from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..policy.trust_snapshot import TrustSnapshot
from .attestations import require_independent_reviewer
from .geolean_handoff_common import authenticate, fields, original_reader, verify_source_index
from .navier_stokes_stefan_validation import protocol_identity_digest, verify_real_verification

FORMAT = "scicert-reviewed-real-validation/1"
REQUEST_FORMAT = "scicert-reviewed-real-validation-request/1"
REVIEW_FORMAT = "scicert-reviewed-real-validation-statement/1"
PROFILE = "reviewed-real-validation/v1"
_PREFIX = "REVIEWED_REAL_VALIDATION"


def _check_review(review, authority, statement, read, budget, trust, now, max_age, occupied):
    code = _PREFIX + "_REVIEW"
    fields(review, ("decision", "attestation"), code)
    require(review["decision"] in ("accept", "reject"), code)
    require(isinstance(trust, TrustSnapshot) and trust.fresh(now, max_age), _PREFIX + "_TRUST")
    signer = authority["reviewer"]
    producers = authority["candidate_producer"], authority["measurement_custodian"]
    issuers = trust.issuers
    require(all(name in issuers for name in (signer, *producers)), _PREFIX + "_AUTHORITY")
    require_independent_reviewer(issuers, signer, *producers)
    reviewer = issuers[signer]
    require(reviewer["valid_from"] <= now <= reviewer["valid_until"], _PREFIX + "_AUTHORITY")
    pin = verify_source_index(review["attestation"], read, budget, prefix=_PREFIX)
    require(pin not in occupied, _PREFIX + "_ALIAS")
    body = {**statement, "decision": review["decision"]}
    issued_at, origins = authenticate(
        pin, body, signer=signer, purpose="review", subject=statement["request_sha256"],
        trust=trust, now=now, max_age=max_age, read=read, occupied=occupied | {pin}, prefix=_PREFIX,
    )
    return {"signer_id": signer, "issued_at": issued_at, "decision": review["decision"], **origins}


def verify_reviewed_real_validation(
    document, *, source, requested_claim, attachments, budget, trust_snapshot, now, max_age,
):
    """Replay the scoped observation comparison and authenticate the selected review."""
    fields(document, ("format", "candidate", "review"), _PREFIX + "_FIELDS")
    require(document["format"] == FORMAT, _PREFIX + "_FORMAT")
    require(type(requested_claim) is bytes, _PREFIX + "_REQUEST")
    request = fields(decode(requested_claim, budget.limits),
                     ("format", "candidate", "protocol_sha256", "authority"), _PREFIX + "_REQUEST")
    require(request["format"] == REQUEST_FORMAT and request["candidate"] == document["candidate"],
            _PREFIX + "_CANDIDATE_SELECTION")
    authority = fields(request["authority"], ("reviewer", "candidate_producer", "measurement_custodian"),
                       _PREFIX + "_AUTHORITY")
    require(all(type(name) is str and name for name in authority.values()), _PREFIX + "_AUTHORITY")

    require(isinstance(attachments, Mapping), _PREFIX + "_ATTACHMENTS")
    packet_pin, request_pin = raw_digest(source), raw_digest(requested_claim)
    blocked = set()
    if trust_snapshot is not None:
        require(isinstance(trust_snapshot, TrustSnapshot), _PREFIX + "_TRUST")
        blocked = trust_snapshot.withdrawn | trust_snapshot.advisories
        require(blocked.isdisjoint({packet_pin, request_pin, trust_snapshot.identity()}), _PREFIX + "_RESTRICTED")
    read = original_reader(attachments.__getitem__, blocked | {packet_pin, request_pin}, prefix=_PREFIX)
    candidate_pin = verify_source_index(document["candidate"], read, budget, prefix=_PREFIX)
    # Check the selected reference's own field types as well as object equality.
    require(verify_source_index(request["candidate"], read, budget, prefix=_PREFIX) == candidate_pin,
            _PREFIX + "_CANDIDATE_SELECTION")
    candidate = decode(read(candidate_pin, budget.limits.bytes), budget.limits)
    require(type(candidate) is dict, _PREFIX + "_CANDIDATE")
    evidence = fields(candidate.get("evidence"), ("sources",), _PREFIX + "_EVIDENCE")
    require(type(evidence["sources"]) is list, _PREFIX + "_EVIDENCE")
    originals = {}
    for item in evidence["sources"]:
        budget.tick()
        require(type(item) is dict and type(item.get("digest")) is str, _PREFIX + "_EVIDENCE")
        pin = item["digest"]
        require(pin != candidate_pin, _PREFIX + "_ALIAS")
        originals[pin] = read(pin, budget.limits.bytes)
    empirical = verify_real_verification(candidate, attachments=originals, budget=budget)
    protocol = candidate["protocol"]
    protocol_pin = protocol_identity_digest(protocol)
    require(request["protocol_sha256"] == protocol_pin, _PREFIX + "_PROTOCOL_SELECTION")
    review = None
    if document["review"] is not None:
        review = _check_review(document["review"], authority, {
            "format": REVIEW_FORMAT,
            "request_sha256": request_pin,
            "candidate_sha256": candidate_pin,
            "protocol_sha256": protocol_pin,
            "intended_use": protocol["intended_use"],
        }, read, budget, trust_snapshot, now, max_age, {packet_pin, request_pin, candidate_pin, *originals})
    review_status = "pending" if review is None else review["decision"]
    rejected = empirical["status"] == "REJECTED" or review_status == "reject"
    return {
        "status": "REJECTED" if rejected else "OPEN",
        "candidate_sha256": candidate_pin,
        "request_sha256": request_pin,
        "protocol_sha256": protocol_pin,
        "intended_use": protocol["intended_use"],
        "review_status": review_status,
        "authenticated_review": review,
        "original_measurement_sha256": sorted({row["source_digest"] for row in candidate["observations"]
                                               if row["origin"] == "real"}),
        **{key: empirical[key] for key in (
            "empirical_agreement", "real_observation_count", "held_out_observation_count",
            "held_out_agreement_count", "synthetic_evidence_only", "predictions",
        )},
        "reviewed_agreement_for_declared_measurements": (
            not rejected and review_status == "accept" and empirical["empirical_agreement"]
            and not empirical["synthetic_evidence_only"]
        ),
        "physical_validation": "NOT_ESTABLISHED",
    }
