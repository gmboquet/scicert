"""Check independently recorded reset, preparation and release evidence."""
import re

from ..core.budget import Limits
from ..core.codec import canonical, decode, digest, raw_digest
from ..core.errors import require
from .qubit_attestations import check_signed_capsule, require_fields as _fields

PROFILE = "exclusive-reset-and-reprepare/v1"
EVIDENCE = "scicert-qubit-preparation-evidence/1"
PROTOCOL = "scicert-qubit-preparation-protocol/1"
TRACE = "scicert-qubit-preparation-trace/1"
REVIEW = "scicert-qubit-preparation-review/1"
LIMITS = Limits(bytes=768 * 1024, depth=12, nodes=48_000, string_chars=256)
REVIEW_CONTROLS = (
    "reset-readback-and-fresh-initialization",
    "exclusive-access-through-attempt-release",
    "carryover-and-shared-control-state-assessed",
)
_ID = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.:/-]{0,127}")
_HASH = re.compile(r"sha256:[0-9a-f]{64}")
_ATTEMPT_FIELDS = {
    "slot", "reset_event", "reset_started_at", "reset_verified_at", "reset_readback",
    "preparation_event", "preparation_finished_at", "preparation_status",
    "release_event", "released_at", "release_status",
}


def validate_preparation_plan(configuration):
    _fields(configuration, {"profile", "protocol_sha256", "controller", "reviewer"},
            "QUBIT_PREPARATION_PLAN_FIELDS")
    require(configuration["profile"] == PROFILE and type(configuration["protocol_sha256"]) is str
            and _HASH.fullmatch(configuration["protocol_sha256"]), "QUBIT_PREPARATION_PROTOCOL")
    require(all(type(configuration[role]) is str and _ID.fullmatch(configuration[role])
                for role in ("controller", "reviewer")), "QUBIT_PREPARATION_SIGNER")


def review_statement(evidence, *, plan_sha256, log_sha256, log_attestation_sha256):
    """Construct the statement a reviewer signs after inspecting the originals."""
    trace = evidence["trace"]
    return {
        "format": REVIEW, "profile": PROFILE, "plan_sha256": plan_sha256,
        "protocol_sha256": raw_digest(canonical(evidence["protocol"])),
        "trace_sha256": raw_digest(canonical(trace["body"])),
        "trace_attestation_sha256": raw_digest(canonical(trace["attestation"])),
        "log_sha256": log_sha256, "log_attestation_sha256": log_attestation_sha256,
        "controls": list(REVIEW_CONTROLS),
        "decision": "supports-scoped-preparation-independence",
    }


def _check_attempts(attempts, shot_rows, *, start_at, trace_issued_at, apparatus, roots):
    require(type(attempts) is list and len(attempts) == len(shot_rows), "QUBIT_PREPARATION_ROSTER")
    release_event, released_at = -1, start_at
    prepared = 0
    for attempt, shot in zip(attempts, shot_rows, strict=True):
        _fields(attempt, _ATTEMPT_FIELDS, "QUBIT_PREPARATION_ATTEMPT_FIELDS")
        require(all(type(attempt[key]) is int for key in _ATTEMPT_FIELDS
                    - {"reset_readback", "preparation_status", "release_status"}),
                "QUBIT_PREPARATION_ATTEMPT_TYPE")
        require((attempt["slot"], attempt["preparation_event"]) == (shot["slot"], shot["preparation_event"]),
                "QUBIT_PREPARATION_SHOT_BINDING")
        require(release_event < attempt["reset_event"] < attempt["preparation_event"] < attempt["release_event"],
                "QUBIT_PREPARATION_EVENT_REUSE_OR_ORDER")
        require(released_at <= attempt["reset_started_at"] <= attempt["reset_verified_at"]
                <= attempt["preparation_finished_at"] <= shot["recorded_at"]
                <= attempt["released_at"] <= trace_issued_at, "QUBIT_PREPARATION_WINDOW")
        require(attempt["reset_readback"] == "confirmed", "QUBIT_PREPARATION_RESET")
        require(attempt["release_status"] == "released", "QUBIT_PREPARATION_RELEASE")
        expected = "failed" if shot["status"] == "preparation_failed" else "prepared"
        require(attempt["preparation_status"] == expected, "QUBIT_PREPARATION_OUTCOME")
        prepared += expected == "prepared"
        release_event, released_at = attempt["release_event"], attempt["released_at"]
        for event in (attempt["reset_event"], release_event):
            roots.add(digest({"format": "scicert-qubit-controller-event/1", "apparatus": apparatus,
                              "event": event}))
    return prepared


def _verify_preparation(raw, plan, report, trust, now, max_age):
    """Verify scoped preparation evidence using the already checked shot originals."""
    capsule = decode(raw, LIMITS)
    _fields(capsule, {"format", "protocol", "trace", "review"}, "QUBIT_PREPARATION_EVIDENCE_FIELDS")
    require(capsule["format"] == EVIDENCE, "QUBIT_PREPARATION_EVIDENCE_FORMAT")
    selection, subject = plan["preparation"], report["evidence"]
    protocol = capsule["protocol"]
    _fields(protocol, {"format", "apparatus", "source_sha256", "configuration_sha256", "profile"},
            "QUBIT_PREPARATION_PROTOCOL_FIELDS")
    protocol_sha256 = raw_digest(canonical(protocol))
    require(protocol["format"] == PROTOCOL and protocol["profile"] == PROFILE
            and protocol_sha256 == selection["protocol_sha256"]
            and all(protocol[key] == plan[key] for key in ("apparatus", "source_sha256"))
            and type(protocol["configuration_sha256"]) is str and _HASH.fullmatch(protocol["configuration_sha256"]),
            "QUBIT_PREPARATION_PROTOCOL")
    issuers = trust.issuers
    signers = (plan["recorder"], selection["controller"], selection["reviewer"])
    require(all(signer in issuers for signer in signers)
            and len({issuers[signer]["public_key"] for signer in signers}) == len(signers),
            "QUBIT_PREPARATION_CREDENTIAL_SEPARATION")
    blocked = trust.withdrawn | trust.advisories
    plan_sha256 = subject["plan_sha256"]
    trace, trace_sha256, trace_attestation, trace_time, roots = check_signed_capsule(
        capsule["trace"], selection["controller"], "origin", plan_sha256, issuers, blocked, now, max_age,
        limits=LIMITS, diagnostic="QUBIT_PREPARATION",
    )
    _fields(trace, {"format", "plan_sha256", "protocol_sha256", "configuration_sha256", "apparatus",
                    "run", "attempts"}, "QUBIT_PREPARATION_TRACE_FIELDS")
    require(trace["format"] == TRACE and trace["plan_sha256"] == plan_sha256
            and trace["protocol_sha256"] == protocol_sha256
            and trace["configuration_sha256"] == protocol["configuration_sha256"]
            and all(trace[key] == plan[key] for key in ("apparatus", "run")),
            "QUBIT_PREPARATION_TRACE_BINDING")
    review, review_sha256, review_attestation, review_time, review_roots = check_signed_capsule(
        capsule["review"], selection["reviewer"], "review", plan_sha256, issuers, blocked, now, max_age,
        limits=LIMITS, diagnostic="QUBIT_PREPARATION",
    )
    require(review == review_statement(capsule, plan_sha256=plan_sha256, log_sha256=subject["log_sha256"],
                                       log_attestation_sha256=subject["attestation_sha256"]),
            "QUBIT_PREPARATION_REVIEW_BINDING")
    require(max(trace_time, subject["issued_at"]) <= review_time, "QUBIT_PREPARATION_REVIEW_ORDER")
    prepared = _check_attempts(trace["attempts"], report["shots"], start_at=plan["start_at"],
                               trace_issued_at=trace_time, apparatus=plan["apparatus"], roots=roots)
    evidence_sha256 = raw_digest(raw)
    roots.update(review_roots | {protocol_sha256, protocol["configuration_sha256"], evidence_sha256})
    require(roots.isdisjoint(blocked), "QUBIT_PREPARATION_WITHDRAWN")
    return {
        "status": "SCOPED_PREPARATION_EVIDENCE_VERIFIED",
        "profile": PROFILE, "evidence_sha256": evidence_sha256, "protocol_sha256": protocol_sha256,
        "configuration_sha256": protocol["configuration_sha256"],
        "trace_sha256": trace_sha256, "trace_attestation_sha256": trace_attestation, "trace_issued_at": trace_time,
        "review_sha256": review_sha256, "review_attestation_sha256": review_attestation, "review_issued_at": review_time,
        "controller": selection["controller"], "reviewer": selection["reviewer"], "reviewed_controls": review["controls"],
        "successfully_prepared": prepared, "failed_preparations": len(trace["attempts"]) - prepared,
        "authority_dependencies": sorted(roots),
    }
