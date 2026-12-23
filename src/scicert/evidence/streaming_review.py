"""Recover the issued evidence prefix and scope of a streaming decision."""

from ..campaign.risk_ledger import verify_family_audit
from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..language.v1.campaigns import CHECKPOINT_LIMITS, CampaignLedger, ExecutionIdentity
from ..numerics.rational import format_q
from .geolean_handoff_common import LIMITS, fields, original_reader


REQUEST = "scicert-streaming-decision-request/1"
REVIEW = "scicert-streaming-decision-review/1"
_CODE = "STREAMING_REVIEW"
_CLOCKS = {
    "attempt": "registered_at",
    "observation": "observed_at",
    "decision": "decided_at",
    "feedback": "recorded_at",
}


def review_issued_stream(request_raw, *, adopted_request_sha256, originals, declared_protocol,
                         declared_decision, declared_cutoff):
    """Reopen one issued/current campaign pair and the issue-time family audit."""
    require(type(request_raw) is bytes and raw_digest(request_raw) == adopted_request_sha256,
            _CODE + "_REQUEST")
    request = fields(decode(request_raw, LIMITS), (
        "format", "campaign_sha256", "protocol_sha256", "decision_id", "evidence_cutoff",
        "issued", "current", "risk_audit", "current_execution",
    ), _CODE + "_REQUEST")
    cutoff = request["evidence_cutoff"]
    require(request["format"] == REQUEST and request["protocol_sha256"] == declared_protocol
            and request["decision_id"] == declared_decision and type(cutoff) is int
            and cutoff == declared_cutoff and cutoff > 0, _CODE + "_TARGET")
    read = original_reader(originals, {adopted_request_sha256}, prefix=_CODE)

    issued = fields(request["issued"], ("checkpoint_sha256", "head"), _CODE + "_ISSUED")
    current = fields(request["current"], ("checkpoint_sha256", "head"), _CODE + "_CURRENT")
    issued_raw = read(issued["checkpoint_sha256"], CHECKPOINT_LIMITS.bytes)
    issued_ledger = CampaignLedger.resume(
        issued_raw, expected_head=issued["head"], expected_campaign=request["campaign_sha256"],
    )
    issued_events = decode(issued_raw, CHECKPOINT_LIMITS)["events"]
    require(issued_events and issued_events[-1]["kind"] == "decision", _CODE + "_ISSUANCE")
    decision = issued_events[-1]["record"]
    require(decision["decision_id"] == declared_decision and decision["evidence_cutoff"] == cutoff,
            _CODE + "_ISSUANCE")
    prefix = issued_events[:cutoff]
    require(all(event["record"][_CLOCKS[event["kind"]]] <= decision["decided_at"] for event in prefix),
            _CODE + "_FUTURE_EVIDENCE")

    protocol = decode(read(declared_protocol, LIMITS.bytes), LIMITS)
    campaign = issued_ledger.campaign
    require(type(protocol) is dict and protocol == campaign.to_dict()["protocol"]
            and campaign.identity == request["campaign_sha256"]
            and campaign.protocol_identity == decision["policy_identity"] == declared_protocol,
            _CODE + "_PROTOCOL")
    audit = fields(request["risk_audit"], ("sha256", "head"), _CODE + "_RISK")
    allocations, spent = verify_family_audit(
        decode(read(audit["sha256"], LIMITS.bytes), LIMITS), family=campaign.campaign_id,
        total=protocol.get("family_risk"), expected_head=audit["head"],
    )
    charged = {}
    for event in prefix:
        if event["kind"] != "attempt":
            continue
        attempt = event["record"]["request"]
        code = _CODE + "_RISK"
        require(type(attempt) is dict and {"look", "reserved_risk", "protocol"} <= attempt.keys(), code)
        look = attempt["look"]
        require(type(look) is str and look in allocations and look not in charged, code)
        amount, policy, state = allocations[look]
        require((attempt["reserved_risk"], attempt["protocol"]) == (amount, policy)
                and policy == declared_protocol, code)
        charged[look] = {"amount": amount, "state": state}
    require(charged.keys() == allocations.keys() and type(decision["payload"]) is dict
            and decision["payload"].get("risk_reserved") == format_q(spent), _CODE + "_RISK")

    current_raw = read(current["checkpoint_sha256"], CHECKPOINT_LIMITS.bytes)
    current_ledger = CampaignLedger.resume(
        current_raw, expected_head=current["head"], expected_campaign=campaign.identity, limits=issued_ledger.limits,
    )
    observed_events = decode(current_raw, CHECKPOINT_LIMITS)["events"]
    require(len(observed_events) >= len(issued_events)
            and observed_events[len(issued_events) - 1]["event_identity"] == issued["head"], _CODE + "_PREFIX")
    execution = ExecutionIdentity.from_dict(request["current_execution"])
    applicability = current_ledger.revalidate(declared_decision, execution)
    return {
        "format": REVIEW, "request_sha256": adopted_request_sha256, "protocol_sha256": declared_protocol,
        "issued": {**issued, "decision": decision, "evidence_head": prefix[-1]["event_identity"]},
        "risk_audit": {**audit, "total_spent": format_q(spent), "allocations": charged},
        "current": {**current, "applicability": applicability},
        "scope": "selected-recorded-prefix-only",
        "global_completeness_established": False, "external_chronology_established": False,
        "native_proof_established": False, "study_sampling_established": False, "future_guarantee": False,
    }
