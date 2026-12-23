"""Replay terminal promotion evidence and a signed incident on an isolated store."""
from contextlib import closing, contextmanager
from dataclasses import dataclass
from pathlib import Path
import re
import sqlite3
from tempfile import TemporaryDirectory

from ..campaign.lineage import TrainingLineage
from ..campaign.promotion import CheckpointPromotionGate, ROLLBACK
from ..campaign.shared_promotion_risk import SharedPromotionRisk
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..policy.training_admission import TrainingAdmission
from ..policy.training_import import SQLiteTrainingStore
from .attestations import attestation_dependencies, require_independent_reviewer, verify_attestation
from .rsi_transfer import _replay_proofs


REHEARSAL_FORMAT = "scicert-rsi-promotion-rehearsal/1"
RESULT_FORMAT = "scicert-rsi-promotion-review/1"
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")


@dataclass(frozen=True)
class PromotionRehearsal:
    request: bytes
    withdrawal_authority: str
    withdrawal_attestation: dict
    rollback: bytes
    rollback_attestation: dict
    attachments: dict


def _backup(source, destination):
    require(not source.in_transaction, "RSI_PROMOTION_ACTIVE_TRANSACTION")
    with closing(sqlite3.connect(destination)) as copy:
        source.backup(copy)


def _gate(store, original, shared_risk):
    lineage = TrainingLineage(store.path) if original.lineage is not None else None
    metrology = {group: dict(roles) for group, roles in original.metrology_authorities.items()}
    return CheckpointPromotionGate(store, confirmation_lineage=lineage, shared_risk=shared_risk,
                                   metrology_authorities=metrology)


@contextmanager
def _rehearsal_store(updates):
    with TemporaryDirectory(prefix="scicert-promotion-rehearsal-") as directory:
        path = Path(directory)
        copy = path / "campaign.sqlite"
        _backup(updates.store.connection, copy)
        risk = None
        original = updates.gate.shared_risk
        if original is not None:
            risk_path = path / "shared-risk.sqlite"
            with closing(original._read_connection()) as source:
                _backup(source, risk_path)
            risk = SharedPromotionRisk(risk_path, expected_identity=original.identity)
        yield copy, risk


def _checked_request(host, subject, head, history, assessments, trust, now, max_age):
    rehearsal = host.promotion_rehearsal
    require(type(rehearsal) is PromotionRehearsal, "RSI_PROMOTION_REHEARSAL_REQUIRED")
    request = decode(rehearsal.request)
    require(type(request) is dict and set(request) == {
        "format", "candidate", "subject_sha256", "campaign", "checkpoint", "revision", "withdrawal", "rollback_sha256",
    } and request["format"] == REHEARSAL_FORMAT and canonical(request) == rehearsal.request,
            "RSI_PROMOTION_REHEARSAL_FIELDS")
    require(head is not None and head["usable"] and type(request["revision"]) is int
            and request["revision"] == head["revision"] and request["checkpoint"] == head["checkpoint"]
            and request["candidate"] == subject["candidate"] and request["subject_sha256"] == host.adopted_digest
            and request["campaign"] == subject["campaign"], "RSI_PROMOTION_REHEARSAL_SELECTION")
    target = request["withdrawal"]
    require(type(target) is dict and set(target) == {"kind", "identity"}
            and type(target["kind"]) is str and 0 < len(target["kind"]) <= 128
            and target["kind"] not in {"dataset", "checkpoint"}
            and type(target["identity"]) is str and _DIGEST.fullmatch(target["identity"]),
            "RSI_PROMOTION_REHEARSAL_WITHDRAWAL")
    rollback = decode(rehearsal.rollback)
    baseline = history["attempts"][0]["pre"]
    require(type(rollback) is dict and set(rollback) == {"format", "campaign", "from", "to", "revision", "reason", "reviewer"}
            and rollback["format"] == ROLLBACK and raw_digest(rehearsal.rollback) == request["rollback_sha256"]
            and rollback["from"] == head["checkpoint"] and rollback["to"] == baseline
            and type(rollback["revision"]) is int and rollback["revision"] == head["revision"]
            and rollback["campaign"] == subject["campaign"] and type(rollback["reviewer"]) is str,
            "RSI_PROMOTION_REHEARSAL_BASELINE")
    issuers = trust.issuers
    withdrawal = rehearsal.withdrawal_attestation
    require(type(withdrawal) is dict and withdrawal.get("signer_id") == rehearsal.withdrawal_authority
            and type(rehearsal.withdrawal_authority) is str and rehearsal.withdrawal_authority in issuers,
            "RSI_PROMOTION_REHEARSAL_AUTHORITY")
    signer = issuers[rehearsal.withdrawal_authority]
    require(signer["valid_from"] <= now <= signer["valid_until"], "RSI_PROMOTION_REHEARSAL_AUTHORITY")
    producers = {decode(host.updates.evidence(row["attempt"])["request"])["trainer"] for row in assessments}
    require(producers <= issuers.keys(), "RSI_PROMOTION_REHEARSAL_AUTHORITY")
    require_independent_reviewer(issuers, rehearsal.withdrawal_authority, *producers)
    require(rollback["reviewer"] in issuers, "RSI_PROMOTION_REHEARSAL_AUTHORITY")
    require_independent_reviewer(issuers, rollback["reviewer"], *producers)
    pin = raw_digest(rehearsal.request)
    unavailable = trust.withdrawn | trust.advisories
    dependencies = {pin, request["rollback_sha256"], raw_digest(canonical(withdrawal)), target["identity"],
                    raw_digest(bytes.fromhex(signer["public_key"]))}
    require(dependencies.isdisjoint(unavailable), "RSI_PROMOTION_REHEARSAL_WITHDRAWN")
    body = verify_attestation(withdrawal, rehearsal.attachments, issuers, subject=pin, purpose="withdrawal",
                              evaluation_time=now, max_age=max_age, withdrawn=unavailable)
    require(body == request, "RSI_PROMOTION_REHEARSAL_AUTHORITY")
    dependencies.update(attestation_dependencies(withdrawal, signer))
    return target, baseline, dependencies


def _require_persisted_withdrawal(store, event, diagnostic):
    withdrawal = {key: event[key] for key in ("kind", "identity", "reason")}
    for affected in event["affected"]:
        state = store.current_training_use(affected["kind"], affected["identity"])
        require(not state["usable"] and withdrawal in state["withdrawals"], diagnostic)


def rehearse_promotion(host, subject, head, history, assessments, decisions, *, trust, witness_trust, now, max_age):
    target, baseline, dependencies = _checked_request(host, subject, head, history, assessments, witness_trust, now, max_age)
    rehearsal = host.promotion_rehearsal
    campaign = subject["campaign"]
    options = {"trust": trust, "now": now, "max_age": max_age}
    datasets = {dataset for row in history["attempts"] for dataset in row["datasets"]}
    original = host.updates.gate
    with _rehearsal_store(host.updates) as (snapshot, risk):
        with closing(SQLiteTrainingStore(snapshot)) as store:
            gate = _gate(store, original, risk)
            require(gate.current(campaign, **options) == head and gate.decisions(campaign) == decisions,
                    "RSI_PROMOTION_REHEARSAL_SNAPSHOT_CHANGED")
            baseline_state = store.current_training_use("checkpoint", baseline, withdrawn=trust.withdrawn)
            require(baseline_state["manifest"]["host_supplied_baseline"] is True and baseline_state["usable"]
                    and raw_digest(host.checkpoints[baseline]) == baseline, "RSI_PROMOTION_REHEARSAL_BASELINE")
            event = store.withdraw_training_use(target["kind"], target["identity"], "approved release rehearsal")
            affected = {(row["kind"], row["identity"]) for row in event["affected"]}
            affected_datasets = sorted(datasets & {identity for kind, identity in affected if kind == "dataset"})
            require(affected_datasets and ("checkpoint", head["checkpoint"]) in affected
                    and ("checkpoint", baseline) not in affected, "RSI_PROMOTION_REHEARSAL_PROPAGATION")
            _require_persisted_withdrawal(store, event, "RSI_PROMOTION_REHEARSAL_PROPAGATION")
            admission = TrainingAdmission(host.records.__getitem__)
            for dataset in affected_datasets:
                try:
                    store.read_dataset(dataset, admission=admission, withdrawn=trust.withdrawn)
                except VerificationError as error:
                    require(error.code == "TRAINING_INPUT_WITHDRAWN", "RSI_PROMOTION_REHEARSAL_DATASET_READ")
                else:
                    raise VerificationError("RSI_PROMOTION_REHEARSAL_DATASET_READ")
            revoked_head = gate.current(campaign, **options)
            require(revoked_head["checkpoint"] == head["checkpoint"] and not revoked_head["usable"],
                    "RSI_PROMOTION_REHEARSAL_PROPAGATION")
            rollback = gate.rollback(rehearsal.rollback, rehearsal.rollback_attestation, rehearsal.attachments, **options)
            rollback_signer = trust.issuers[rehearsal.rollback_attestation["signer_id"]]
            dependencies.update(attestation_dependencies(rehearsal.rollback_attestation, rollback_signer))
            dependencies.add(raw_digest(bytes.fromhex(rollback_signer["public_key"])))
        with closing(SQLiteTrainingStore(snapshot)) as store:
            gate = _gate(store, original, risk)
            restarted = gate.current(campaign, **options)
            require(restarted["checkpoint"] == rollback["head"] == baseline and restarted["usable"]
                    and restarted["revision"] == head["revision"] + 1 and gate.decisions(campaign) == decisions,
                    "RSI_PROMOTION_REHEARSAL_RESTART")
            _require_persisted_withdrawal(store, event, "RSI_PROMOTION_REHEARSAL_RESTART")
    return {"request_sha256": raw_digest(rehearsal.request), "dependencies": sorted(dependencies),
            "withdrawal": event, "blocked_datasets": affected_datasets, "withheld_head": revoked_head,
            "rollback": rollback, "restart": restarted}


def review_promotions(host, subject, history, assessments, head, decisions, others, transfer, *, trust, witness_trust, now, max_age):
    from .shared_identity import validator_identity

    compare, blockers, results = {}, [], []
    unavailable = trust.withdrawn | trust.advisories
    for attempt, stage in zip(history["attempts"], assessments, strict=True):
        if attempt["status"] != "completed":
            continue
        checked, decision = stage["assessment"], stage["recorded_decision"]
        if checked is None or decision is None:
            blockers.append("RSI_PROMOTION_TERMINAL_REVIEW_REQUIRED")
            continue
        adoption = attempt["scientific_protocol"] or {}
        source_frame = (checked.get("decision_training_update") or {}).get("source_frame")
        if not (adoption.get("owner_attested_measured_study_adopted") or source_frame):
            blockers.append("RSI_PROMOTION_OWNER_STUDY_REQUIRED")
        if not checked["protected_confirmation_checked"]:
            blockers.append("RSI_PROMOTION_PROTECTED_CONFIRMATION_REQUIRED")
        if not unavailable.isdisjoint(decision["authority_dependencies"]):
            blockers.append("RSI_PROMOTION_DEPENDENCY_WITHDRAWN")
        audit = host.updates.gate.audit(decision["protocol"])
        protocol = decode(audit["protocol_bytes"])
        results.append({"attempt": attempt["attempt"], "checkpoint": attempt["post"],
                        "protocol_sha256": raw_digest(audit["protocol_bytes"]),
                        "report_sha256": raw_digest(audit["report_bytes"]), "decision": decision["status"],
                        "reviewer": protocol["reviewer"], "reasons": decision["reasons"]})
        compare[attempt["attempt"]] = (audit, protocol)
    if not results or others:
        blockers.append("RSI_PROMOTION_REVIEW_COVERAGE")
    rehearsal = None
    try:
        rehearsal = rehearse_promotion(host, subject, head, history, assessments, decisions, trust=trust,
                                      witness_trust=witness_trust, now=now, max_age=max_age)
    except VerificationError as error:
        blockers.append(error.code)
    proofs = {}
    if not blockers:
        try:
            proofs = transfer["native_proofs"] if transfer["native_proofs"].keys() == compare.keys() else (
                _replay_proofs(host, compare, trust, now, max_age)
            )
        except VerificationError as error:
            blockers.append(error.code)
    return {"format": RESULT_FORMAT, "candidate": subject["candidate"], "subject_sha256": host.adopted_digest,
            "validator": validator_identity(review_promotions), "host_approval_sha256": host.host_approval_sha256,
            "trust_snapshot": witness_trust.identity(), "campaign_trust_snapshot": trust.identity(), "evaluated_at": now,
            "status": "ESTABLISHED" if not blockers else "NOT_ESTABLISHED", "blockers": sorted(set(blockers)),
            "completed_reviews": results, "native_proofs": proofs, "rehearsal": rehearsal,
            "production_authorized": False}
