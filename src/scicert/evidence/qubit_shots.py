"""Verify an attested single-apparatus shot log against an adopted qubit claim."""
from collections import Counter
from fractions import Fraction
import re

from ..core.budget import Limits
from ..core.codec import canonical, decode, digest, raw_digest
from ..core.errors import require
from ..language.v1.qubit_claims import prepare_claim
from ..numerics.rational import format_q
from ..policy.trust_snapshot import TrustSnapshot
from .attestations import verify_attestation
from .qubit_independence import NO_SIGNAL, _verify_independence, independence_risk
from .qubit_preparation import _verify_preparation, validate_preparation_plan
from .qubit_sampling import plan_risk, summarize_sampling

PLAN = "scicert-qubit-shot-plan/1"
SAMPLING_PLAN = "scicert-qubit-shot-plan/2"
PREPARATION_PLAN = "scicert-qubit-shot-plan/3"
INDEPENDENCE_PLAN = "scicert-qubit-shot-plan/4"
LOG = "scicert-qubit-shot-log/1"
REPORT = "scicert-qubit-shot-accounting/1"
SAMPLING_REPORT = "scicert-qubit-shot-accounting/2"
PREPARATION_REPORT = "scicert-qubit-shot-accounting/3"
INDEPENDENCE_REPORT = "scicert-qubit-shot-accounting/4"
MAX_SHOTS = 1024
DOCUMENT_LIMITS = Limits(bytes=512 * 1024, depth=12, nodes=40_000, string_chars=256)
SMALL_LIMITS = Limits(bytes=16 * 1024, depth=12, nodes=4096, string_chars=256)
_ID = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.:/-]{0,127}")
_HASH = re.compile(r"sha256:[0-9a-f]{64}")
_PLAN_FIELDS = {"format", "source_sha256", "apparatus", "run", "recorder", "start_at", "shot_count"}
_SHOT_FIELDS = {"slot", "preparation_event", "recorded_at", "status", "steps"}
_STATUSES = ("completed", "postselection_rejected", "acquisition_failed", "preparation_failed")
_OUTCOMES = ("plus", "minus")
_SELECTION = {"select_plus": "plus", "select_minus": "minus"}


def _document(raw, limits, fields, code):
    document = decode(raw, limits)
    require(type(document) is dict and set(document) == fields, code)
    return document


def decode_shot_trust(raw):
    """Load the same issuer and withdrawal fields used by the host trust policy."""
    configuration = decode(raw, SMALL_LIMITS)
    required = {"as_of", "expires_at", "issuers"}
    require(type(configuration) is dict and required <= configuration.keys() and
            configuration.keys() <= required | {"withdrawn", "advisories"}, "QUBIT_SHOT_TRUST_FIELDS")
    return TrustSnapshot(configuration["as_of"], configuration["expires_at"], configuration["issuers"],
                         configuration.get("withdrawn", ()), configuration.get("advisories", ()))


def _plan(raw, adopted):
    plan = decode(raw, SMALL_LIMITS)
    require(type(plan) is dict, "QUBIT_SHOT_PLAN_FIELDS")
    require(type(adopted) is str and raw_digest(raw) == adopted, "QUBIT_SHOT_PLAN_IDENTITY")
    format_ = plan.get("format")
    require(format_ in (PLAN, SAMPLING_PLAN, PREPARATION_PLAN, INDEPENDENCE_PLAN), "QUBIT_SHOT_PLAN_FORMAT")
    fields = _PLAN_FIELDS
    if format_ == SAMPLING_PLAN:
        fields = fields | {"sampling"}
    if format_ == PREPARATION_PLAN:
        fields = fields | {"preparation"} | ({"sampling"} & plan.keys())
    if format_ == INDEPENDENCE_PLAN:
        fields = fields | {"preparation", "sampling", "independence"}
    require(set(plan) == fields, "QUBIT_SHOT_PLAN_FIELDS")
    require(type(plan["source_sha256"]) is str and _HASH.fullmatch(plan["source_sha256"]) is not None,
            "QUBIT_SHOT_PLAN_FORMAT")
    require(all(type(plan[key]) is str and _ID.fullmatch(plan[key]) for key in ("apparatus", "run", "recorder")),
            "QUBIT_SHOT_PLAN_IDENTITY")
    require(type(plan["start_at"]) is int and plan["start_at"] >= 0 and
            type(plan["shot_count"]) is int and 1 <= plan["shot_count"] <= MAX_SHOTS, "QUBIT_SHOT_ROSTER")
    if "preparation" in plan:
        validate_preparation_plan(plan["preparation"])
    sampling_risk = plan_risk(plan["sampling"]) if "sampling" in plan else None
    diagnostic_risk = independence_risk(plan["independence"]) if "independence" in plan else None
    return plan, sampling_risk, diagnostic_risk


def _signed_log(plan, plan_id, raw_log, raw_envelope, signature, trust, now, max_age):
    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), "QUBIT_SHOT_TRUST_STALE")
    envelope = _document(raw_envelope, SMALL_LIMITS, {
        "subject", "purpose", "signer_id", "issued_at", "payload", "signature",
    }, "QUBIT_SHOT_ATTESTATION_FIELDS")
    issuers = trust.issuers
    signer = plan["recorder"]
    require(envelope["signer_id"] == signer and signer in issuers, "QUBIT_SHOT_RECORDER")
    require(type(raw_log) is bytes and len(raw_log) <= DOCUMENT_LIMITS.bytes and
            type(signature) is bytes and len(signature) == 64, "QUBIT_SHOT_SIGNED_INPUTS")
    attachments = {}
    for key, raw, media_type in (("payload", raw_log, "application/json"),
                                  ("signature", signature, "application/octet-stream")):
        identity = raw_digest(raw)
        require(envelope[key] == {"sha256": identity, "bytes": len(raw), "media_type": media_type},
                "QUBIT_SHOT_SIGNED_INPUTS")
        attachments[identity] = raw
    log = _document(raw_log, DOCUMENT_LIMITS, {"format", "plan_sha256", "apparatus", "run", "shots"},
                    "QUBIT_SHOT_LOG_FIELDS")
    require(log["format"] == LOG and log["plan_sha256"] == plan_id and
            all(log[key] == plan[key] for key in ("apparatus", "run")), "QUBIT_SHOT_LOG_BINDING")
    require(type(log["shots"]) is list and len(log["shots"]) == plan["shot_count"], "QUBIT_SHOT_ROSTER")
    blocked = trust.withdrawn | trust.advisories
    key = issuers[signer]["public_key"]
    roots = {plan_id, plan["source_sha256"], plan["apparatus"], plan["run"], signer,
             raw_digest(bytes.fromhex(key)), raw_digest(raw_envelope), raw_digest(canonical(envelope)),
             digest({"kind": "attestation", "schema_version": "0.2", "payload": envelope}),
             *attachments}
    require(roots.isdisjoint(blocked), "QUBIT_SHOT_WITHDRAWN")
    verify_attestation(envelope, attachments, issuers, subject=plan_id, purpose="origin",
                       evaluation_time=now, max_age=max_age, withdrawn=blocked)
    return log["shots"], envelope["issued_at"], roots


def _shot(slot, row, operations, last_selection):
    require(type(row) is dict and set(row) == _SHOT_FIELDS and
            type(row["slot"]) is int and row["slot"] == slot and
            type(row["preparation_event"]) is int and row["preparation_event"] >= 0 and
            type(row["recorded_at"]) is int, "QUBIT_SHOT_ROW")
    status, steps = row["status"], row["steps"]
    require(status in _STATUSES and type(steps) is list and len(steps) <= len(operations),
            "QUBIT_SHOT_TRACE")
    for index, (operation, outcome) in enumerate(zip(operations, steps)):
        require(outcome == "ok" if operation == "rotate" else outcome in _OUTCOMES, "QUBIT_SHOT_STEP")
        if operation in _SELECTION and outcome != _SELECTION[operation]:
            require(status == "postselection_rejected" and index + 1 == len(steps),
                    "QUBIT_SHOT_REJECTION")
            return "rejected", None
    if len(steps) == len(operations):
        require(status == "completed", "QUBIT_SHOT_TERMINAL")
        return "accepted", steps[-1]
    require(status == "acquisition_failed" or (status == "preparation_failed" and not steps),
            "QUBIT_SHOT_TERMINAL")
    return ("accepted" if len(steps) > last_selection else "unknown"), None


def _bounds(low, high, total):
    return {"lower": format_q(Fraction(low, total)), "upper": format_q(Fraction(high, total))}


def verify_shot_log(source, plan_raw, log_raw, attestation_raw, signature, *,
                    adopted_plan, trust, now, max_age, preparation_evidence=None, independence_evidence=None):
    """Reconstruct finite-cohort frequency bounds from a complete signed log."""
    plan, sampling_risk, diagnostic_risk = _plan(plan_raw, adopted_plan)
    needs_preparation = "preparation" in plan
    require(not needs_preparation or preparation_evidence is not None, "QUBIT_PREPARATION_EVIDENCE_REQUIRED")
    require(needs_preparation or preparation_evidence is None, "QUBIT_PREPARATION_PLAN_REQUIRED")
    require(diagnostic_risk is None or independence_evidence is not None, "QUBIT_INDEPENDENCE_EVIDENCE_REQUIRED")
    require(diagnostic_risk is not None or independence_evidence is None, "QUBIT_INDEPENDENCE_PLAN_REQUIRED")
    claim, _ = prepare_claim(source, plan["source_sha256"])
    shots, issued_at, roots = _signed_log(plan, adopted_plan, log_raw, attestation_raw,
                                          signature, trust, now, max_age)
    operations = tuple(name for name, _ in claim.operations) + ("final",)
    last_selection = max((i for i, operation in enumerate(operations) if operation in _SELECTION), default=-1)
    terminal = Counter()
    selection = Counter()
    hits, last_event, last_time = 0, -1, plan["start_at"]
    report_rows = []
    for slot, shot in enumerate(shots):
        condition, outcome = _shot(slot, shot, operations, last_selection)
        event, recorded_at = shot["preparation_event"], shot["recorded_at"]
        require(event > last_event, "QUBIT_SHOT_PREPARATION_REUSED_OR_OUT_OF_ORDER")
        require(last_time <= recorded_at <= issued_at, "QUBIT_SHOT_TIME")
        last_event, last_time = event, recorded_at
        identity = digest({"format": "scicert-qubit-preparation-event/1", "apparatus": plan["apparatus"],
                           "event": event})
        roots.add(identity)
        terminal[shot["status"]] += 1
        selection[condition] += 1
        hits += outcome == claim.outcome
        report_rows.append({**shot, "preparation_identity": identity, "selection": condition})

    require(roots.isdisjoint(trust.withdrawn | trust.advisories), "QUBIT_SHOT_WITHDRAWN")
    total = plan["shot_count"]
    accepted, unknown = selection["accepted"], selection["unknown"]
    missing = terminal["acquisition_failed"] + terminal["preparation_failed"]
    if claim.scope == "conditional":
        # Extremize the ratio by including every unresolved branch with a
        # miss or a hit. A possibly empty conditioning event stays undefined.
        unresolved_hits = accepted - terminal["completed"] + unknown
        target_bounds = _bounds(hits, hits + unresolved_hits, accepted + unknown) if accepted else None
    else:
        target_bounds = _bounds(hits, hits + missing, total)
    report = {
        "format": REPORT if sampling_risk is None else SAMPLING_REPORT,
        "status": "SHOT_ACCOUNTING_VERIFIED",
        "evidence": {"plan_sha256": adopted_plan, "source_sha256": plan["source_sha256"], "claim": claim.name,
                     "apparatus": plan["apparatus"], "run": plan["run"], "log_sha256": raw_digest(log_raw),
                     "attestation_sha256": raw_digest(attestation_raw), "recorder": plan["recorder"],
                     "issued_at": issued_at, "trust_snapshot": trust.identity(),
                     "evaluation_time": now, "max_age": max_age, "authority_dependencies": sorted(roots)},
        "attempted": total,
        "terminal_counts": {status: terminal[status] for status in _STATUSES},
        "selection": {"accepted": accepted, "rejected": selection["rejected"], "unknown": unknown,
                      "finite_cohort_bounds": _bounds(accepted, accepted + unknown, total)},
        "target": {"scope": claim.scope, "outcome": claim.outcome, "recorded_hits": hits,
                   "finite_cohort_bounds": target_bounds},
        "shots": report_rows,
        "error_layers": {"ideal_model": "separate-source-claim", "encoding": "unassessed",
                         "device_noise": "unassessed", "sampling": "unassessed",
                         "correction": "not-applied", "mitigation": "not-applied"},
        "authority": {"recorded_origin_authenticated": True, "fixed_roster_accounted": True,
                      "physical_preparation_independence_established": False,
                      "population_probability_established": False, "device_qualification_established": False},
    }
    if needs_preparation:
        evidence = _verify_preparation(preparation_evidence, plan, report, trust, now, max_age)
        report["format"] = PREPARATION_REPORT
        report["preparation_independence"] = evidence
        report["authority"]["preparation_independence_evidence_verified"] = True
        roots.update(evidence["authority_dependencies"])
    if diagnostic_risk is not None:
        evidence = _verify_independence(independence_evidence, plan, report, trust, now, max_age, diagnostic_risk)
        report["format"] = INDEPENDENCE_REPORT
        report["statistical_independence"] = evidence
        report["authority"].update(statistical_independence_evidence_verified=True,
                                   statistical_independence_established=False)
        roots.update(evidence["authority_dependencies"])
    if sampling_risk is not None:
        independence = report.get("statistical_independence")
        diagnostic_status = independence["diagnostics"]["status"] if independence is not None else None
        if diagnostic_status not in (None, NO_SIGNAL):
            report["error_layers"]["sampling"] = "withheld-by-independence-screen"
            report["sampling"] = {"status": "WITHHELD_BY_INDEPENDENCE_SCREEN", "diagnostic_status": diagnostic_status,
                                  "law": plan["sampling"]["law"], "failure_probability": format_q(sampling_risk)}
        else:
            report["error_layers"]["sampling"] = "model-conditional"
            report["sampling"] = summarize_sampling(
                scope=claim.scope, outcome=claim.outcome, total=total, accepted=accepted, unknown=unknown,
                completed=terminal["completed"], missing=missing, hits=hits, risk=sampling_risk,
            )
            if needs_preparation:
                report["sampling"]["preparation_evidence_sha256"] = report["preparation_independence"]["evidence_sha256"]
            if independence is not None:
                report["sampling"]["coverage_scope"] = "over-fixed-study-repetitions-including-withheld-reports"
        if independence is not None:
            report["sampling"]["independence_evidence_sha256"] = independence["evidence_sha256"]
    report["evidence"]["authority_dependencies"] = sorted(roots)
    return report
