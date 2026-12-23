"""Verify the prospective design and check the exact ordering of signed qubit shots."""
import re

from ..core.budget import Limits
from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..numerics.binary_order import binary_order_tests
from ..numerics.rational import format_q, rational
from .qubit_attestations import check_signed_capsule, require_fields

PROFILE = "fixed-cohort-exchangeability-diagnostics/v1"
EVIDENCE = "scicert-qubit-independence-evidence/1"
DESIGN = "scicert-qubit-independence-design/1"
REVIEW = "scicert-qubit-independence-review/1"
LIMITS = Limits(bytes=16 * 1024, depth=12, nodes=4096, string_chars=256)
NO_SIGNAL = "NO_DIAGNOSTIC_SIGNAL_DETECTED"
SIGNAL = "EXCHANGEABILITY_SIGNAL_DETECTED"
INSUFFICIENT = "INSUFFICIENT_DIAGNOSTIC_EVIDENCE"
DESIGN_CONTROLS = ("fixed-source-target-roster-and-diagnostic-risk", "outcome-blind-order-and-stopping")
REVIEW_CONTROLS = ("fixed-roster-and-no-outcome-dependent-stopping",
                   "same-measurement-configuration-and-ordered-acquisition-reviewed",
                   "carryover-shared-state-and-time-varying-effects-reviewed")
_ID = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.:/-]{0,127}")
_TESTS = ("runs", "first_half_hits")


def independence_risk(design):
    require_fields(design, {"profile", "reviewer", "false_alarm_probability"}, "QUBIT_INDEPENDENCE_PLAN_FIELDS")
    require(design["profile"] == PROFILE, "QUBIT_INDEPENDENCE_PROFILE")
    require(type(design["reviewer"]) is str and _ID.fullmatch(design["reviewer"]), "QUBIT_INDEPENDENCE_SIGNER")
    risk = rational(design["false_alarm_probability"], 128)
    require(0 < risk < 1, "QUBIT_INDEPENDENCE_RISK")
    return risk


def design_statement(plan_sha256):
    """Statement signed before collection starts for the adopted plan."""
    return {"format": DESIGN, "plan_sha256": plan_sha256, "profile": PROFILE,
            "controls": list(DESIGN_CONTROLS)}


def review_statement(plan_sha256, *, design_attestation_sha256, log_sha256, log_attestation_sha256,
                     preparation_evidence_sha256):
    """Statement of applicability review over the exact signed acquisition and preparation originals."""
    return {"format": REVIEW, "plan_sha256": plan_sha256, "profile": PROFILE,
            "design_attestation_sha256": design_attestation_sha256, "log_sha256": log_sha256,
            "log_attestation_sha256": log_attestation_sha256,
            "preparation_evidence_sha256": preparation_evidence_sha256, "controls": list(REVIEW_CONTROLS)}


def _series(shot_rows, scope, outcome):
    terminal = tuple(
        row["steps"][-1] == outcome if row["status"] == "completed" else None for row in shot_rows
    )
    if scope == "unconditional":
        return {"final_outcome": terminal}
    selected = tuple(None if row["selection"] == "unknown" else row["selection"] == "accepted"
                     for row in shot_rows)
    joint = tuple(False if condition is False else hit for condition, hit in zip(selected, terminal, strict=True))
    channels = {"selection": selected, "joint_outcome": joint}
    if scope == "conditional":
        # Keep unresolved members as missing in sequence. Only known rejections
        # can be removed from the conditional view.
        channels["selected_outcome"] = tuple(hit for condition, hit in zip(selected, terminal, strict=True)
                                             if condition is not False)
    return channels


def _test_series(values, allocated):
    missing = values.count(None)
    result = {"size": len(values), "missing": missing, "recorded_hits": values.count(True)}
    if missing or not values:
        status = "MISSING_VALUES" if missing else "EMPTY_SERIES"
        result["tests"] = {name: {"status": status, "p_value": None} for name in _TESTS}
        return result
    tests = {}
    for name, statistic, p_value, attainable in binary_order_tests(values):
        if p_value <= allocated:
            status = "SIGNAL_DETECTED"
        elif attainable > allocated:
            status = "NO_ATTAINABLE_REJECTION"
        else:
            status = "NO_SIGNAL_DETECTED"
        tests[name] = {"status": status, "statistic": statistic, "p_value": format_q(p_value),
                       "minimum_attainable_p_value": format_q(attainable)}
    result["tests"] = tests
    return result


def diagnose_order(shot_rows, scope, outcome, risk):
    """Screen source-defined ordered records without filling or deleting missing outcomes."""
    channels = _series(shot_rows, scope, outcome)
    allocated = risk / (len(_TESTS) * len(channels))
    series = {name: _test_series(values, allocated) for name, values in channels.items()}
    statuses = {test["status"] for channel in series.values() for test in channel["tests"].values()}
    if "SIGNAL_DETECTED" in statuses:
        status = SIGNAL
    elif statuses == {"NO_SIGNAL_DETECTED"}:
        status = NO_SIGNAL
    else:
        status = INSUFFICIENT
    return {"status": status, "null": "uniform-binary-order-given-counts-within-each-source-defined-view",
            "family_false_alarm_probability": format_q(risk), "per_test_threshold": format_q(allocated),
            "series": series}


def _verify_independence(raw, plan, report, trust, now, max_age, risk):
    bundle = decode(raw, LIMITS)
    require_fields(bundle, {"format", "design", "review"}, "QUBIT_INDEPENDENCE_EVIDENCE_FIELDS")
    require(bundle["format"] == EVIDENCE, "QUBIT_INDEPENDENCE_EVIDENCE_FORMAT")
    reviewer = plan["independence"]["reviewer"]
    issuers = trust.issuers
    require(reviewer in issuers and all(
        issuers[reviewer]["public_key"] != issuers[actor]["public_key"]
        for actor in (plan["recorder"], plan["preparation"]["controller"])
    ), "QUBIT_INDEPENDENCE_CREDENTIAL_SEPARATION")
    blocked = trust.withdrawn | trust.advisories
    subject = report["evidence"]
    plan_sha256 = subject["plan_sha256"]
    design, design_sha256, design_attestation, design_time, roots = check_signed_capsule(
        bundle["design"], reviewer, "protocol-commitment", plan_sha256, issuers, blocked, now, max_age,
        limits=LIMITS, diagnostic="QUBIT_INDEPENDENCE",
    )
    require(design == design_statement(plan_sha256), "QUBIT_INDEPENDENCE_DESIGN_BINDING")
    require(design_time < plan["start_at"], "QUBIT_INDEPENDENCE_DESIGN_ORDER")
    review, review_sha256, review_attestation, review_time, review_roots = check_signed_capsule(
        bundle["review"], reviewer, "review", plan_sha256, issuers, blocked, now, max_age,
        limits=LIMITS, diagnostic="QUBIT_INDEPENDENCE",
    )
    preparation = report["preparation_independence"]
    expected_review = review_statement(
        plan_sha256, design_attestation_sha256=design_attestation, log_sha256=subject["log_sha256"],
        log_attestation_sha256=subject["attestation_sha256"], preparation_evidence_sha256=preparation["evidence_sha256"],
    )
    require(review == expected_review, "QUBIT_INDEPENDENCE_REVIEW_BINDING")
    require(max(subject["issued_at"], preparation["review_issued_at"]) <= review_time,
            "QUBIT_INDEPENDENCE_REVIEW_ORDER")
    evidence_sha256 = raw_digest(raw)
    roots.update(review_roots | {evidence_sha256})
    require(roots.isdisjoint(blocked), "QUBIT_INDEPENDENCE_WITHDRAWN")
    diagnostics = diagnose_order(report["shots"], report["target"]["scope"], report["target"]["outcome"], risk)
    return {"profile": PROFILE, "evidence_sha256": evidence_sha256, "reviewer": reviewer,
            "design_sha256": design_sha256, "design_attestation_sha256": design_attestation, "design_issued_at": design_time,
            "review_sha256": review_sha256, "review_attestation_sha256": review_attestation, "review_issued_at": review_time,
            "reviewed_controls": review["controls"], "diagnostics": diagnostics, "authority_dependencies": sorted(roots)}
