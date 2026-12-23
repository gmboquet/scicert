"""Read the exact five-channel joint-risk request and its reported bounds."""

from collections.abc import Mapping
from fractions import Fraction

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q, rational
from .geolean_handoff_common import fields, original_reader, verify_source_index


REQUEST = "geolean-joint-risk-profile-request/1"
REPORT = "geolean-joint-risk-profile-report/1"
RESULT = "scicert-joint-risk-preparation/1"
WARRANT = "scicert-joint-risk-marginal-warrant/1"
PROOF_INPUT = "scicert-geolean-joint-risk-proof-input/1"
FORMAL_INTAKE = "GEOLEAN-IN-W44-A04"
THEOREM = "GeoLean.Statistics.JointRiskProfileSource.OriginalCertificate.conditional_coverage"

DIRECT_CHANNELS = ("numerical", "sampling", "execution", "selection")
SCOPE_ROLES = ("candidate", "law", "procedure", "selector")
BRANCH_ROLES = ("branch", "event_family", "filtration", "stop_rule", "warrant")
DECLARATION_FIELDS = (*DIRECT_CHANNELS, "originals", "calibration", "maximum_risk")


def _resolve_index(value, read, budget):
    return verify_source_index(value, read, budget, prefix="JOINT_RISK")


def _risk(value, budget):
    risk = budget.fraction(rational(value, min(budget.limits.input_integer_bits, 256)))
    require(0 <= risk <= 1, "JOINT_RISK_RANGE")
    return risk


def _capped_sum(terms, budget):
    result = Fraction(0)
    for term in terms:
        result = budget.fraction(min(Fraction(1), result + term))
    return result


def prepare_original_joint_risk(request_raw, report_raw, *, adopted_request_sha256, originals, budget=None):
    """Bind the original indexed roles and recompute dependent-event risk on the adopted law."""
    budget = budget or Budget()
    prepared, _ = _prepare(request_raw, report_raw, adopted_request_sha256, originals, budget)
    return prepared


def _prepare(request_raw, report_raw, adopted_request_sha256, originals, budget):
    limits = budget.limits
    require(type(request_raw) is bytes and type(report_raw) is bytes, "JOINT_RISK_BYTES")
    require(len(request_raw) + len(report_raw) <= limits.bytes, "BYTE_LIMIT")
    require(isinstance(originals, Mapping), "JOINT_RISK_ORIGINALS")
    require(raw_digest(request_raw) == adopted_request_sha256, "JOINT_RISK_SELECTION")
    request = fields(decode(request_raw, limits), ("format", "declaration"), "JOINT_RISK_REQUEST")
    report = fields(decode(report_raw, limits), ("format", "declaration", "failure_upper", "success_lower"),
                    "JOINT_RISK_REPORT")
    require(request["format"] == REQUEST and report["format"] == REPORT, "JOINT_RISK_FORMAT")
    declaration = fields(request["declaration"], DECLARATION_FIELDS, "JOINT_RISK_DECLARATION")
    require(canonical(declaration, limits) == canonical(report["declaration"], limits), "JOINT_RISK_SCOPE")

    report_sha256 = raw_digest(report_raw)
    read = original_reader(originals.__getitem__, frozenset((adopted_request_sha256, report_sha256)), prefix="JOINT_RISK")
    scope = fields(declaration["originals"], SCOPE_ROLES, "JOINT_RISK_SCOPE")
    for role in SCOPE_ROLES:
        _resolve_index(scope[role], read, budget)

    channels = {}
    for channel in DIRECT_CHANNELS:
        row = fields(declaration[channel], ("event", "warrant", "risk"), "JOINT_RISK_CHANNEL")
        _resolve_index(row["event"], read, budget)
        _resolve_index(row["warrant"], read, budget)
        channels[channel] = _risk(row["risk"], budget)

    rows = declaration["calibration"]
    require(type(rows) is list and bool(rows), "JOINT_RISK_CALIBRATION")
    branches = {}
    for value in rows:
        row = fields(value, (*BRANCH_ROLES, "risk"), "JOINT_RISK_CALIBRATION")
        branch = _resolve_index(row["branch"], read, budget)
        for role in BRANCH_ROLES[1:]:
            _resolve_index(row[role], read, budget)
        require(branch not in branches, "JOINT_RISK_DUPLICATE_BRANCH")
        branches[branch] = _risk(row["risk"], budget)
    channels["calibration"] = _capped_sum(branches.values(), budget)

    maximum = _risk(declaration["maximum_risk"], budget)
    total = _capped_sum(channels.values(), budget)
    require(total <= maximum, "JOINT_RISK_MAXIMUM")
    require(_risk(report["failure_upper"], budget) == total, "JOINT_RISK_FAILURE")
    require(_risk(report["success_lower"], budget) == 1 - total, "JOINT_RISK_SUCCESS")
    return {
        "format": RESULT, "status": "OPEN", "request_sha256": adopted_request_sha256,
        "report_sha256": report_sha256, "declaration": declaration,
        "channel_charges": {name: format_q(risk) for name, risk in channels.items()},
        "ordered_branches": list(branches), "failure_upper": format_q(total), "success_lower": format_q(1 - total),
        "composition": "joint-law-union-bound", "selector_refusal_is_failure": True,
        "formal_intake": FORMAL_INTAKE, "required_theorem": THEOREM,
        "kernel_checked": False, "study_sampling_established": False, "empirical_risk_established": False,
    }, read


def _warrant(row, role, scope, subject, read, budget):
    code = "JOINT_RISK_WARRANT"
    index = row["warrant"]
    raw = read(index["sha256"], index["bytes"])
    warrant = fields(decode(raw, budget.limits),
                     ("format", "role", "scope", "subject", "failure_upper", "proof_evidence"), code)
    require(warrant["format"] == WARRANT and warrant["role"] == role, code)
    limits = budget.limits
    require(canonical(warrant["scope"], limits) == canonical(scope, limits)
            and canonical(warrant["subject"], limits) == canonical(subject, limits), "JOINT_RISK_WARRANT_SCOPE")
    require(_risk(warrant["failure_upper"], budget) <= _risk(row["risk"], budget), "JOINT_RISK_WARRANT_BOUND")
    _resolve_index(warrant["proof_evidence"], read, budget)
    return {"warrant": index, "proof_evidence": warrant["proof_evidence"], "subject": subject,
            "failure_upper": warrant["failure_upper"], "allocated_risk": row["risk"]}


def prepare_joint_risk_proof_input(request_raw, report_raw, *, adopted_request_sha256, originals, budget=None):
    """Match the scoped original warrants to the exact GeoLean interpretation request."""
    budget = budget or Budget()
    prepared, read = _prepare(request_raw, report_raw, adopted_request_sha256, originals, budget)
    declaration = prepared["declaration"]
    scope = declaration["originals"]
    branches = declaration["calibration"]
    direct = {}
    for channel in DIRECT_CHANNELS:
        row = declaration[channel]
        subject = {"event": row["event"]}
        if channel == "selection":
            subject["registered_branches"] = [branch["branch"] for branch in branches]
        direct[channel] = _warrant(row, channel, scope, subject, read, budget)
    calibration = [
        _warrant(row, "calibration", scope, {role: row[role] for role in BRANCH_ROLES if role != "warrant"},
                 read, budget)
        for row in branches
    ]
    return {
        **prepared, "format": PROOF_INPUT,
        "original_request": {"sha256": adopted_request_sha256, "bytes": len(request_raw)},
        "original_report": {"sha256": prepared["report_sha256"], "bytes": len(report_raw)},
        "expected_statement": {
            "theorem": THEOREM,
            "common_scope": scope,
            "failure_upper": prepared["failure_upper"],
            "success_lower": prepared["success_lower"],
            "remaining_premises": [
                "Every role denotes its declared measurable event under the same adopted probability law.",
                "The ordered calibration witnesses give all-times bounds and lawful stopping for their filtrations.",
                "The exact selector has measurable fibers on the registered roster, and abstention is failure.",
            ],
        },
        "warrants": {"direct": direct, "calibration": calibration},
    }
