"""Bind original protected-data roles, risk tickets and ordered adaptive attempts."""

from collections.abc import Mapping
from fractions import Fraction

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q, rational
from .geolean_handoff_common import fields, original_reader, verify_source_index


REQUEST = "geolean-adaptive-risk-use-request/1"
REPORT = "geolean-adaptive-risk-use-report/1"
PROOF_INPUT = "scicert-adaptive-risk-use-preparation/1"
EVALUATION_PROTOCOL = "scicert-ordered-adaptive-evaluation-protocol/1"
EVALUATION_OUTCOME = "scicert-ordered-adaptive-evaluation-outcome/1"
EVALUATION = "scicert-ordered-adaptive-evaluation-preparation/1"
INTAKE = "GEOLEAN-IN-W44-A03"
THEOREM = "GeoLean.Statistics.AdaptiveRiskUseSource.OriginalCertificate.conditional_issued_failure"
METHOD_ROLES = {
    "fixed": ("protocol",),
    "registered_stop": ("filtration", "stop_rule"),
    "importance": ("target_law", "proposal_law", "target_event", "density_support", "second_moment", "enclosure"),
}
STATUSES = ("completed", "failed", "withheld")


def _index(value, read, budget):
    return verify_source_index(value, read, budget, prefix="ADAPTIVE_USE")


def _identities(rows, read, budget, code):
    require(type(rows) is list, code)
    keys = [_index(row, read, budget) for row in rows]
    require(len(set(keys)) == len(keys), code)
    return set(keys)


def _method(value, read, budget):
    code = "ADAPTIVE_USE_METHOD"
    require(type(value) is dict and type(value.get("kind")) is str and value["kind"] in METHOD_ROLES, code)
    kind = value["kind"]
    roles = METHOD_ROLES[kind]
    if kind == "registered_stop":
        fields(value, ("kind", *roles), "ADAPTIVE_USE_FILTRATION")
        count = None
    else:
        fields(value, ("kind", "count", *roles), code)
        count = value["count"]
        require(type(count) is int and 0 <= count <= 2147483647, code)
    for role in roles:
        _index(value[role], read, budget)
    return count


def _risk(value, budget):
    risk = budget.fraction(rational(value, min(256, budget.limits.input_integer_bits)))
    require(0 <= risk <= 1, "ADAPTIVE_USE_RISK")
    return risk


def _tickets(rows, read, budget):
    require(type(rows) is list and bool(rows), "ADAPTIVE_USE_TICKETS")
    tickets = {}
    total = Fraction(0)
    for value in rows:
        ticket = fields(value, ("event", "warrant", "risk", "method"), "ADAPTIVE_USE_TICKET")
        event = _index(ticket["event"], read, budget)
        require(event not in tickets, "ADAPTIVE_USE_DUPLICATE_TICKET")
        _index(ticket["warrant"], read, budget)
        count = _method(ticket["method"], read, budget)
        tickets[event] = (ticket, count)
        total = budget.fraction(total + _risk(ticket["risk"], budget))
    return tickets, total


def _ordered_uses(rows, tickets, protected, read, budget):
    require(type(rows) is list and bool(rows), "ADAPTIVE_USE_ROSTER")
    attempts = {}
    used_events = set()
    for value in rows:
        use = fields(value, ("attempt", "inputs", "event", "warrant", "method"), "ADAPTIVE_USE_ATTEMPT")
        attempt = _index(use["attempt"], read, budget)
        require(attempt not in attempts, "ADAPTIVE_USE_DUPLICATE_ATTEMPT")
        inputs = _identities(use["inputs"], read, budget, "ADAPTIVE_USE_INPUTS")
        require(bool(inputs) and inputs <= protected, "ADAPTIVE_USE_PROTECTED_INPUTS")
        event = _index(use["event"], read, budget)
        require(event in tickets, "ADAPTIVE_USE_TICKET")
        ticket, count = tickets[event]
        require(use["event"] == ticket["event"] and use["warrant"] == ticket["warrant"]
                and canonical(use["method"], budget.limits) == canonical(ticket["method"], budget.limits),
                "ADAPTIVE_USE_TICKET_SCOPE")
        require(count is None or count == len(inputs), "ADAPTIVE_USE_COUNT")
        attempts[attempt] = use
        used_events.add(event)
    require(used_events == tickets.keys(), "ADAPTIVE_USE_TICKET_ROSTER")
    return attempts


def _receipts(rows, attempts, issued, read, budget):
    require(type(rows) is list and len(rows) == len(attempts), "ADAPTIVE_USE_RECEIPT_ROSTER")
    completed = set()
    for value, (key, use) in zip(rows, attempts.items(), strict=True):
        receipt = fields(value, ("attempt", "outcome_original", "status"), "ADAPTIVE_USE_RECEIPT")
        require(receipt["attempt"] == use["attempt"], "ADAPTIVE_USE_RECEIPT_ROSTER")
        _index(receipt["outcome_original"], read, budget)
        require(receipt["status"] in STATUSES, "ADAPTIVE_USE_RECEIPT_STATUS")
        if receipt["status"] == "completed":
            completed.add(key)
    if issued is not None:
        require(_index(issued, read, budget) in completed, "ADAPTIVE_USE_ISSUANCE")


def prepare_original_adaptive_risk(request_raw, report_raw, *, adopted_request_sha256, originals, budget=None):
    """Prepare the same-law unique-event risk statement and retain every registered receipt."""
    budget = budget or Budget()
    prepared, _ = _prepare(request_raw, report_raw, adopted_request_sha256, originals, budget)
    return prepared


def _prepare(request_raw, report_raw, adopted_request_sha256, originals, budget):
    limits = budget.limits
    require(type(request_raw) is bytes and type(report_raw) is bytes, "ADAPTIVE_USE_BYTES")
    require(len(request_raw) + len(report_raw) <= limits.bytes, "BYTE_LIMIT")
    require(isinstance(originals, Mapping), "ADAPTIVE_USE_ORIGINALS")
    request_pin, report_pin = raw_digest(request_raw), raw_digest(report_raw)
    require(request_pin == adopted_request_sha256, "ADAPTIVE_USE_SELECTION")
    request = fields(decode(request_raw, limits), ("format", "declaration"), "ADAPTIVE_USE_REQUEST")
    report = fields(decode(report_raw, limits), ("format", "declaration", "failure_upper", "attempts", "issued"),
                    "ADAPTIVE_USE_REPORT")
    require(request["format"] == REQUEST and report["format"] == REPORT, "ADAPTIVE_USE_FORMAT")
    selected = fields(request["declaration"], ("law", "protocol", "roles", "uses", "tickets", "maximum_risk"),
                      "ADAPTIVE_USE_DECLARATION")
    require(canonical(report["declaration"], limits) == canonical(selected, limits), "ADAPTIVE_USE_SCOPE")
    read = original_reader(originals.__getitem__, frozenset((request_pin, report_pin)), prefix="ADAPTIVE_USE")
    _index(selected["law"], read, budget)
    _index(selected["protocol"], read, budget)
    roles = fields(selected["roles"], ("development", "protected_inputs"), "ADAPTIVE_USE_PARTITION")
    development = _identities(roles["development"], read, budget, "ADAPTIVE_USE_PARTITION")
    protected = _identities(roles["protected_inputs"], read, budget, "ADAPTIVE_USE_PARTITION")
    require(bool(protected) and development.isdisjoint(protected), "ADAPTIVE_USE_PARTITION")

    tickets, charged = _tickets(selected["tickets"], read, budget)
    attempts = _ordered_uses(selected["uses"], tickets, protected, read, budget)
    require(charged <= _risk(selected["maximum_risk"], budget), "ADAPTIVE_USE_MAXIMUM")
    require(_risk(report["failure_upper"], budget) == charged, "ADAPTIVE_USE_FAILURE")
    _receipts(report["attempts"], attempts, report["issued"], read, budget)
    return {
        "format": PROOF_INPUT, "status": "OPEN", "request_sha256": request_pin, "report_sha256": report_pin,
        "declaration": selected, "charged_events": list(tickets), "failure_upper": format_q(charged),
        "attempts": report["attempts"], "issued": report["issued"], "formal_intake": INTAKE,
        "expected_statement": {"theorem": THEOREM, "event": "issued-and-failed", "law": selected["law"],
                               "failure_upper": format_q(charged)},
        "kernel_checked": False, "actual_study_sampling_established": False,
    }, read


def _document(index, read, budget):
    return decode(read(index["sha256"], index["bytes"]), budget.limits)


def _observed_use(use, receipt, read, budget):
    code = "ADAPTIVE_EVALUATION_OUTCOME"
    record = fields(_document(receipt["outcome_original"], read, budget), (
        "format", "attempt", "observed_inputs", "event", "method", "status", "stop_trace", "result",
    ), code)
    limits = budget.limits
    require(record["format"] == EVALUATION_OUTCOME and record["status"] == receipt["status"]
            and all(canonical(record[key], limits) == canonical(use[key], limits)
                    for key in ("attempt", "event", "method")), code)
    inputs = record["observed_inputs"]
    require(type(inputs) is list and canonical(inputs, limits) == canonical(use["inputs"][:len(inputs)], limits),
            "ADAPTIVE_EVALUATION_OBSERVED_INPUTS")
    completed = record["status"] == "completed"
    stopped = use["method"]["kind"] == "registered_stop"
    if completed:
        require(bool(inputs) and (stopped or len(inputs) == len(use["inputs"])), "ADAPTIVE_EVALUATION_OBSERVED_INPUTS")
        _index(record["result"], read, budget)
    else:
        require(record["result"] is None, "ADAPTIVE_EVALUATION_RESULT")
    trace = record["stop_trace"]
    require((stopped or trace is None) and (not (stopped and completed) or trace is not None),
            "ADAPTIVE_EVALUATION_STOP_TRACE")
    if trace is not None:
        _index(trace, read, budget)
    return {"attempt": use["attempt"], "outcome_original": receipt["outcome_original"], "status": record["status"],
            "observed_inputs": inputs, "stop_trace": trace, "result": record["result"]}


def prepare_ordered_adaptive_evaluation(request_raw, report_raw, *, adopted_request_sha256, originals, budget=None):
    """Bind executed attempt records and recompute issuance for the frozen ordered selector."""
    budget = budget or Budget()
    prepared, read = _prepare(request_raw, report_raw, adopted_request_sha256, originals, budget)
    selected = prepared["declaration"]
    code = "ADAPTIVE_EVALUATION_PROTOCOL"
    protocol = fields(_document(selected["protocol"], read, budget),
                      ("format", "law", "protected_inputs", "ordered_attempts", "selector", "maximum_risk"), code)
    selector = protocol["selector"]
    require(protocol["format"] == EVALUATION_PROTOCOL and selector in ("first-completed", "decline"), code)
    expected = {"law": selected["law"], "protected_inputs": selected["roles"]["protected_inputs"],
                "ordered_attempts": [use["attempt"] for use in selected["uses"]], "maximum_risk": selected["maximum_risk"]}
    require(all(canonical(protocol[key], budget.limits) == canonical(value, budget.limits)
                for key, value in expected.items()), code)
    observed = [_observed_use(use, receipt, read, budget)
                for use, receipt in zip(selected["uses"], prepared["attempts"], strict=True)]
    issued = None
    if selector == "first-completed":
        issued = next((row["attempt"] for row in observed if row["status"] == "completed"), None)
    require(prepared["issued"] == issued, "ADAPTIVE_EVALUATION_SELECTOR")
    return {**prepared, "format": EVALUATION, "selector": selector, "observed_attempts": observed}
