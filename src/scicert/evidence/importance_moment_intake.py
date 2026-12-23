"""Prepare original moment-based rare-event evidence for the selected proposal law."""

from collections.abc import Mapping
from fractions import Fraction

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q, rational
from .adaptive_risk_use import prepare_original_adaptive_risk
from .geolean_handoff_common import fields, original_reader, verify_source_index


REQUEST = "geolean-importance-moment-request/1"
RISK_REPORT = "geolean-importance-moment-risk/1"
OBSERVED_REPORT = "geolean-importance-moment-observed/1"
RESULT = "scicert-importance-moment-preparation/1"
RISK_THEOREM = "GeoLean.Statistics.ImportanceMomentSource.OriginalCertificate.conditional_coverage"
OBSERVED_THEOREM = "GeoLean.Statistics.ImportanceMomentSource.ObservedCertificate.realized_interval"
TICKET_THEOREM = "GeoLean.Statistics.AdaptiveRiskUse.ImportanceWarrant.bound"
MATERIAL_ROLES = ("target_law", "proposal_law", "event", "density", "moment", "enclosure")


def _index(value, read, budget):
    return verify_source_index(value, read, budget, prefix="IMPORTANCE_MOMENT")


def _q(value, budget):
    return budget.fraction(rational(value, min(256, budget.limits.input_integer_bits)))


def _observed(report, count, radius, read, budget):
    draws = report["draws"]
    require(type(draws) is list and len(draws) == count, "IMPORTANCE_MOMENT_DRAW_ROSTER")
    seen = set()
    lower_sum = upper_sum = Fraction(0)
    for ordinal, value in enumerate(draws):
        draw = fields(value, ("ordinal", "original", "lower", "upper"), "IMPORTANCE_MOMENT_DRAW")
        require(type(draw["ordinal"]) is int and draw["ordinal"] == ordinal, "IMPORTANCE_MOMENT_DRAW_ORDER")
        source = _index(draw["original"], read, budget)
        require(source not in seen, "IMPORTANCE_MOMENT_DUPLICATE_DRAW")
        seen.add(source)
        lower, upper = (_q(draw[key], budget) for key in ("lower", "upper"))
        require(lower <= upper, "IMPORTANCE_MOMENT_DRAW_BOUNDS")
        lower_sum = budget.fraction(lower_sum + lower)
        upper_sum = budget.fraction(upper_sum + upper)
    lower = max(Fraction(0), budget.fraction(lower_sum / count - radius))
    upper = min(Fraction(1), budget.fraction(upper_sum / count + radius))
    expected = "empty" if lower > upper else {"lower": format_q(lower), "upper": format_q(upper)}
    require(report["interval"] == expected, "IMPORTANCE_MOMENT_INTERVAL")
    return {"profile": "observed-interval", "interval": expected, "draws": draws, "required_theorem": OBSERVED_THEOREM}


def prepare_original_importance_moment(request_raw, report_raw, *, adopted_request_sha256, originals, budget=None):
    """Bind density, moment and numerical-enclosure originals and recompute the selected report."""
    budget = budget or Budget()
    limits = budget.limits
    require(type(request_raw) is bytes and type(report_raw) is bytes, "IMPORTANCE_MOMENT_BYTES")
    require(len(request_raw) + len(report_raw) <= limits.bytes, "BYTE_LIMIT")
    require(isinstance(originals, Mapping), "IMPORTANCE_MOMENT_ORIGINALS")
    request_pin, report_pin = raw_digest(request_raw), raw_digest(report_raw)
    require(request_pin == adopted_request_sha256, "IMPORTANCE_MOMENT_SELECTION")
    request = fields(decode(request_raw, limits), ("format", "declaration"), "IMPORTANCE_MOMENT_REQUEST")
    require(request["format"] == REQUEST, "IMPORTANCE_MOMENT_FORMAT")
    declaration = fields(request["declaration"], ("scope", "count", "second_moment", "radius", "maximum_risk"),
                         "IMPORTANCE_MOMENT_DECLARATION")
    report = decode(report_raw, limits)
    require(type(report) is dict and report.get("format") in (RISK_REPORT, OBSERVED_REPORT), "IMPORTANCE_MOMENT_FORMAT")
    observation = report["format"] == OBSERVED_REPORT
    shape = ("draws", "interval") if observation else ("failure_upper",)
    fields(report, ("format", "declaration", *shape), "IMPORTANCE_MOMENT_REPORT")
    require(canonical(report["declaration"], limits) == canonical(declaration, limits), "IMPORTANCE_MOMENT_SCOPE")
    read = original_reader(originals.__getitem__, frozenset((request_pin, report_pin)), prefix="IMPORTANCE_MOMENT")
    scope = fields(declaration["scope"], MATERIAL_ROLES, "IMPORTANCE_MOMENT_SCOPE")
    for role in MATERIAL_ROLES:
        _index(scope[role], read, budget)

    count = declaration["count"]
    moment, radius, maximum = (_q(declaration[key], budget) for key in ("second_moment", "radius", "maximum_risk"))
    require(type(count) is int and 0 < count <= 65535 and moment >= 0 and radius > 0 and 0 <= maximum <= 1,
            "IMPORTANCE_MOMENT_PARAMETERS")
    denominator = budget.fraction(count * budget.fraction(radius * radius))
    bound = budget.fraction(moment / denominator)
    require(bound <= maximum, "IMPORTANCE_MOMENT_MAXIMUM")
    if observation:
        result = _observed(report, count, radius, read, budget)
    else:
        require(_q(report["failure_upper"], budget) == bound, "IMPORTANCE_MOMENT_FAILURE")
        result = {"profile": "conditional-risk", "failure_upper": format_q(bound), "required_theorem": RISK_THEOREM}
    return {
        "format": RESULT, "status": "OPEN", "request_sha256": request_pin, "report_sha256": report_pin,
        "declaration": declaration, **result, "formal_intake": "GEOLEAN-IN-W44-A01",
        "remaining_premises": ["Event-local target support and density correspondence under the proposal",
                               "Square integrability and the adopted second moment under the proposal",
                               "Joint proposal-product sampling and the original per-draw numerical enclosure"],
        "kernel_checked": False, "realized_target_membership_established": False,
        "actual_proposal_sampling_established": False,
    }


def bind_adaptive_importance_warrants(adaptive_request_raw, adaptive_report_raw, *, adopted_request_sha256,
                                       importance_request_pins, originals, budget=None):
    """Link each importance arithmetic warrant to its charged original adaptive event."""
    budget = budget or Budget()
    adaptive = prepare_original_adaptive_risk(
        adaptive_request_raw, adaptive_report_raw, adopted_request_sha256=adopted_request_sha256,
        originals=originals, budget=budget,
    )
    tickets = [row for row in adaptive["declaration"]["tickets"] if row["method"]["kind"] == "importance"]
    require(isinstance(importance_request_pins, Mapping)
            and importance_request_pins.keys() == {row["event"]["sha256"] for row in tickets},
            "IMPORTANCE_MOMENT_TICKET_ROSTER")
    read = original_reader(originals.__getitem__, frozenset(), prefix="IMPORTANCE_MOMENT")
    matched = []
    for ticket in tickets:
        event = ticket["event"]["sha256"]
        request_pin = importance_request_pins[event]
        request = read(request_pin, budget.limits.bytes)
        warrant = read(ticket["warrant"]["sha256"], ticket["warrant"]["bytes"])
        moment = prepare_original_importance_moment(request, warrant, adopted_request_sha256=request_pin,
                                                     originals=originals, budget=budget)
        require(moment["profile"] == "conditional-risk", "IMPORTANCE_MOMENT_TICKET_PROFILE")
        selection = moment["declaration"]
        scope = selection["scope"]
        expected = {"kind": "importance", "count": selection["count"],
                    "target_law": scope["target_law"], "proposal_law": scope["proposal_law"],
                    "target_event": scope["event"], "density_support": scope["density"],
                    "second_moment": scope["moment"], "enclosure": scope["enclosure"]}
        require(ticket["method"] == expected, "IMPORTANCE_MOMENT_TICKET_SCOPE")
        require(_q(moment["failure_upper"], budget) <= _q(ticket["risk"], budget), "IMPORTANCE_MOMENT_TICKET_BOUND")
        matched.append({"event": ticket["event"], "warrant": ticket["warrant"], "request_sha256": request_pin,
                        "failure_upper": moment["failure_upper"], "charged_risk": ticket["risk"],
                        "required_theorem": TICKET_THEOREM,
                        "remaining_premise": "The two failure events agree under the registered transport of the common law to proposal draws."})
    return {**adaptive, "importance_warrants": matched}
