"""Prepare a language program's adopted original trace and conditional report."""

from collections.abc import Mapping
from fractions import Fraction
from typing import NamedTuple

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.measures import measure_type
from ..numerics.rational import format_q, rational
from .geolean_handoff_common import fields, original_reader, verify_source_index
from .statistical_family_intake import check_dependent_risk_sources

REQUEST = "geolean-statistical-program-request/1"
TRACE = "geolean-statistical-program-trace/1"
REPORT = "geolean-statistical-program-report/1"
RESULT = "scicert-language-statistical-preparation/1"
PREFIX = "LANGUAGE_STATISTICS"
SOURCES = ("program", "candidate", "law", "estimand", "method")
STOPPING = {"fixed": ("original",), "registered": ("filtration", "rule", "time_uniform_warrant")}


class _DrawHistory(NamedTuple):
    last_available: int
    before: str
    after: str | None
    draw: str | None
    every_capture_advanced: bool


def _q(value, budget):
    return budget.fraction(rational(value, min(256, budget.limits.input_integer_bits)))


def _natural(value, code, upper=2**63 - 1):
    require(type(value) is int and 0 <= value <= upper, code)
    return value


def _array(value, budget, code, *, minimum=0):
    require(type(value) is list and minimum <= len(value) <= budget.limits.objects, code)
    budget.tick(len(value))
    return value


def _band(value, budget):
    band = fields(value, ("lower", "upper"), "LANGUAGE_STATISTICS_BAND")
    lower, upper = (_q(band[key], budget) for key in ("lower", "upper"))
    require(lower <= upper, "LANGUAGE_STATISTICS_BAND")
    return lower, upper


def _partitions(value, material, budget):
    keys = ("fitting", "calibration", "held_out")
    partitions = fields(value, keys, "LANGUAGE_STATISTICS_PARTITIONS")
    seen, held_out = set(), set()
    for key in keys:
        rows = _array(partitions[key], budget, "LANGUAGE_STATISTICS_PARTITIONS", minimum=int(key == "held_out"))
        for index in rows:
            pin = material(index)
            require(pin not in seen, "LANGUAGE_STATISTICS_PARTITION_REUSE")
            seen.add(pin)
            if key == "held_out":
                held_out.add(pin)
    return held_out


def _study(value, material, budget):
    code = "LANGUAGE_STATISTICS_DECLARATION"
    declaration = fields(value, ("originals", "partitions", "dependence", "stopping",
                                 "frozen_at", "streams", "slots"), code)
    scope = fields(declaration["originals"], (*SOURCES, "kind", "output_type"), "LANGUAGE_STATISTICS_SCOPE")
    require(scope["kind"] in ("ensemble_mean", "sequential_evaluation"), "LANGUAGE_STATISTICS_SCOPE")
    measure_type(scope["output_type"])
    for role in SOURCES:
        material(scope[role])
    held_out = _partitions(declaration["partitions"], material, budget)
    dependence = fields(declaration["dependence"], ("kind", "warrant"), "LANGUAGE_STATISTICS_DEPENDENCE")
    require(dependence["kind"] in ("joint", "independent"), "LANGUAGE_STATISTICS_DEPENDENCE")
    material(dependence["warrant"])
    independent = dependence["kind"] == "independent"
    stopping = declaration["stopping"]
    require(type(stopping) is dict and type(stopping.get("kind")) is str and stopping["kind"] in STOPPING,
            "LANGUAGE_STATISTICS_STOPPING")
    stop_roles = STOPPING[stopping["kind"]]
    fields(stopping, ("kind", *stop_roles), "LANGUAGE_STATISTICS_STOPPING")
    for role in stop_roles:
        material(stopping[role])
    _natural(declaration["frozen_at"], "LANGUAGE_STATISTICS_FREEZE")

    stream_code = "LANGUAGE_STATISTICS_STREAM"
    streams, origins = {}, {}
    for value in _array(declaration["streams"], budget, stream_code):
        stream = fields(value, ("original", "origin", "generator", "initial_state"), stream_code)
        original, origin, generator, initial = (
            material(stream[role]) for role in ("original", "origin", "generator", "initial_state")
        )
        require(original not in streams and (not independent or origin not in origins), stream_code)
        require(origins.setdefault(origin, (generator, initial)) == (generator, initial),
                "LANGUAGE_STATISTICS_STREAM_ALIAS")
        streams[original] = origin, generator, initial

    slot_code = "LANGUAGE_STATISTICS_SLOT"
    slots = _array(declaration["slots"], budget, slot_code, minimum=1)
    seen, coordinates = set(), set()
    weight_sum = Fraction(0)
    for value in slots:
        slot = fields(value, ("original", "stream", "draw_ordinal", "input", "weight", "fallback"), slot_code)
        original, stream, data = (material(slot[role]) for role in ("original", "stream", "input"))
        require(original not in seen and stream in streams and data in held_out, slot_code)
        seen.add(original)
        ordinal = _natural(slot["draw_ordinal"], slot_code, 2**31 - 1)
        coordinate = stream, ordinal
        require(not independent or coordinate not in coordinates, "LANGUAGE_STATISTICS_INDEPENDENT_DRAW_REUSE")
        coordinates.add(coordinate)
        weight = _q(slot["weight"], budget)
        require(weight >= 0, "LANGUAGE_STATISTICS_WEIGHTS")
        weight_sum = budget.fraction(weight_sum + weight)
        _band(slot["fallback"], budget)
    require(weight_sum == 1, "LANGUAGE_STATISTICS_WEIGHTS")
    return slots, streams


def _capture(value, material, frozen, decision):
    code = "LANGUAGE_STATISTICS_CAPTURE"
    capture = fields(value, ("original", "opened_at", "available_at", "before_state", "after_state", "draw"), code)
    material(capture["original"])
    opening, available = (_natural(capture[key], code) for key in ("opened_at", "available_at"))
    require(frozen < opening <= available <= decision, "LANGUAGE_STATISTICS_CAPTURE_ORDER")
    before = material(capture["before_state"])
    after, draw = (material(capture[key]) if capture[key] is not None else None for key in ("after_state", "draw"))
    return opening, available, before, after, draw


def _record_draw(captures, coordinate, capture):
    origin, ordinal = coordinate
    opened, available, before, after, draw = capture
    prior = captures.get((origin, ordinal - 1))
    if prior is not None:
        require(prior.last_available <= opened and prior.every_capture_advanced and prior.after == before,
                "LANGUAGE_STATISTICS_STATE_CHAIN")
    previous = captures.get(coordinate)
    if previous is None:
        captures[coordinate] = _DrawHistory(available, before, after, draw, after is not None)
        return
    require(before == previous.before and (after is None or previous.after is None or after == previous.after)
            and (draw is None or previous.draw is None or draw == previous.draw), "LANGUAGE_STATISTICS_DRAW_ALIAS")
    captures[coordinate] = _DrawHistory(
        max(previous.last_available, available), before, after or previous.after, draw or previous.draw,
        previous.every_capture_advanced and after is not None,
    )


def _trace(trace, declaration, slots, streams, material, budget):
    code = "LANGUAGE_STATISTICS_TRACE_SCOPE"
    require(canonical(trace["originals"], budget.limits) == canonical(declaration["originals"], budget.limits)
            and trace["stopping"] == declaration["stopping"], code)
    decision = _natural(trace["decision_at"], code)
    frozen = declaration["frozen_at"]
    require(frozen <= decision, "LANGUAGE_STATISTICS_CAPTURE_ORDER")
    attempted = _natural(trace["attempted"], code, 2**31 - 1)
    require(attempted <= len(slots) and (declaration["stopping"]["kind"] != "fixed" or attempted == len(slots)),
            "LANGUAGE_STATISTICS_ATTEMPT_PREFIX")
    rows = _array(trace["rows"], budget, code)
    require(len(rows) == len(slots), code)
    captures, completed, dispositions = {}, set(), []
    previous_opening = frozen
    lower = upper = Fraction(0)
    for position, (value, slot) in enumerate(zip(rows, slots, strict=True)):
        row = fields(value, ("slot", "stream_origin", "generator", "outcome"), code)
        require(canonical(row["slot"], budget.limits) == canonical(slot, budget.limits), code)
        origin, generator, initial = streams[slot["stream"]["sha256"]]
        require(material(row["stream_origin"]) == origin and material(row["generator"]) == generator,
                "LANGUAGE_STATISTICS_TRACE_STREAM")
        outcome = row["outcome"]
        kind = outcome.get("kind") if type(outcome) is dict else None
        require(kind in ("completed", "failed", "pending")
                and (kind == "pending") == (position >= attempted), "LANGUAGE_STATISTICS_ATTEMPT_PREFIX")
        band = slot["fallback"]
        if kind == "pending":
            fields(outcome, ("kind",), "LANGUAGE_STATISTICS_OUTCOME")
        else:
            extra = "band" if kind == "completed" else "reason"
            fields(outcome, ("kind", "capture", extra), "LANGUAGE_STATISTICS_OUTCOME")
            capture = _capture(outcome["capture"], material, frozen, decision)
            opened, _, before, after, draw = capture
            ordinal = slot["draw_ordinal"]
            require(previous_opening <= opened and (ordinal != 0 or before == initial),
                    "LANGUAGE_STATISTICS_CAPTURE_ORDER")
            previous_opening = opened
            _record_draw(captures, (origin, ordinal), capture)
            if kind == "completed":
                require(after is not None and draw is not None, "LANGUAGE_STATISTICS_COMPLETED_CAPTURE")
                completed.add(slot["original"]["sha256"])
                band = outcome["band"]
            else:
                require(outcome["reason"] in ("numerical", "timeout", "unavailable_input"),
                        "LANGUAGE_STATISTICS_FAILURE")
        row_lower, row_upper = _band(band, budget)
        weight = _q(slot["weight"], budget)
        lower = budget.fraction(lower + budget.fraction(weight * row_lower))
        upper = budget.fraction(upper + budget.fraction(weight * row_upper))
        dispositions.append(kind)
    issued = trace["issued_slot"]
    require(issued is None or material(issued) in completed, "LANGUAGE_STATISTICS_ISSUANCE")
    return lower, upper, dispositions


def prepare_original_language_statistics(request_raw, trace_raw, report_raw, *, adopted_request_sha256,
                                         originals, budget=None):
    """Resolve the selected language procedure and compute its full weighted report."""
    budget = budget or Budget()
    limits = budget.limits
    inputs = request_raw, trace_raw, report_raw
    require(all(type(raw) is bytes for raw in inputs) and isinstance(originals, Mapping),
            "LANGUAGE_STATISTICS_ORIGINALS")
    require(sum(map(len, inputs)) <= limits.bytes, "BYTE_LIMIT")
    request_pin, trace_pin, report_pin = map(raw_digest, inputs)
    require(request_pin == adopted_request_sha256, "LANGUAGE_STATISTICS_SELECTION")
    request = fields(decode(request_raw, limits), ("format", "declaration", "trace", "risk"),
                     "LANGUAGE_STATISTICS_REQUEST")
    trace = fields(decode(trace_raw, limits), ("format", "originals", "stopping", "attempted", "decision_at",
                                               "issued_slot", "rows"), "LANGUAGE_STATISTICS_TRACE")
    report = fields(decode(report_raw, limits), ("format", "trace", "band", "retained", "conditional_risk_upper"),
                    "LANGUAGE_STATISTICS_REPORT")
    require((request["format"], trace["format"], report["format"]) == (REQUEST, TRACE, REPORT),
            "LANGUAGE_STATISTICS_FORMAT")
    trace_index = {"bytes": len(trace_raw), "sha256": trace_pin}
    require(canonical(request["trace"], limits) == canonical(trace_index, limits)
            and canonical(report["trace"], limits) == canonical(trace_index, limits), "LANGUAGE_STATISTICS_TRACE_BINDING")
    read = original_reader(originals.__getitem__, frozenset((request_pin, trace_pin, report_pin)), prefix=PREFIX)

    def material(index):
        return verify_source_index(index, read, budget, prefix=PREFIX)

    declaration = request["declaration"]
    slots, streams = _study(declaration, material, budget)
    lower, upper, dispositions = _trace(trace, declaration, slots, streams, material, budget)
    total, events, uses = check_dependent_risk_sources(request["risk"], material, budget)
    require(request["risk"]["law"] == declaration["originals"]["law"], "LANGUAGE_STATISTICS_RISK_LAW")
    require(_band(report["band"], budget) == (lower, upper)
            and type(report["retained"]) is int and report["retained"] == len(slots)
            and _q(report["conditional_risk_upper"], budget) == total, "LANGUAGE_STATISTICS_SUMMARY")
    return {
        "format": RESULT, "status": "OPEN", "request_sha256": request_pin, "trace_sha256": trace_pin,
        "report_sha256": report_pin, "declaration": declaration, "dispositions": dispositions,
        "attempted": trace["attempted"], "retained": len(slots), "issued_slot": trace["issued_slot"],
        "band": {"lower": format_q(lower), "upper": format_q(upper)}, "conditional_risk_upper": format_q(total),
        "risk_events": events, "risk_uses": uses, "formal_intake": "GEOLEAN-IN-W44-LANG01",
        "required_theorems": [
            "GeoLean.Statistics.StatisticalProgramReplay.OriginalCertificate.original_documents",
            "GeoLean.Statistics.StatisticalProgramReplay.OriginalCertificate.conditional_failure",
        ],
        "remaining_premises": [
            "The original typed program, declared target and observed execution describe this same experiment.",
            "The original law, random-state custody, stop, numerical enclosure and failure warrants hold together.",
            "Every charged original event and evidence warrant is valid under the application law.",
        ],
        "kernel_checked": False, "independence_established": False, "coverage_established": False,
    }
