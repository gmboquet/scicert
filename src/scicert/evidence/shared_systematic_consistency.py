"""Check shared-systematic intersections on an adopted roster of original worlds."""

from collections.abc import Mapping

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q, rational
from .geolean_handoff_common import LIMITS, fields, original_reader, verify_source_index
from .workload_measurement import _digest

REQUEST = "geolean-shared-systematic-consistency/1"
REPORT = "geolean-shared-systematic-consistency-result/1"
PROFILE = "shared-systematic-consistency/v1"
_PREFIX = "SHARED_SYSTEMATIC"
_SCOPE = ("world", "group", "unit")


def _q(value, budget):
    return budget.fraction(rational(value, min(256, budget.limits.input_integer_bits)))


def _same(first, second, budget):
    return canonical(first, budget.limits) == canonical(second, budget.limits)


def _items(value, budget, code):
    require(type(value) is list and 0 < len(value) <= budget.limits.objects, code)
    budget.tick(len(value))
    return value


def _index(reference, budget):
    code = _PREFIX + "_SOURCE_INDEX"
    fields(reference, ("sha256", "bytes"), code)
    require(_digest(reference["sha256"]) and type(reference["bytes"]) is int
            and 0 < reference["bytes"] <= budget.limits.bytes, code)
    return reference["sha256"]


def _band(value, budget):
    code = _PREFIX + "_BAND"
    fields(value, ("lower", "upper"), code)
    lower, upper = _q(value["lower"], budget), _q(value["upper"], budget)
    require(lower <= upper, code)
    return lower, upper


def _observed_band(row, scope, calibration, document, budget):
    code = _PREFIX + "_READING"
    prediction = fields(document(row["prediction"]), ("format", "scope", "value"), code)
    reading = fields(document(row["observation"]),
                     ("format", "scope", "calibration", "prediction", "measured", "residual"), code)
    require(prediction["format"] == "geolean-systematic-prediction/1"
            and reading["format"] == "geolean-systematic-reading/1"
            and _same(prediction["scope"], scope, budget) and _same(reading["scope"], scope, budget)
            and _same(reading["calibration"], calibration, budget)
            and _same(reading["prediction"], row["prediction"], budget), code)
    model = _q(prediction["value"], budget)
    measured_lower, measured_upper = _band(reading["measured"], budget)
    residual_lower, residual_upper = _band(reading["residual"], budget)
    return budget.fraction(measured_lower - model - residual_upper), budget.fraction(
        measured_upper - model - residual_lower
    )


def _world(registration, originals, document, material, budget):
    code = _PREFIX + "_WORLD"
    fields(registration, ("scope", "calibration", "bias", "readings"), code)
    scope = fields(registration["scope"], _SCOPE, code)
    calibration = registration["calibration"]
    anchor = [_index(ref, budget) for ref in (*scope.values(), calibration)]
    require(len(set(anchor)) == len(anchor), code)
    lower, upper = _band(registration["bias"], budget)
    readings = _items(registration["readings"], budget, code)
    selected = set()
    for row in readings:
        fields(row, ("prediction", "observation"), code)
        _index(row["prediction"], budget)
        observation = _index(row["observation"], budget)
        require(observation not in selected, code)
        selected.add(observation)

    world = scope["world"]
    if world["sha256"] not in originals:
        return {"world": world, "bounds": None,
                "missing": [row["observation"] for row in readings], "outcome": "open"}
    for ref in scope.values():
        material(ref)
    expected_calibration = {
        "format": "geolean-systematic-calibration/1", "group": scope["group"],
        "unit": scope["unit"], "bias": registration["bias"],
    }
    require(_same(document(calibration), expected_calibration, budget), _PREFIX + "_CALIBRATION")
    lower_source = upper_source = calibration
    missing = []
    for row in readings:
        refs = (row["prediction"], row["observation"])
        present = [ref for ref in refs if ref["sha256"] in originals]
        if len(present) != 2:
            for ref in present:
                material(ref)
            missing.append(row["observation"])
            continue
        row_lower, row_upper = _observed_band(row, scope, calibration, document, budget)
        if lower < row_lower:
            lower, lower_source = row_lower, row["observation"]
        if row_upper < upper:
            upper, upper_source = row_upper, row["observation"]
    if upper < lower:
        outcome = "contradictory"
    else:
        outcome = "open" if missing else "conditional-compatible"
    return {
        "world": world, "missing": missing, "outcome": outcome,
        "bounds": {"band": {"lower": format_q(lower), "upper": format_q(upper)},
                   "lower_source": lower_source, "upper_source": upper_source},
    }


def prepare_original_shared_systematic(request_raw, report_raw, *, adopted_request_sha256, originals,
                                       restricted=(), budget=None):
    """Reconstruct every registered world and retain unavailable evidence explicitly."""
    budget = budget or Budget(LIMITS)
    limits = budget.limits
    code = _PREFIX + "_REQUEST"
    require(type(request_raw) is bytes and type(report_raw) is bytes and isinstance(originals, Mapping), code)
    require(len(request_raw) + len(report_raw) <= limits.bytes, "BYTE_LIMIT")
    request_pin, report_pin = raw_digest(request_raw), raw_digest(report_raw)
    require(request_pin == adopted_request_sha256, _PREFIX + "_REQUEST_IDENTITY")
    blocked = frozenset(restricted)
    require(not blocked.intersection((request_pin, report_pin)), _PREFIX + "_RESTRICTED")
    read = original_reader(originals.__getitem__, blocked | {request_pin, report_pin}, prefix=_PREFIX)

    def material(reference):
        return verify_source_index(reference, read, budget, prefix=_PREFIX)

    def document(reference):
        return decode(read(material(reference), limits.bytes), limits)

    request = fields(decode(request_raw, limits), ("format", "worlds"), code)
    require(request["format"] == REQUEST, code)
    registrations = _items(request["worlds"], budget, _PREFIX + "_ROSTER")
    worlds = [_world(row, originals, document, material, budget) for row in registrations]
    require(len({row["world"]["sha256"] for row in worlds}) == len(worlds), _PREFIX + "_ROSTER")
    outcomes = {row["outcome"] for row in worlds}
    if "contradictory" in outcomes:
        decision = "contradictory"
    elif outcomes == {"conditional-compatible"}:
        decision = "conditional-compatible"
    else:
        decision = "open"
    expected = {
        "format": REPORT, "request": {"sha256": request_pin, "bytes": len(request_raw)},
        "worlds": worlds, "decision": decision,
    }
    require(_same(decode(report_raw, limits), expected, budget), _PREFIX + "_REPORT")
    return {
        "format": "scicert-shared-systematic-preparation/1",
        "status": "REJECTED" if decision == "contradictory" else "OPEN",
        "request_sha256": request_pin, "report_sha256": report_pin,
        "outcome": expected, "native_kernel_checked": False, "empirical_qualification_established": False,
    }
