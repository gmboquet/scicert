"""Exact observation support and paired comparison with one physical reading."""

from fractions import Fraction

from scicert.campaign.scientific_provenance import is_pin
from scicert.core.budget import Budget
from scicert.core.errors import require
from scicert.numerics.calibrated_losses import common_offset_mean_bounds
from scicert.numerics.paired_absolute_losses import shared_interval_loss_bounds

from .exact_wire import format_rational, parse_rational
from .scientific_sensor import _contains, response_kernel
from .scientific_support import fields, label, need, time


def _wire(values):
    return [format_rational(value) for value in values]


def _sampling(pieces):
    if len(pieces) == 1 and pieces[0][0] == pieces[0][1]:
        return {"kind": "point"}
    merged = []
    for start, end, mass in pieces:
        if merged:
            left, right, previous_mass = merged[-1]
            if right == start and previous_mass * (end - start) == mass * (right - left):
                merged[-1] = (left, end, previous_mass + mass)
                continue
        merged.append((start, end, mass))
    return {"kind": "mean", "pieces": [{"relative_s": _wire((start, end)), "mass": format_rational(mass)}
                                       for start, end, mass in merged]}


def lower_sampling(node, clock):
    """A declaration describes one observable at each label of an exact clock."""
    need(clock["kind"] in {"point", "interval"}, "OBSERVATION_SAMPLING",
         "observation sampling requires an exact point or interval label support", node)
    return _sampling(response_kernel(node))


def require_model_coverage(port, measured, node, *, conserved_outlet=False):
    """Check unit and clock coverage before a typed projection is lowered."""
    view = measured["support"]
    clock = view["time"]
    need(port is not None and port["unit"] is not None and all(
        port["unit"][key] == measured["unit"][key] for key in ("dimension", "scale")
    ) and port["support"]["frame"] == view["frame"]
         and (conserved_outlet or port["support"]["space"] == view["space"]),
         "OBSERVATION_SAMPLING", ("a conserved outlet must retain the modeled frame and rate unit" if conserved_outlet else
                                  "a temporal kernel needs a typed model value on its original spatial support and unit"), node)
    model_clock = port["support"]["time"]
    need(model_clock["kind"] in {"point", "interval"}
         and (model_clock["clock"], model_clock["epoch"]) == (clock["clock"], clock["epoch"]),
         "OBSERVATION_SAMPLING", "model and measurement must share the exact clock and epoch", node)
    first, last = map(parse_rational, clock["seconds"])
    sampling = measured["sampling"]
    if sampling["kind"] == "point":
        closed = (clock["endpoints"] in {"closed", "left_closed"}, clock["endpoints"] in {"closed", "right_closed"})
    else:
        first += parse_rational(sampling["pieces"][0]["relative_s"][0])
        last += parse_rational(sampling["pieces"][-1]["relative_s"][1])
        closed = (False, False)
    need(_contains(model_clock, first, last, closed), "OBSERVATION_SAMPLING",
         "model time support must cover the temporal kernel at every declared label", node)


def sensor_sampling(instrument):
    return _sampling([(parse_rational(piece["relative_s"][0]), parse_rational(piece["relative_s"][1]),
                       parse_rational(piece["mass"])) for piece in instrument["timing"]["pieces"]])


def native_sampling(width):
    if width is None:
        return {"kind": "point"}
    return _sampling([(Fraction(-width), Fraction(0), Fraction(1))])


def _reference_accuracy(reference, node):
    """Bind additive corrections to the reported reference value on its own support."""
    measurement = reference["measurement"]
    terms = [item for item in reference["uncertainty"] if item["category"] == "measurement"]
    if not terms:
        return {"status": "ABSENT_ACCURACY", "terms_si": None}
    if measurement is None or "sampling" not in measurement:
        return {"status": "OPEN_ACCURACY_SUPPORT", "terms_si": None}
    need(len(terms) <= 64, "OBSERVATION_ACCURACY", "declare at most sixty-four reference error sources", node)
    by_source = {}
    for item in terms:
        unit = item["unit"]
        source = item["source"]
        need(item["support"] == {"kind": "string", "fields": {"value": "measurement"}}
             and unit["dimension"] == measurement["unit"]["dimension"] and source not in by_source,
             "OBSERVATION_ACCURACY", "reference error sources must be distinct and bound the measured quantity on its support", node)
        scale = parse_rational(unit["scale"])
        band = item["bounds"]
        by_source[source] = None if band is None else _wire(parse_rational(value) * scale for value in band)
    status = "OPEN_ACCURACY" if any(band is None for band in by_source.values()) else "DECLARED_ERROR_TERMS"
    return {"status": status, "terms_si": by_source}


def lower_shared_calibration(node, measurement, errors):
    """Select one reference correction with a unit response over a named validity span."""
    spec = fields(node, {"term", "original", "warrant", "response", "validity"})
    name, original, warrant, response = (label(spec[field]) for field in ("term", "original", "warrant", "response"))
    need(is_pin(original) and is_pin(warrant) and original != warrant,
         "OBSERVATION_SHARED_CALIBRATION", "bind distinct calibration and response evidence pins", node)
    need(measurement is not None and "sampling" in measurement and response == "common_additive_offset",
         "OBSERVATION_SHARED_CALIBRATION", "select a common additive correction on typed measured support", node)
    term = [row for row in errors if row["source"] == name and row["category"] == "measurement"]
    need(len(term) == 1, "OBSERVATION_SHARED_CALIBRATION", "select exactly one declared measurement correction", spec["term"])
    clock = measurement["support"]["time"]
    validity = time(spec["validity"])
    need(validity["kind"] == "interval" and (validity["clock"], validity["epoch"]) == (clock["clock"], clock["epoch"]),
         "OBSERVATION_SHARED_CALIBRATION", "the calibration validity must use the measured clock and epoch", spec["validity"])
    return {"term": name, "original": original, "warrant": warrant, "response": response,
            "validity": validity, "adoption": "OPEN_ADOPTION"}


def lower_observation_comparison(observed, reference, node, *, support_status):
    prediction_measurement = observed["measurement"]
    reference_measurement = reference["measurement"]
    predicted_sampling = (prediction_measurement or {}).get("sampling")
    reference_sampling = (reference_measurement or {}).get("sampling")
    status = "OPEN_SUPPORT" if support_status == "OPEN_SUPPORT" else "OPEN_SAMPLING"
    if predicted_sampling is not None and reference_sampling is not None:
        need(predicted_sampling == reference_sampling, "OBSERVATION_SAMPLING",
             "the reference and prediction must observe the same point or normalized time mean", node)
        status = "DECLARED_COMMON_OBSERVABLE" if support_status == "DECLARED_COMMON_SUPPORT" else "OPEN_SUPPORT_ADOPTION"
    result = {"status": status, "predicted_sampling": predicted_sampling, "reference_sampling": reference_sampling,
              "predicted_support": (prediction_measurement or {}).get("support"),
              "reference_support": (reference_measurement or {}).get("support"),
              "reference_accuracy": _reference_accuracy(reference, node), "adoption": "OPEN_ADOPTION"}
    if "shared_calibration" in reference:
        result["shared_calibration"] = reference["shared_calibration"]
    if "source_response" in observed:
        result["source_response_sha256"] = observed["source_response"]["response_sha256"]
    if "outlet_map" in observed:
        result["forecast_support_correspondence"] = {
            "status": "OPEN_FORECAST_TIME_ADOPTION", "identity": observed["outlet_map"]["identity"],
        }
    if "instrument" in observed:
        instrument = observed["instrument"]
        result["metrology"] = {key: instrument[key] for key in ("calibration_validity", "status", "calibration", "standards",
                                                              "shared_error_si", "instrument_si", "timing")}
        result["metrology"]["instrument"] = instrument["identity"]
    return result


def _band(value):
    return type(value) is tuple and len(value) == 2 and all(type(term) is Fraction for term in value) and value[0] <= value[1]


def compare_same_reading(reading, old_prediction, new_prediction):
    """Enclose conditional discrepancies and improvement with one shared reading."""
    require(all(_band(band) for band in (reading, old_prediction, new_prediction)),
            "SCI_RSI_OBSERVATION_COMPARISON_BAND")

    def residual(prediction):
        return prediction[0] - reading[1], prediction[1] - reading[0]

    def absolute(residual_band):
        low, high = residual_band
        return _wire((max(Fraction(0), low, -high), max(abs(low), abs(high))))

    old_residual = residual(old_prediction)
    new_residual = residual(new_prediction)

    return {"reading_bounds_si": _wire(reading), "old_residual_si": _wire(old_residual),
            "new_residual_si": _wire(new_residual), "old_absolute_error_si": absolute(old_residual),
            "new_absolute_error_si": absolute(new_residual),
            "old_minus_new_absolute_loss_si": _wire(shared_interval_loss_bounds(reading, [(old_prediction, new_prediction, 1)])),
            "dependence": "SAME_PHYSICAL_READING"}


def compare_reported_bands(contract, reported, old_prediction, new_prediction):
    """Condition on additive reference corrections. A missing accuracy budget is open."""
    result = {"status": "OPEN_OBSERVABLE", "reference_accuracy": contract["reference_accuracy"], "adoption": contract["adoption"]}
    if "metrology" in contract:
        result["metrology"] = contract["metrology"]
    if contract["status"] != "DECLARED_COMMON_OBSERVABLE":
        return result
    if reported is None:
        return {**result, "status": "ABSENT_READING"}
    if old_prediction is None or new_prediction is None:
        return {**result, "status": "OPEN_PREDICTION"}
    require(_band(reported), "SCI_RSI_OBSERVATION_COMPARISON_BAND")
    if result["reference_accuracy"]["status"] != "DECLARED_ERROR_TERMS":
        return {**result, "status": result["reference_accuracy"]["status"]}
    terms = result["reference_accuracy"]["terms_si"].values()
    reading = tuple(value + sum(parse_rational(term[side]) for term in terms) for side, value in enumerate(reported))
    return {**result, "status": "CONDITIONAL_PAIRED_COMPARISON",
            **compare_same_reading(reading, old_prediction, new_prediction)}


def compare_shared_calibration(contract, rows, *, budget=None):
    """Condition a full-panel mean improvement on one common additive reading correction.

    This arithmetic does not adopt the response model. Each row carries a
    reported band and two forecast bands on the reading's original support.
    """
    result = {"status": "OPEN_OBSERVABLE", "dependence": "ONE_COMMON_CALIBRATION_OFFSET",
              "label_count": len(rows), "validation_established": False}
    if contract["status"] != "DECLARED_COMMON_OBSERVABLE":
        return result
    if any(reported is None for reported, _, _ in rows):
        return {**result, "status": "ABSENT_READING"}
    if any(old is None or new is None for _, old, new in rows):
        return {**result, "status": "OPEN_PREDICTION"}
    accuracy = contract["reference_accuracy"]
    if accuracy["status"] != "DECLARED_ERROR_TERMS":
        return {**result, "status": accuracy["status"]}
    require(bool(rows) and all(_band(band) for row in rows for band in row), "SCI_RSI_OBSERVATION_COMPARISON_BAND")
    work = budget or Budget()
    chosen = contract["shared_calibration"]["term"]
    bands = {name: tuple(map(parse_rational, band)) for name, band in accuracy["terms_si"].items()}
    common = bands[chosen]
    local = tuple(sum((band[side] for name, band in bands.items() if name != chosen), Fraction(0)) for side in (0, 1))
    adjusted = [(tuple(work.fraction(reported[side] + local[side]) for side in (0, 1)), old, new)
                for reported, old, new in rows]
    variable = any(base[0] != base[1] for base, _, _ in adjusted)
    if variable:
        lower, upper = common_offset_mean_bounds(common, adjusted, budget=work)
    else:
        # The point-reference kernel is cheaper for long, fully resolved series.
        weight = Fraction(1, len(rows))
        shifted = [(tuple(work.fraction(x - base[0]) for x in old),
                    tuple(work.fraction(x - base[0]) for x in new), weight)
                   for base, old, new in adjusted]
        lower, upper = shared_interval_loss_bounds(common, shifted, budget=work)
    require(lower <= upper, "SCI_RSI_OBSERVATION_JOINT_BOUND")
    disposition = ("POSITIVE_IMPROVEMENT" if lower > 0 else "NEGATIVE_IMPROVEMENT" if upper < 0 else
                   "EXACT_TIE" if lower == upper == 0 else "UNRESOLVED")
    return {**result, "status": "CONDITIONAL_JOINT_COMPARISON", "shared_term": chosen,
            "old_minus_new_mean_absolute_loss_si": _wire((lower, upper)), "paired_disposition": disposition,
            "nonshared_enclosure": "EXACT_SHARED_OFFSET_LOCAL_BOX" if variable else "EXACT_SHARED_OFFSET_ENVELOPE",
            "positive_improvement_for_all_admitted_offsets": lower > 0}
