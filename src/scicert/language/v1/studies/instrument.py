"""Exact scalar sensor calibration and deterministic error bounds in SI units."""

from bisect import bisect_right
from fractions import Fraction

from ..ast import LanguageError
from ..physical_source import _record, _text
from ..types import unit_info


_AFFINE = {"zero", "span", "reference_zero", "reference_span"}
_CURVE = {"curve", "interpolation_error"}
_KNOT = {"raw", "reference", "uncertainty"}
_COMMON = {"minimum", "maximum", "resolution", "accuracy", "drift_rate", "calibrated_at", "valid_until"}
_OPTIONAL = {"relative_accuracy", "full_scale_accuracy", "raw_unit"}
_RAW = {"minimum", "maximum", "resolution", "zero", "span"}
_TIME = unit_info("s")[0]
_ZERO = Fraction(0)
_MAX_KNOTS = 64


def parse_calibration(record, dimension, number, raw_dimension=None):
    """Separate raw-channel quantities from the physical output of a transducer."""
    if raw_dimension is None:
        raw_dimension = dimension
    params = {}
    if "raw_unit" in record:
        node = record["raw_unit"]
        params["raw_unit"] = _text(node)
        try:
            expected = unit_info(params["raw_unit"])[0]
        except LanguageError as error:
            raise LanguageError(error.code, error.message, node.span) from error
        if raw_dimension != expected:
            raise LanguageError("STUDY_CALIBRATION", "Reading has the wrong raw sensor dimension", node.span)
    elif raw_dimension != dimension:
        raise ValueError("Specify raw_unit when the raw channel and the target have different dimensions")

    accepted = _COMMON | _OPTIONAL | (_CURVE if "curve" in record else _AFFINE)
    for field, node in record.items():
        if field not in accepted:
            raise LanguageError("STUDY_CALIBRATION", f"Unexpected calibration field {field}", node.span)
        if field == "raw_unit":
            continue
        if field == "curve":
            if node.kind != "array" or not 2 <= len(node["items"]) <= _MAX_KNOTS:
                raise LanguageError("STUDY_CALIBRATION", "Use 2 to 64 calibration points", node.span)
            points = []
            for point in node["items"]:
                fields = _record(point)
                if fields.keys() != _KNOT:
                    raise LanguageError("STUDY_CALIBRATION",
                                        "Each point needs raw, reference and uncertainty", point.span)
                points.append({k: number(v, raw_dimension if k == "raw" else dimension)
                               for k, v in fields.items()})
            params[field] = points
            continue
        if field in _RAW:
            expected = raw_dimension
        elif field in {"calibrated_at", "valid_until"}:
            expected = _TIME
        elif field == "drift_rate":
            expected = tuple(a - b for a, b in zip(dimension, _TIME))
        elif field in {"relative_accuracy", "full_scale_accuracy"}:
            expected = (0,) * len(_TIME)
        else:
            expected = dimension
        params[field] = number(node, expected)
    return params


def _exact(x):
    if type(x) is not Fraction:
        raise ValueError("Sensor quantities, readings and times must be exact fractions")
    if max(x.numerator.bit_length(), x.denominator.bit_length()) > 4096:
        raise ValueError("Sensor arithmetic exceeds the 4096-bit exact rational limit")
    return x


def _points(spec):
    if "curve" not in spec:
        lo, hi = spec["zero"], spec["span"]
        a, b = spec["reference_zero"], spec["reference_span"]
        if lo >= hi or a >= b:
            raise ValueError("Raw and reference calibration points must be strictly increasing")
        return [(lo, a, _ZERO), (hi, b, _ZERO)]

    points = spec["curve"]
    if type(points) is not list or not 2 <= len(points) <= _MAX_KNOTS:
        raise ValueError("Use 2 to 64 calibration points")
    knots = []
    increasing = None
    for i, point in enumerate(points):
        if type(point) is not dict or point.keys() != _KNOT:
            raise ValueError(f"Calibration point {i + 1} needs raw, reference and uncertainty")
        x, y, u = (_exact(point[name]) for name in ("raw", "reference", "uncertainty"))
        if u < 0:
            raise ValueError(f"Negative uncertainty at calibration point {i + 1}")
        if i and x <= knots[-1][0]:
            raise ValueError(f"Raw calibration points must increase strictly at point {i + 1}")
        if i:
            rise = y - knots[-1][1]
            if not rise or (increasing is not None and increasing != (rise > 0)):
                raise ValueError(f"Reference curve must be strictly monotone at point {i + 1}")
            increasing = rise > 0
        knots.append((x, y, u))
    return knots


def _interpolate(knots, raw):
    """Evaluate the nominal signal and its knot uncertainty. Use the right slope at a join."""
    index = min(bisect_right(knots, raw, key=lambda k: k[0]) - 1, len(knots) - 2)
    x, y, u = knots[index]
    end, value, uncertainty = knots[index + 1]
    slope = _exact((value - y) / (end - x))
    offset = _exact(y - slope * x)
    t = (raw - x) / (end - x)
    return (_exact(raw * slope + offset), _exact(u + t * (uncertainty - u)),
            slope, offset, index)


def validate_calibration(spec):
    """Return the admitted exact knots for a scalar calibration curve."""
    if type(spec) is not dict:
        raise ValueError("Expected a sensor record")
    required = _COMMON | (_CURVE if "curve" in spec else _AFFINE)
    if not required <= spec.keys() <= required | _OPTIONAL:
        raise ValueError("Expected these sensor fields: " + ", ".join(sorted(required)) +
                         ". Optional fields: " + ", ".join(sorted(_OPTIONAL)))
    for key in spec.keys() - {"curve", "raw_unit"}:
        _exact(spec[key])
    if "raw_unit" in spec:
        if type(spec["raw_unit"]) is not str or not spec["raw_unit"].strip():
            raise ValueError("Expected a raw sensor unit")
        unit_info(spec["raw_unit"])
    knots = _points(spec)
    if spec["minimum"] >= spec["maximum"]:
        raise ValueError("Sensor minimum must be below maximum")
    for name in ("resolution", "accuracy", "drift_rate", "interpolation_error",
                 "relative_accuracy", "full_scale_accuracy"):
        if spec.get(name, _ZERO) < 0:
            raise ValueError(f"Sensor {name} must be nonnegative")
    start, end = spec["calibrated_at"], spec["valid_until"]
    if start >= end:
        raise ValueError("Sensor validity must end after calibration")
    return knots


def read_sensor(spec: dict, raw: Fraction, epoch: Fraction) -> dict:
    """Bound a reading over its whole nearest-rounding bin and validity interval.

    The interpolation residual, absolute accuracy and drift are absolute bounds.
    Relative accuracy applies to the calibrated signal before any additive
    instrument error. No cancellation or statistical independence is assumed.
    """
    _exact(raw)
    _exact(epoch)
    knots = validate_calibration(spec)
    start, end = spec["calibrated_at"], spec["valid_until"]
    if epoch < start:
        raise ValueError("Reading predates sensor calibration")
    if epoch > end:
        raise ValueError("Sensor calibration expired before the reading")

    half = spec["resolution"] / 2
    left, right = raw - half, raw + half
    if left < spec["minimum"] or right > spec["maximum"]:
        raise ValueError("Reading including resolution exceeds the sensor operating range")
    if left < knots[0][0] or right > knots[-1][0]:
        raise ValueError("Reading including resolution requires extrapolation beyond calibration")

    value, _, gain, offset, segment = _interpolate(knots, raw)
    if spec.keys() == _COMMON | _AFFINE:
        # Keep the original arithmetic budget and receipt shape for two-point records.
        components = {"resolution": _exact(gain * half), "accuracy": spec["accuracy"],
                      "drift": _exact(spec["drift_rate"] * (epoch - start))}
        return {"value": value, "radius": _exact(sum(components.values())),
                "gain": gain, "offset": offset, "components": components}

    # Nominal response and the knot uncertainty are affine within each segment.
    # The maxima of the absolute response plus uncertainty occur at these vertices.
    vertices = [_interpolate(knots, edge)[:2] for edge in (left, right)]
    vertices.extend((y, u) for x, y, u in knots if left < x < right)
    residual = spec.get("interpolation_error", _ZERO)
    magnitude = max(abs(y) + u for y, u in vertices) + residual
    span = abs(knots[-1][1] - knots[0][1]) + knots[0][2] + knots[-1][2]
    accuracy = {
        "absolute": spec["accuracy"],
        "knot": max(u for _, u in vertices),
        "interpolation": residual,
        "relative": _exact(spec.get("relative_accuracy", _ZERO) * magnitude),
        "full_scale": _exact(spec.get("full_scale_accuracy", _ZERO) * span),
    }
    components = {
        "resolution": _exact(max(abs(y - value) for y, _ in vertices)),
        "accuracy": _exact(sum(accuracy.values())),
        "drift": _exact(spec["drift_rate"] * (epoch - start)),
    }
    return {"value": value, "radius": _exact(sum(components.values())),
            "gain": gain, "offset": offset, "components": components,
            "accuracy_bounds": accuracy, "segment": segment}
