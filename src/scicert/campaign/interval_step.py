"""Exact one-step robust linear fit for model-conditional interval labels.

Each row contributes half its largest possible squared error in a common
dimensionless target coordinate. Features and target are divided by their
independently adopted positive SI scales. The returned objectives are the
actual full-batch means evaluated before and after the simultaneous step.
This mean of row-wise maxima is the exact worst case over the Cartesian product
of the declared intervals. A shared physical nuisance parameter can restrict
which endpoints occur together, making the same objective a conservative upper
bound on jointly achievable loss. Its calculation uses no sampling assumption.
"""
from fractions import Fraction
import re

from scicert.core.budget import Budget
from scicert.core.codec import canonical
from scicert.core.errors import require
from scicert.core.types import unit_type
from scicert.numerics.rational import format_q, rational
from scicert.policy.routed_interval_training import FEATURES
from .measured_fit import WIRE_LIMITS, bounded, canonical_doc, dot


PROFILE = "exact-linear-robust-interval-step/v1"
CHECKPOINT = "scicert-exact-linear-interval-checkpoint/1"
CONFIG = "scicert-exact-linear-interval-fit/1"
TRAINER = "scicert-exact-linear-interval-trainer/1"
OBJECTIVE = "half-mean-maximum-squared-normalized-interval-error/v1"
TIE_RULE = "minimum-norm-scalar-subgradient/v1"
_SECONDS = (0, 0, 1, 0, 0, 0, 0)
_TIME_FEATURES = {"window_start_seconds", "window_end_seconds", "duration_seconds"}


def validate_coordinates(features, target):
    """Validate the complete ordered schema. Return the feature and target scales in SI."""
    require(type(target) is dict and set(target) == {"target_id", "field", "frame", "time_datum", "claim",
                                                     "intended_use", "quantity", "scale_si"}, "INTERVAL_FIT_TARGET")
    require(all(type(target[k]) is str and target[k].strip() and target[k] == target[k].strip()
                for k in ("target_id", "field")), "INTERVAL_FIT_TARGET")
    require(all(type(target[k]) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", target[k])
                for k in ("frame", "time_datum", "claim", "intended_use")), "INTERVAL_FIT_TARGET")
    chart = target["quantity"]
    require(type(chart) is dict and set(chart) == {"chart", "dimension", "scale", "offset"}
            and chart["chart"] == "si-reference-difference" and chart["scale"] == "1/1" and chart["offset"] == "0/1",
            "INTERVAL_FIT_TARGET_CHART")
    target_dim = unit_type(chart["dimension"])
    target_scale = rational(target["scale_si"], 1024)
    require(target_scale > 0, "INTERVAL_FIT_SCALE")

    require(type(features) is list and 1 <= len(features) <= len(FEATURES), "INTERVAL_FIT_FEATURES")
    scales, names = [], set()
    for feature in features:
        require(type(feature) is dict and set(feature) == {"name", "dimension", "scale_si"}, "INTERVAL_FIT_FEATURES")
        name = feature["name"]
        require(type(name) is str and name in FEATURES and name not in names, "INTERVAL_FIT_FEATURES")
        names.add(name)
        expected_dimension = _SECONDS if name in _TIME_FEATURES else target_dim
        require(unit_type(feature["dimension"]) == expected_dimension, "INTERVAL_FIT_FEATURE_DIMENSION")
        scale = rational(feature["scale_si"], 1024)
        require(scale > 0, "INTERVAL_FIT_SCALE")
        scales.append(scale)
    return scales, target_scale


def _parameters(raw):
    header = canonical_doc(raw, ("features", "target", "weights", "bias"), CHECKPOINT)
    scales, target_scale = validate_coordinates(header["features"], header["target"])
    require(type(header["weights"]) is list and len(header["weights"]) == len(scales), "INTERVAL_FIT_DIMENSION")
    return header, scales, target_scale, [rational(w, 1024) for w in header["weights"]], rational(header["bias"], 1024)


def _exact(value):
    require(type(value) in (int, Fraction), "INTERVAL_FIT_EXACT_INPUT")
    return bounded(Fraction(value))


def _inputs(values, scales):
    require(type(values) is list and len(values) == len(scales), "INTERVAL_FIT_DIMENSION")
    return [bounded(_exact(x) / scale) for x, scale in zip(values, scales, strict=True)]


def predict(pre, features, *, expected_features=None, expected_target=None):
    """Return the model prediction in SI using inputs in its declared order."""
    header, scales, target_scale, weights, bias = _parameters(pre)
    require((expected_features is None or canonical(expected_features) == canonical(header["features"])) and
            (expected_target is None or canonical(expected_target) == canonical(header["target"])), "INTERVAL_FIT_COORDINATES")
    require(type(features) is list, "INTERVAL_FIT_DIMENSION")
    values = [rational(x) if type(x) is str else x for x in features]
    return format_q(bounded(dot(weights, bias, _inputs(values, scales)) * target_scale))


def _worst_error(prediction, lower, upper):
    left, right = bounded(prediction - lower), bounded(prediction - upper)
    if abs(left) > abs(right):
        slope = left
    elif abs(right) > abs(left):
        slope = right
    else:
        slope = left if lower == upper else Fraction(0)
    return bounded(max(abs(left), abs(right)) ** 2), slope


def transition(pre, config, rows):
    """Return canonical post-checkpoint bytes and both exact dimensionless objectives."""
    plan = canonical_doc(config, ("features", "target", "learning_rate", "objective", "tie_rule"), CONFIG)
    require(plan["objective"] == OBJECTIVE and plan["tie_rule"] == TIE_RULE, "INTERVAL_FIT_OBJECTIVE")
    rate = rational(plan["learning_rate"], 128)
    require(rate > 0, "INTERVAL_FIT_LEARNING_RATE")
    header, scales, target_scale, weights, bias = _parameters(pre)
    require(all(canonical(plan[k]) == canonical(header[k]) for k in ("features", "target")), "INTERVAL_FIT_COORDINATES")
    require(type(rows) is list and rows, "INTERVAL_FIT_ROWS")
    budget = Budget()
    normalized, gradient = [], [Fraction(0)] * len(weights)
    before = intercept = Fraction(0)
    for row in rows:
        budget.tick(len(weights))
        require(type(row) in (list, tuple) and len(row) == 2, "INTERVAL_FIT_ROWS")
        raw_x, enclosure = row
        require(type(enclosure) in (list, tuple) and len(enclosure) == 2, "INTERVAL_FIT_ENCLOSURE")
        lower, upper = (bounded(_exact(x) / target_scale) for x in enclosure)
        require(lower <= upper, "INTERVAL_FIT_ENCLOSURE")
        xs = _inputs(raw_x, scales)
        normalized.append((xs, lower, upper))
        error, slope = _worst_error(dot(weights, bias, xs), lower, upper)
        before = bounded(before + error)
        intercept = bounded(intercept + slope)
        for i, x in enumerate(xs):
            gradient[i] = bounded(gradient[i] + bounded(slope * x))

    count = len(normalized)
    step = bounded(rate / count)
    next_weights = [bounded(w - bounded(step * g)) for w, g in zip(weights, gradient, strict=True)]
    next_bias = bounded(bias - bounded(step * intercept))
    require(all(max(abs(x.numerator).bit_length(), x.denominator.bit_length()) <= 1024 for x in (*next_weights, next_bias)),
            "LINEAR_FIT_PRECISION")
    after = Fraction(0)
    for xs, lower, upper in normalized:
        budget.tick(len(weights))
        error, _ = _worst_error(dot(next_weights, next_bias, xs), lower, upper)
        after = bounded(after + error)
    checkpoint = canonical({**header, "weights": [format_q(w) for w in next_weights], "bias": format_q(next_bias)}, WIRE_LIMITS)
    return checkpoint, bounded(before / (2 * count)), bounded(after / (2 * count))
