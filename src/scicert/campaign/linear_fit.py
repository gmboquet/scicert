"""Exact full-batch gradient replay on signed, admitted measurement coordinates.

The objective is sum((b + w*x - y)^2)/(2N). A single simultaneous step
updates both the weights and intercept, in the exact recorded coordinates.
An agreeing transition establishes the equation on these bytes. It does
not identify which external program produced the candidate.
"""
from fractions import Fraction

from ..core.codec import canonical
from ..core.errors import require
from ..numerics.rational import format_q, rational
from .measured_fit import WIRE_LIMITS, bounded, canonical_doc, check_coordinates, dot, replay

PROFILE = "exact-linear-full-batch-step/v1"
CHECKPOINT = "scicert-exact-linear-checkpoint/1"
CONFIG = "scicert-exact-linear-fit/1"
TRAINER = "scicert-exact-linear-trainer/1"


def _parameters(raw, expected_features, expected_target):
    d = canonical_doc(raw, ("features", "target", "weights", "bias"), CHECKPOINT)
    check_coordinates(d, expected_features, expected_target)
    weights = d["weights"]
    require(type(weights) is list and len(weights) == len(d["features"]), "LINEAR_FIT_DIMENSION")
    return d, [rational(w, 1024) for w in weights], rational(d["bias"], 1024)


def predict(checkpoint: bytes, features: list[str], *, expected_features=None, expected_target=None) -> str:
    """Predict in the checkpoint's ordered feature and target units without conversion."""
    _, weights, bias = _parameters(checkpoint, expected_features, expected_target)
    require(type(features) is list and len(features) == len(weights), "LINEAR_FIT_DIMENSION")
    return format_q(dot(weights, bias, [rational(x, 1024) for x in features]))


def _step(weights, bias, rows, rate):
    gradient = [Fraction(0)] * len(weights)
    intercept_gradient = objective = Fraction(0)
    for xs, y in rows:
        residual = bounded(dot(weights, bias, xs) - y)
        objective = bounded(objective + residual * residual)
        intercept_gradient = bounded(intercept_gradient + residual)
        for j, x in enumerate(xs):
            gradient[j] = bounded(gradient[j] + residual * x)
    count = len(rows)
    next_weights = [bounded(w - rate * g / count) for w, g in zip(weights, gradient, strict=True)]
    next_bias = bounded(bias - rate * intercept_gradient / count)
    return next_weights, next_bias, bounded(objective / (2 * count))


def transition(pre, features, target, config_raw, rows):
    config = canonical_doc(config_raw, ("learning_rate",), CONFIG)
    rate = rational(config["learning_rate"], 128)
    require(rate > 0, "LINEAR_FIT_LEARNING_RATE")
    schema, weights, bias = _parameters(pre, features, target)
    next_w, next_b, objective = _step(weights, bias, rows, rate)
    return encode_checkpoint(schema, next_w, next_b), objective, 1


def encode_checkpoint(schema, weights, bias):
    require(all(max(abs(x.numerator).bit_length(), x.denominator.bit_length()) <= 1024 for x in [*weights, bias]),
            "LINEAR_FIT_PRECISION")
    return canonical({**schema, "weights": [format_q(w) for w in weights], "bias": format_q(bias)}, WIRE_LIMITS)
