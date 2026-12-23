"""Exact full-batch backpropagation for a scalar, one-hidden-layer ReLU network."""
from fractions import Fraction

from ..core.codec import canonical
from ..core.errors import require
from ..numerics.rational import format_q, rational
from .measured_fit import WIRE_LIMITS, bounded, canonical_doc, check_coordinates, dot

PROFILE = "exact-dense-relu-full-batch/v1"
CHECKPOINT = "scicert-exact-dense-relu-checkpoint/1"
CONFIG = "scicert-exact-dense-relu-fit/1"
TRAINER = "scicert-exact-dense-relu-trainer/1"


def _parameters(raw, features, target):
    doc = canonical_doc(raw, ("features", "target", "hidden", "weights", "bias"), CHECKPOINT)
    check_coordinates(doc, features, target)
    hidden = doc["hidden"]
    require(type(hidden) is list and 0 < len(hidden) <= 64 and type(doc["weights"]) is list
            and len(doc["weights"]) == len(hidden), "RELU_FIT_DIMENSION")
    units = []
    for row in hidden:
        require(type(row) is dict and set(row) == {"weights", "bias"} and type(row["weights"]) is list
                and len(row["weights"]) == len(doc["features"]), "RELU_FIT_DIMENSION")
        units.append(([rational(x, 1024) for x in row["weights"]], rational(row["bias"], 1024)))
    return doc, units, [rational(x, 1024) for x in doc["weights"]], rational(doc["bias"], 1024)


def _forward(units, weights, bias, xs):
    activation = [max(Fraction(0), dot(w, b, xs)) for w, b in units]
    return activation, dot(weights, bias, activation)


def predict(checkpoint, features, *, expected_features=None, expected_target=None):
    _, units, weights, bias = _parameters(checkpoint, expected_features, expected_target)
    require(type(features) is list and len(features) == len(units[0][0]), "RELU_FIT_DIMENSION")
    return format_q(_forward(units, weights, bias, [rational(x, 1024) for x in features])[1])


def _step(units, weights, bias, rows, rate):
    hidden_weights = [[Fraction(0)] * len(w) for w, _ in units]
    hidden_bias = [Fraction(0)] * len(units)
    output_weights = [Fraction(0)] * len(units)
    output_bias = objective = Fraction(0)
    for xs, y in rows:
        active, estimate = _forward(units, weights, bias, xs)
        residual = bounded(estimate - y)
        objective = bounded(objective + residual**2)
        output_bias = bounded(output_bias + residual)
        for j, activation in enumerate(active):
            # This profile fixes the derivative at the ReLU kink to zero.
            if activation > 0:
                output_weights[j] = bounded(output_weights[j] + residual * activation)
                delta = bounded(residual * weights[j])
                hidden_bias[j] = bounded(hidden_bias[j] + delta)
                for k, x in enumerate(xs):
                    hidden_weights[j][k] = bounded(hidden_weights[j][k] + delta*x)

    def update(value, gradient):
        updated = bounded(value - rate * gradient / len(rows))
        require(max(abs(updated.numerator).bit_length(), updated.denominator.bit_length()) <= 1024, "RELU_FIT_PRECISION")
        return updated

    next_units = [([update(w,g) for w,g in zip(layer,dw,strict=True)], update(b,db))
                  for (layer,b), dw, db in zip(units,hidden_weights,hidden_bias,strict=True)]
    next_weights = [update(w,g) for w,g in zip(weights,output_weights,strict=True)]
    return next_units, next_weights, update(bias,output_bias), bounded(objective / (2*len(rows)))


def transition(pre, features, target, config_raw, rows):
    """Return the canonical post-checkpoint and pre-update objective under the frozen step rule."""
    config = canonical_doc(config_raw, ("learning_rate", "steps"), CONFIG)
    rate = rational(config["learning_rate"], 128)
    steps = config["steps"]
    require(rate > 0 and type(steps) is int and 1 <= steps <= 128, "RELU_FIT_CONFIG")
    doc, units, weights, bias = _parameters(pre, features, target)
    require(len(rows) > 0 and steps * len(rows) * len(units) * (len(features)+1) <= 1_000_000, "RESOURCE_LIMIT")
    for i in range(steps):
        units, weights, bias, objective = _step(units, weights, bias, rows, rate)
        if i == 0:
            objective_before = objective
    hidden = [{"weights":list(map(format_q,w)), "bias":format_q(b)} for w,b in units]
    return canonical({**doc, "hidden": hidden, "weights":list(map(format_q,weights)), "bias": format_q(bias)},
                     WIRE_LIMITS), objective_before, steps
