"""Compose continuous trajectories, affine ages and additive proxy corrections.

The registered reference trajectory is quadratic in elapsed seconds. Each
reduction produces an affine response in the shared nuisance coordinates and
a uniform bound on the remainder over the probe's age support.
"""
from dataclasses import dataclass
from fractions import Fraction
import re

from ..core.errors import require
from ..core.measures import unit
from ..core.scientific_objects import TIME_DIMENSION
from ..core.types import unit_type
from .rational import rational


FORMAT = "scicert-continuous-affine-dynamics/1"
TARGET_REMAINDER = "~target-remainder"
ORIGIN_REDUCTION = "drop-quadratic-from-origin/v1"
CENTERED_REDUCTION = "centered-affine-on-age-support/v1"
ZERO = Fraction(0)


@dataclass(frozen=True)
class Response:
    kind: tuple
    constant: Fraction
    coefficients: tuple[Fraction, ...]
    age: tuple[Fraction, Fraction]
    reduction_error: Fraction
    structural_error: Fraction


def _fields(value, keys, code="CONTINUOUS_FORWARD_FIELDS"):
    require(type(value) is dict and value.keys() == set(keys), code)


def _label(value):
    return type(value) is str and 0 < len(value) <= 160 and value.strip() == value


def _number(value, budget):
    return budget.fraction(rational(value, min(256, budget.limits.input_integer_bits)))


def _form(value, axes, budget):
    _fields(value, ("constant", "coefficients"))
    coefficients = value["coefficients"]
    require(type(coefficients) is dict and coefficients.keys() <= axes.keys(), "CONTINUOUS_FORWARD_AXIS")
    return (_number(value["constant"], budget),
            tuple(_number(coefficients[name], budget) if name in coefficients else ZERO for name in axes))


def _coefficient(value, state_dimension, order, budget):
    _fields(value, ("value", "dimension"))
    expected = tuple(d - order * t for d, t in zip(state_dimension, TIME_DIMENSION.exponents, strict=True))
    require(unit_type(value["dimension"]) == expected, "CONTINUOUS_FORWARD_COEFFICIENT_UNIT")
    return _number(value["value"], budget)


def _age_range(constant, coefficients, bounds, budget):
    lower = upper = constant
    for slope, (lo, hi) in zip(coefficients, bounds.values(), strict=True):
        a, b = budget.fraction(slope * lo), budget.fraction(slope * hi)
        lower = budget.fraction(lower + min(a, b))
        upper = budget.fraction(upper + max(a, b))
    return lower, upper


def _trajectory_line(rate, curvature, age_lower, age_upper, start, method, budget):
    """Return the intercept, slope and remainder radius for the elapsed-time polynomial."""
    upper = budget.fraction(age_upper - start)
    if method == ORIGIN_REDUCTION:
        # Elapsed times are nonnegative throughout the registered horizon.
        return ZERO, rate, budget.fraction(abs(curvature) * budget.fraction(upper**2))
    if not curvature:
        return ZERO, rate, ZERO
    lower = budget.fraction(age_lower - start)
    midpoint = budget.fraction((lower + upper) / 2)
    half_width = budget.fraction((upper - lower) / 2)
    half_squared_width = budget.fraction(half_width**2 / 2)
    # The remainder c*((d-midpoint)^2 - half_width^2/2) ranges symmetrically about zero.
    offset = budget.fraction(curvature * budget.fraction(half_squared_width - budget.fraction(midpoint**2)))
    slope = budget.fraction(rate + budget.fraction(2 * curvature * midpoint))
    return offset, slope, budget.fraction(abs(curvature) * half_squared_width)


def _trajectories(model, bounds, budget):
    """Admit a complete quadratic history in its original clock and state coordinates."""
    _fields(model, ("format", "states", "supports", "time_unit", "time_datum",
                    "start", "end", "initial", "rate", "curvature"))
    datum = model["time_datum"]
    require(model["format"] == FORMAT and model["time_unit"] == "s"
            and type(datum) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", datum),
            "CONTINUOUS_FORWARD_CLOCK")
    start, end = (_number(model[key], budget) for key in ("start", "end"))
    require(start < end, "CONTINUOUS_FORWARD_HORIZON")
    states = model["states"]
    require(type(states) is dict and 1 <= len(states) <= 64 and all(_label(name) for name in states),
            "CONTINUOUS_FORWARD_STATES")
    for field in ("supports", "initial", "rate", "curvature"):
        _fields(model[field], states)
    supports = model["supports"]
    require(all(_label(support) for support in supports.values()), "CONTINUOUS_FORWARD_SUPPORT")
    trajectories = {}
    for name, chart in states.items():
        kind, scale, offset = unit(chart, budget)
        require(kind[0] == "difference" and scale == 1 and offset == 0, "CONTINUOUS_FORWARD_STATE_UNIT")
        trajectories[name] = (
            kind, _form(model["initial"][name], bounds, budget),
            _coefficient(model["rate"][name], kind[1], 1, budget),
            _coefficient(model["curvature"][name], kind[1], 2, budget))
    return start, end, datum, supports, trajectories


def evaluate(model, bounds, probes, observed_ages, budget, *, trajectory_reduction=ORIGIN_REDUCTION):
    """Return nominal responses and separate error radii on the shared nuisance coordinates.

    Every probe age must lie in the history horizon and in its observed age band when present.
    """
    require(trajectory_reduction in (ORIGIN_REDUCTION, CENTERED_REDUCTION),
            "UNSUPPORTED_CONTINUOUS_FORWARD_REDUCTION")
    start, end, datum, supports, trajectories = _trajectories(model, bounds, budget)

    responses = {}
    for label, probe in probes.items():
        keys = {"state", "support", "time_datum", "age", "structural_error"}
        _fields(probe, keys if label is None else keys | {"calibration"}, "CONTINUOUS_FORWARD_PROBE")
        state = probe["state"]
        require(_label(state) and state in trajectories, "CONTINUOUS_FORWARD_PROBE_STATE")
        require(probe["time_datum"] == datum and probe["support"] == supports[state],
                "CONTINUOUS_FORWARD_PROBE_BINDING")
        age_constant, age_coefficients = _form(probe["age"], bounds, budget)
        age_lower, age_upper = _age_range(age_constant, age_coefficients, bounds, budget)
        require(start <= age_lower <= age_upper <= end, "CONTINUOUS_FORWARD_PROBE_TIME")
        calibration_constant, calibration_coefficients = ZERO, (ZERO,) * len(bounds)
        if label is not None:
            observed_lower, observed_upper = observed_ages[label]
            require(observed_lower <= age_lower and age_upper <= observed_upper,
                    "CONTINUOUS_FORWARD_OBSERVATION_AGE")
            calibration_constant, calibration_coefficients = _form(probe["calibration"], bounds, budget)
        structural_error = _number(probe["structural_error"], budget)
        require(structural_error >= 0, "CONTINUOUS_FORWARD_STRUCTURAL_ERROR")

        kind, (initial_constant, initial_coefficients), rate, curvature = trajectories[state]
        offset, slope, reduction_error = _trajectory_line(
            rate, curvature, age_lower, age_upper, start, trajectory_reduction, budget)
        elapsed_constant = budget.fraction(age_constant - start)
        constant = budget.fraction(initial_constant + offset + budget.fraction(slope * elapsed_constant) + calibration_constant)
        coefficients = tuple(budget.fraction(initial + budget.fraction(slope * age) + calibration)
                             for initial, age, calibration in zip(
                                 initial_coefficients, age_coefficients, calibration_coefficients, strict=True))
        responses[label] = Response(kind, constant, coefficients, (age_lower, age_upper),
                                    reduction_error, structural_error)
    return responses
