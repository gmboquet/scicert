"""Signed whole-step interface defects for one-dimensional resistive transport."""

from dataclasses import dataclass, field
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require

Interval = tuple[Fraction, Fraction]


def _require_band(value):
    require(type(value) is tuple and len(value) == 2 and all(type(x) is Fraction for x in value)
            and value[0] <= value[1], "RESISTIVE_INTERFACE_BAND")


def signed_residual_bounds(value: Interval, reference: Interval, *, budget: Budget | None = None) -> Interval:
    """Enclose the signed difference of generally independent operands."""
    _require_band(value)
    _require_band(reference)
    bounds = (a - b for a, b in zip(value, reversed(reference), strict=True))
    lo, hi = bounds if budget is None else (budget.fraction(edge) for edge in bounds)
    return lo, hi


def signed_product_bounds(left: Interval, right: Interval, *, budget: Budget | None = None) -> Interval:
    """Enclose multiplication with either sign on both closed rational intervals."""
    _require_band(left)
    _require_band(right)
    products = (x * y for x in left for y in right)
    bounded = tuple(products if budget is None else (budget.fraction(value) for value in products))
    return min(bounded), max(bounded)


def _conductance_from_resistance(resistance):
    require(resistance > 0, "RESISTIVE_INTERFACE_SIGN")
    return 1 / resistance


@dataclass(frozen=True)
class TwoPointContact:
    """Exact two-point contact for admitted positive half-cell conductances.

    Flux is outward from the left cell. Geometry, units and physical
    applicability belong to the caller's model.
    """

    left_conductance: Fraction
    right_conductance: Fraction
    conductance_sum: Fraction = field(init=False)
    trace_weights: Interval = field(init=False)
    effective_conductance: Fraction = field(init=False)

    def __post_init__(self):
        left, right = self.left_conductance, self.right_conductance
        require(type(left) is Fraction and type(right) is Fraction and left > 0 and right > 0,
                "TWO_POINT_DIFFUSION_CONDUCTANCE")
        total = left + right
        object.__setattr__(self, "conductance_sum", total)
        object.__setattr__(self, "trace_weights", (left / total, right / total))
        object.__setattr__(self, "effective_conductance", _conductance_from_resistance(total / (left * right)))

    def enclose(self, left: Interval, right: Interval) -> tuple[Interval, Interval]:
        """Return the common trace and left-outward flux bounds."""
        drop = signed_residual_bounds(left, right)
        left_weight, right_weight = self.trace_weights
        trace = (left_weight * left[0] + right_weight * right[0],
                 left_weight * left[1] + right_weight * right[1])
        flux = signed_product_bounds((self.effective_conductance, self.effective_conductance), drop)
        return trace, flux

    def algebraic_residuals(self, left: Fraction, right: Fraction, trace: Fraction,
                            flux: Fraction) -> tuple[Fraction, Fraction, Fraction]:
        """Return signed left and right law residuals and the candidate flux defect."""
        require(all(type(x) is Fraction for x in (left, right, trace, flux)), "TWO_POINT_DIFFUSION_OPERAND")
        left_residual = self.left_conductance * (trace - left) + flux
        right_residual = self.right_conductance * (trace - right) - flux
        left_weight, right_weight = self.trace_weights
        return left_residual, right_residual, right_weight * left_residual - left_weight * right_residual


@dataclass(frozen=True)
class ResistiveHalfLayer:
    length: Fraction
    resistivity: Interval
    flux_gradient: Interval


@dataclass(frozen=True)
class ResistiveInterfaceBound:
    resistance: Interval
    spatial_drop_remainder: Interval
    closing_rate_defect: Interval
    integrated_transfer_defect: Interval


def enclose_resistive_interface(
    left: ResistiveHalfLayer,
    right: ResistiveHalfLayer,
    duration: Fraction,
    native_conductance: Interval,
    native_drop: Interval,
    projected_drop_error: Interval,
    interface_rate_derivative: Interval,
    *,
    budget: Budget | None = None,
) -> ResistiveInterfaceBound:
    """Compare an integrated physical flux with a closing-state conductance law.

    Flux is oriented left to right and resistivity is positive. Each half
    layer bounds the closing-time signed spatial derivative of flux. The
    rate derivative bounds the same oriented interface over the time step.
    The closing physical drop equals the native drop plus its supplied error.
    """
    budget = budget or Budget()
    require(type(left) is ResistiveHalfLayer and type(right) is ResistiveHalfLayer
            and all(type(x) is Fraction and x > 0 for x in (left.length, right.length, duration)),
            "RESISTIVE_INTERFACE_SUPPORT")
    interval_data = (left.resistivity, right.resistivity, left.flux_gradient, right.flux_gradient,
                     native_conductance, native_drop, projected_drop_error, interface_rate_derivative)
    for band in interval_data:
        _require_band(band)
        for edge in band:
            budget.fraction(edge)
    require(left.resistivity[0] > 0 and right.resistivity[0] > 0 and native_conductance[0] >= 0,
            "RESISTIVE_INTERFACE_SIGN")
    for value in (left.length, right.length, duration):
        budget.fraction(value)
    left_mass = budget.fraction(left.length ** 2 / 2)
    right_mass = budget.fraction(right.length ** 2 / 2)

    def add(a, b):
        return budget.fraction(a[0] + b[0]), budget.fraction(a[1] + b[1])

    def subtract(a, b):
        return signed_residual_bounds(a, b, budget=budget)

    def scaled(a, factor):
        ends = tuple(budget.fraction(x * factor) for x in a)
        return min(ends), max(ends)

    def product(a, b):
        return signed_product_bounds(a, b, budget=budget)

    resistance = add(scaled(left.resistivity, left.length), scaled(right.resistivity, right.length))
    conductance = (budget.fraction(_conductance_from_resistance(resistance[1])),
                   budget.fraction(_conductance_from_resistance(resistance[0])))
    left_remainder = scaled(product(left.flux_gradient, left.resistivity), left_mass)
    right_remainder = scaled(product(right.flux_gradient, right.resistivity), right_mass)
    remainder = subtract(right_remainder, left_remainder)
    differential = add(product(subtract(conductance, native_conductance), native_drop),
                       product(conductance, subtract(projected_drop_error, remainder)))
    time_remainder = scaled(interface_rate_derivative, budget.fraction(-duration ** 2 / 2))
    transfer = add(scaled(differential, duration), time_remainder)
    return ResistiveInterfaceBound(resistance, remainder, differential, transfer)
