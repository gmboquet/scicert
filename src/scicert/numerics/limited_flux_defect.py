"""Exact integrated defect of a shared-reference flux with a moving floor."""

from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require

Interval = tuple[Fraction, Fraction]


@dataclass(frozen=True)
class AffineOffsetBand:
    closing: Interval
    backward_rate: Interval


def _positive_affine_integral(opening, closing, duration, budget):
    """Integrate the positive part of the line between two signed values."""
    high, low = max(opening, closing), min(opening, closing)
    if high <= 0:
        return Fraction(0)
    if low >= 0:
        return budget.fraction(duration * (opening + closing) / 2)
    positive_span = budget.fraction(duration * high / (high - low))
    return budget.fraction(positive_span * high / 2)


def integrated_limited_flux_defect(
    duration: Fraction,
    nominal_gap: Interval,
    desired_flux_offset: AffineOffsetBand,
    floor_flux_offset: AffineOffsetBand,
    *,
    budget: Budget | None = None,
) -> Interval:
    """Enclose the integral of max(u+du, b+db) − max(u,b).

    The unknown closing gap u−b is common to the entire interval. The two
    offsets have signed affine bounds in elapsed time backward from closing.
    The envelopes may cross each other and the limiting branch may change.
    """
    budget = budget or Budget()
    require(type(duration) is Fraction and duration > 0 and type(desired_flux_offset) is AffineOffsetBand
            and type(floor_flux_offset) is AffineOffsetBand, "LIMITED_FLUX_SUPPORT")
    for bounds in (nominal_gap, desired_flux_offset.closing, desired_flux_offset.backward_rate,
                   floor_flux_offset.closing, floor_flux_offset.backward_rate):
        require(type(bounds) is tuple and len(bounds) == 2 and all(type(x) is Fraction for x in bounds)
                and bounds[0] <= bounds[1], "LIMITED_FLUX_BAND")
        for value in bounds:
            budget.fraction(value)
    budget.fraction(duration)

    def integrated_at(gap, side):
        floor_at_end = floor_flux_offset.closing[side]
        floor_at_start = budget.fraction(floor_at_end + floor_flux_offset.backward_rate[side] * duration)
        desired_at_end = budget.fraction(gap + desired_flux_offset.closing[side])
        desired_at_start = budget.fraction(desired_at_end + desired_flux_offset.backward_rate[side] * duration)
        difference_at_end = budget.fraction(desired_at_end - floor_at_end)
        difference_at_start = budget.fraction(desired_at_start - floor_at_start)
        exact_floor = budget.fraction(duration * (floor_at_end + floor_at_start) / 2)
        positive_difference = _positive_affine_integral(difference_at_start, difference_at_end, duration, budget)
        return budget.fraction(exact_floor + positive_difference - duration * max(Fraction(0), gap))

    lower, upper = nominal_gap
    nearest_zero = min(upper, max(lower, Fraction(0)))
    return min(integrated_at(lower, 0), integrated_at(upper, 0)), integrated_at(nearest_zero, 1)
