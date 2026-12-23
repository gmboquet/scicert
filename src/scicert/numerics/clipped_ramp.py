"""Integrate a nonnegative unit-capped linear response exactly."""

from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require


def integrated_unit_ramp(rate, start, end, *, budget=None):
    """Return the exact integral of min(1, rate * t) on [start, end]."""
    budget = budget or Budget()
    require(all(type(value) in (int, Fraction) for value in (rate, start, end)), "RAMP_EXACT_INPUT")
    rate, start, end = (budget.fraction(Fraction(value)) for value in (rate, start, end))
    require(rate >= 0 and 0 <= start <= end, "INVALID_RAMP_SUPPORT")
    if rate == 0 or start == end:
        return Fraction(0)
    corner = budget.fraction(1 / rate)
    left, right = min(start, corner), min(end, corner)
    linear = budget.fraction(rate * (right - left) * (right + left) / 2)
    return budget.fraction(linear + max(end, corner) - max(start, corner))
