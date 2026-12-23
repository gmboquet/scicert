"""Exact support-measure bounds for strict threshold exceedance."""

from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require

Interval = tuple[Fraction, Fraction]


def strict_exceedance_fraction(
    pointwise: Interval, mean: Interval, threshold: Fraction, *, budget: Budget | None = None,
) -> Interval | None:
    """Enclose the fraction whose value strictly exceeds a threshold.

    Both bands apply to the same positive-measure support. An empty
    pointwise/mean intersection is incompatible. A mean equal to the
    pointwise lower bound forces equality there almost everywhere.
    """
    budget = budget or Budget()
    for band in (pointwise, mean):
        require(type(band) is tuple and len(band) == 2 and all(type(x) is Fraction for x in band)
                and band[0] <= band[1], "THRESHOLD_SUPPORT_BAND")
        for edge in band:
            budget.fraction(edge)
    require(type(threshold) is Fraction, "THRESHOLD_SUPPORT_THRESHOLD")
    budget.fraction(threshold)
    lower, upper = pointwise
    low_mean, high_mean = max(lower, mean[0]), min(upper, mean[1])
    zero, one = Fraction(0), Fraction(1)
    if low_mean > high_mean:
        return None
    if lower > threshold:
        return one, one
    if upper <= threshold or high_mean == lower:
        return zero, zero
    fraction_low = max(zero, budget.fraction((low_mean - threshold) / (upper - threshold)))
    fraction_high = one if threshold == lower else min(
        one, budget.fraction((high_mean - lower) / (threshold - lower)))
    return fraction_low, fraction_high


def classified_exceedance_measure(
    pixel_measure: Fraction, pixels: int, positive: int, unknown: int, *, budget: Budget | None = None,
) -> Interval:
    """Combine whole classified pixels without imputing unresolved measure."""
    require(type(pixel_measure) is Fraction and pixel_measure > 0
            and all(type(value) is int for value in (pixels, positive, unknown))
            and pixels > 0 and 0 <= positive and 0 <= unknown <= pixels - positive, "THRESHOLD_SUPPORT_CLASS_COUNTS")
    budget = budget or Budget()
    budget.fraction(pixel_measure)
    return budget.fraction(positive * pixel_measure), budget.fraction((positive + unknown) * pixel_measure)
