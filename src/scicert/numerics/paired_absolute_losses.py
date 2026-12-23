"""Exact signed absolute-loss envelopes under one shared observed value."""

from fractions import Fraction
from itertools import product

from ..core.budget import Budget
from ..core.errors import require


class SharedReadingLoss:
    """Accumulate exact signed losses without retaining exterior predictions."""

    __slots__ = ("_observed", "_value", "_slope", "_jumps", "_budget")

    def __init__(self, observed, budget: Budget | None = None):
        require(type(observed) is tuple and len(observed) == 2 and all(type(x) is Fraction for x in observed)
                and observed[0] <= observed[1], "PAIRED_ABSOLUTE_LOSS_DOMAIN")
        self._budget = budget
        self._observed = tuple(map(self._exact, observed))
        self._value = Fraction(0)
        self._slope = Fraction(0)
        self._jumps = None

    def _exact(self, value):
        return value if self._budget is None else self._budget.fraction(value)

    def add(self, prediction: Fraction, weight: int | Fraction) -> None:
        """Add weight times the absolute error of one prediction."""
        require(type(prediction) is Fraction and type(weight) in (int, Fraction), "PAIRED_ABSOLUTE_LOSS_WEIGHT")
        prediction = self._exact(prediction)
        weight = self._exact(Fraction(weight))
        low, high = self._observed
        self._value = self._exact(self._value + weight * abs(prediction - low))
        self._slope = self._exact(self._slope + (weight if prediction <= low else -weight))
        if low < prediction < high:
            if self._jumps is None:
                self._jumps = {}
            self._jumps[prediction] = self._exact(self._jumps.get(prediction, Fraction(0)) + 2 * weight)

    def bounds(self) -> tuple[Fraction, Fraction]:
        """Evaluate the signed loss at both endpoints and the interior breakpoints."""
        low, high = self._observed
        previous, value, slope = low, self._value, self._slope
        minimum = maximum = value
        for point, change in sorted((self._jumps or {}).items()):
            value = self._exact(value + (point - previous) * slope)
            minimum, maximum = min(minimum, value), max(maximum, value)
            slope = self._exact(slope + change)
            previous = point
        closing = self._exact(value + (high - previous) * slope)
        return min(minimum, closing), max(maximum, closing)


def paired_absolute_loss_bounds(observed, pairs, budget: Budget | None = None):
    """Enclose sum(|old - x| - |new - x|) for x in a closed interval."""
    require(type(pairs) in (list, tuple) and bool(pairs), "PAIRED_ABSOLUTE_LOSS_DOMAIN")
    losses = SharedReadingLoss(observed, budget=budget or Budget())
    for pair in pairs:
        require(type(pair) is tuple and len(pair) == 2 and all(type(x) is Fraction for x in pair),
                "PAIRED_ABSOLUTE_LOSS_PAIR")
        old, new = pair
        losses.add(old, 1)
        losses.add(new, -1)
    return losses.bounds()


def shared_interval_loss_bounds(observed, pairs, budget: Budget | None = None):
    """Enclose the weighted old-minus-new loss with one common reading.

    Each triple contains the closed old and new prediction intervals and
    an exact signed weight. The prediction values may vary independently
    inside their intervals. For a fixed reading y, the nearest loss on
    [a,b] is half the sum of the endpoint losses minus half the width.
    The furthest loss is the midpoint loss plus half the width.
    """
    require(type(pairs) in (list, tuple) and bool(pairs), "PAIRED_ABSOLUTE_LOSS_DOMAIN")
    budget = budget or Budget()
    lower = SharedReadingLoss(observed, budget=budget)
    upper = SharedReadingLoss(observed, budget=budget)
    offset = Fraction(0)
    for pair in pairs:
        require(type(pair) is tuple and len(pair) == 3, "PAIRED_ABSOLUTE_LOSS_INTERVAL")
        old, new, weight = pair
        require(all(type(band) is tuple and len(band) == 2 and all(type(x) is Fraction for x in band)
                    and band[0] <= band[1] for band in (old, new)), "PAIRED_ABSOLUTE_LOSS_INTERVAL")
        require(type(weight) in (int, Fraction), "PAIRED_ABSOLUTE_LOSS_WEIGHT")
        if weight < 0:
            old, new, weight = new, old, -weight
        old_lo, old_hi = map(budget.fraction, old)
        new_lo, new_hi = map(budget.fraction, new)
        weight = budget.fraction(Fraction(weight))
        half = budget.fraction(weight / 2)
        offset = budget.fraction(offset + half * ((old_hi - old_lo) + (new_hi - new_lo)))
        lower.add(old_lo, half)
        lower.add(old_hi, half)
        lower.add(budget.fraction((new_lo + new_hi) / 2), -weight)
        upper.add(budget.fraction((old_lo + old_hi) / 2), weight)
        upper.add(new_lo, -half)
        upper.add(new_hi, -half)
    lo = lower.bounds()[0]
    hi = upper.bounds()[1]
    return budget.fraction(lo - offset), budget.fraction(hi + offset)



def shared_interval_union_loss_bounds(observed, old_forecasts, new_forecasts, budget: Budget | None = None):
    """Enclose old-minus-new absolute loss for two unions and one reading.

    Any dependence of the actual forecasts may restrict their joint support.
    The returned interval covers all pairs of listed alternatives.
    """
    require(type(old_forecasts) in (list, tuple) and bool(old_forecasts)
            and type(new_forecasts) in (list, tuple) and bool(new_forecasts),
            "PAIRED_ABSOLUTE_LOSS_ALTERNATIVES")
    budget = budget or Budget()
    lower, upper = None, None
    for old, new in product(old_forecasts, new_forecasts):
        budget.tick()
        lo, hi = shared_interval_loss_bounds(observed, [(old, new, 1)], budget=budget)
        lower = lo if lower is None else min(lower, lo)
        upper = hi if upper is None else max(upper, hi)
    return lower, upper


def shared_offset_mae_band(differences, offset, residual, *, budget: Budget | None = None):
    """Extrema of MAE with one common offset and independent residual radii.

    For a fixed shifted error x, min |x + e| over |e| <= r is
    (|x - r| + |x + r|)/2 - r. Its maximum is |x| + r.
    Sweep the common offset once per envelope, keeping the rows coupled.
    """
    require(type(differences) in (list, tuple) and differences
            and all(type(d) in (Fraction, int) for d in differences)
            and all(type(r) in (Fraction, int) and r >= 0 for r in (offset, residual)),
            "SHARED_OFFSET_MAE_DOMAIN")
    work = budget or Budget()
    bound, radius = work.fraction(Fraction(offset)), work.fraction(Fraction(residual))
    domain = (-bound, bound)
    best, worst = SharedReadingLoss(domain, work), SharedReadingLoss(domain, work)
    weight = Fraction(1, len(differences))
    for value in differences:
        d = work.fraction(Fraction(value))
        best.add(d - radius, weight / 2)
        best.add(d + radius, weight / 2)
        worst.add(d, weight)
    return work.fraction(best.bounds()[0] - radius), work.fraction(worst.bounds()[1] + radius)
