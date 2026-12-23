"""Integrate exact nonnegative rate ceilings across a translated time window."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require

ZERO = Fraction(0)
Rational = int | Fraction
Interval = tuple[Rational, Rational]
RateSegment = tuple[Rational, Rational, Rational]


@dataclass(frozen=True)
class RateChange:
    before: Fraction
    after: Fraction

    @property
    def absolute_upper(self) -> Fraction:
        return max(self.before, self.after)


def _exact(value: Rational, budget: Budget) -> Fraction:
    require(type(value) in (int, Fraction), "RATE_CEILING_RATIONAL")
    return budget.fraction(Fraction(value))


def integrate_rate_ceiling(rows: list[RateSegment] | tuple[RateSegment, ...], nominal: Rational, offsets: Interval,
                           *, budget: Budget | None = None) -> RateChange | None:
    """Bound change relative to nominal over all admitted clock offsets.

    Each ordered row contains a time start, end, and nonnegative upper
    rate for absolute change. Integrating the rate requires an absolutely
    continuous quantity with that derivative bound. Adjacent rows may meet
    at an endpoint. A gap intersecting the requested closed window gives
    no bound, even when all available rates are zero.
    """
    work = budget or Budget()
    require(type(rows) in (list, tuple), "RATE_CEILING_ROWS")
    require(len(rows) <= work.limits.objects, "RESOURCE_LIMIT")
    require(type(offsets) in (list, tuple) and len(offsets) == 2, "RATE_CEILING_OFFSETS")
    nominal = _exact(nominal, work)
    lo, hi = (_exact(value, work) for value in offsets)
    require(lo <= 0 <= hi, "RATE_CEILING_OFFSETS")
    first, last = work.fraction(nominal + lo), work.fraction(nominal + hi)
    covered_until, has_coverage = first, False
    before, after = ZERO, ZERO
    previous_end = None
    for row in rows:
        require(type(row) in (list, tuple) and len(row) == 3, "RATE_CEILING_ROW")
        start, end, rate = (_exact(value, work) for value in row)
        require(start < end and 0 <= rate, "RATE_CEILING_ROW")
        require(previous_end is None or previous_end <= start, "RATE_CEILING_ORDER")
        previous_end = end
        if start <= covered_until <= end:
            covered_until, has_coverage = min(last, end), True

        before_span = work.fraction(max(ZERO, min(nominal, end) - max(first, start)))
        after_span = work.fraction(max(ZERO, min(last, end) - max(nominal, start)))
        before = work.fraction(before + work.fraction(before_span * rate))
        after = work.fraction(after + work.fraction(after_span * rate))
    if not has_coverage or covered_until < last:
        return None
    return RateChange(before, after)
