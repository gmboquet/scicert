"""Point values over uncertain timestamps in a derivative-enclosed trace."""

from dataclasses import dataclass
from fractions import Fraction

from ..core.errors import require


@dataclass(frozen=True)
class PointSlab:
    start: Fraction
    end: Fraction
    opening: tuple[Fraction, Fraction]
    closing: tuple[Fraction, Fraction]
    rate: tuple[Fraction, Fraction]
    invariant: tuple[Fraction, Fraction]


@dataclass(frozen=True)
class PointProjection:
    band: tuple[Fraction, Fraction]
    parts: tuple[tuple[Fraction, Fraction, Fraction, Fraction], ...]


def _exact(value):
    require(type(value) in (int, Fraction), "POINT_TRACE_EXACT_INPUT")
    return Fraction(value)


def _exact_band(values):
    lower, upper = map(_exact, values)
    require(lower <= upper, "POINT_TRACE_REVERSED_BAND")
    return lower, upper


def _extreme(lines, width, pointwise, intervalwise):
    knots = {Fraction(0), width}
    for index, (a, p) in enumerate(lines):
        for b, q in lines[:index]:
            if p != q:
                switch = (b - a) / (p - q)
                if 0 < switch < width:
                    knots.add(switch)
    return intervalwise(pointwise(a + slope * elapsed for a, slope in lines) for elapsed in knots)


def _transport(opening, closing, rate, invariant, start, end, lower, upper):
    # Translate affine endpoint inequalities to the start of the queried slice.
    dl, dr = lower - start, lower - end
    bottom = ((opening[0] + rate[0] * dl, rate[0]), (closing[0] + rate[1] * dr, rate[1]), (invariant[0], 0))
    top = ((opening[1] + rate[1] * dl, rate[1]), (closing[1] + rate[0] * dr, rate[0]), (invariant[1], 0))
    width = upper - lower
    for time in (0, width):
        require(max(y + slope * time for y, slope in bottom) <= min(y + slope * time for y, slope in top),
                "POINT_TRACE_INCONSISTENT_BOUNDS")
    return _extreme(bottom, width, max, min), _extreme(top, width, min, max)


def project_point_trace(slabs, time_band):
    """Enclose a point at any instant in the closed requested time band.

    Transport from both endpoints of each intersected support and intersect
    the results with its invariant. Return None when any possible requested
    time is uncovered. The output retains the separate supported parts.
    """
    first, last = _exact_band(time_band)
    previous_end = None
    previous_closing = None
    reached = first
    parts = []
    for slab in slabs:
        start, end = _exact(slab.start), _exact(slab.end)
        require(start < end and (previous_end is None or previous_end <= start), "POINT_TRACE_SLAB_ORDER")
        opening, closing, rate, invariant = map(_exact_band, (slab.opening, slab.closing, slab.rate, slab.invariant))
        if start == previous_end:
            require(max(previous_closing[0], opening[0]) <= min(previous_closing[1], opening[1]),
                    "POINT_TRACE_DISAGREES_AT_JOIN")
        previous_end, previous_closing = end, closing
        lower, upper = max(first, start), min(last, end)
        if lower > upper:
            continue
        if lower > reached:
            return None
        lo, hi = _transport(opening, closing, rate, invariant, start, end, lower, upper)
        parts.append((lower, upper, lo, hi))
        reached = max(reached, upper)
    if not parts or reached < last:
        return None
    return PointProjection((min(lo for _, _, lo, _ in parts), max(hi for _, _, _, hi in parts)), tuple(parts))
