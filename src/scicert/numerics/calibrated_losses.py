"""Exact paired mean absolute loss under a common offset and local boxes."""

from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require


def _row_curve(common, reading, old, new, exact):
    """Lower envelope. Both forecasts see one actual observation.

    Minimize dist(y, old) - max(y-d, e-y) over y in [l+x,h+x].
    Subtracting y-d leaves a nonincreasing function, so use h+x.
    Subtracting e-y leaves a nondecreasing function, so use l+x.
    Between old-interval endpoints shifted by l or h each branch is
    affine. Include any interior branch intersection before summation.
    """
    l, h = reading
    a, b = old
    d, e = new
    start, end = common
    breaks = {start, end}
    for endpoint in old:
        for origin in reading:
            x = exact(endpoint - origin)
            if start < x < end:
                breaks.add(x)

    previous = None
    for x in sorted(breaks):
        lo, hi = exact(l + x), exact(h + x)
        increasing = exact(max(a - lo, 0, lo - b) + lo - e)
        decreasing = exact(max(a - hi, 0, hi - b) - hi + d)
        difference = exact(increasing - decreasing)
        if previous is not None:
            point, value, delta = previous
            if delta < 0 < difference:
                t = exact(-delta / exact(difference - delta))
                yield (exact(point + exact(t * exact(x - point))),
                       exact(value + exact(t * exact(increasing - value))))
        yield x, min(increasing, decreasing)
        previous = x, increasing, difference


def _minimum(common, rows, reverse, work):
    """Accumulate slope changes and sweep once across all labels."""
    exact = work.fraction
    jumps = {}
    initial = Fraction(0)
    for reported, old, new in rows:
        if reverse:
            old, new = new, old
        points = _row_curve(common, reported, old, new, exact)
        previous, value = next(points)
        initial = exact(initial + value)
        slope = Fraction(0)
        for point, next_value in points:
            incoming = exact(exact(next_value - value) / exact(point - previous))
            change = exact(incoming - slope)
            if change:
                jumps[previous] = exact(jumps.get(previous, Fraction(0)) + change)
            previous, value, slope = point, next_value, incoming
    best = value = initial
    previous, end = common
    slope = Fraction(0)
    for point, change in sorted(jumps.items()):
        value = exact(value + exact(exact(point - previous) * slope))
        best = min(best, value)
        slope = exact(slope + change)
        previous = point
    closing = exact(value + exact(exact(end - previous) * slope))
    return exact(min(best, closing) / len(rows))


def common_offset_mean_bounds(common, rows, *, budget=None):
    """Extrema over one offset and the box of remaining uncertainties.

    Each row is (reported including local corrections, old, new). The
    model imposes no probability law and gives no additional cancellation
    to terms lacking a signed common-response statement. Extra dependence
    could shrink the feasible set, so this is still an outer bound for it.
    """
    work = budget or Budget()

    def band(pair):
        require(type(pair) is tuple and len(pair) == 2 and all(type(x) is Fraction for x in pair)
                and work.fraction(pair[0]) <= work.fraction(pair[1]), "CALIBRATED_LOSS_BAND")

    band(common)
    require(type(rows) in (tuple, list) and rows, "CALIBRATED_LOSS_ROWS")
    for row in rows:
        require(type(row) is tuple and len(row) == 3, "CALIBRATED_LOSS_ROWS")
        for bounds in row:
            band(bounds)
    return _minimum(common, rows, False, work), -_minimum(common, rows, True, work)
