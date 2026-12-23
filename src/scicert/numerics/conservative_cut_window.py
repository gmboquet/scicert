"""Exact shared-clock cut windows on a linearly reconstructed stock path."""

from bisect import bisect_right
from dataclasses import dataclass, replace
from fractions import Fraction

from ..core.errors import require
from .conservative_cut import CONTRADICTED_CUT_RATE, CutRate, _band, conservative_cut_rate
from .translated_support import ConstantSupportSeries

ENCLOSED_CUT_WINDOW = "ENCLOSED_CUT_WINDOW"
OPEN_CUT_WINDOW = "OPEN_CUT_WINDOW"
CONTRADICTED_CUT_WINDOW = "CONTRADICTED_CUT_WINDOW"
ZERO = Fraction(0)
ONE = Fraction(1)
Interval = tuple[Fraction, Fraction]


@dataclass(frozen=True)
class CutWindow:
    start: Fraction
    end: Fraction
    offset: Interval
    nominal_offset: Fraction
    inward_coefficient: int
    status: str = OPEN_CUT_WINDOW
    reason: str | None = None
    offsets: tuple[Fraction, ...] = ()
    nominal: Fraction | None = None
    direct_rate: Interval | None = None
    cut_rate: Interval | None = None
    rate: Interval | None = None
    amount: Interval | None = None
    storage_change: Interval | None = None
    other_increment: Interval | None = None
    minus_reference: Interval | None = None
    contradiction_offset: Fraction | None = None
    contradiction: CutRate | None = None


@dataclass(frozen=True)
class _Branch:
    closure: CutRate
    reference: Fraction | None


def _exact(value, work):
    require(type(value) in (int, Fraction), "CONSERVATIVE_WINDOW_EXACT")
    return work.fraction(Fraction(value))


def _zero_inside(a, b, f_a, f_b, work):
    if f_a < 0 < f_b or f_b < 0 < f_a:
        return work.fraction(a + (b - a) * work.fraction(f_a / (f_a - f_b)))
    return None


def _hull(bands):
    values = tuple(bands)
    return min(lo for lo, _ in values), max(hi for _, hi in values)


class ConservativeCutSeries:
    """Bind common stock knots, direct target and all other inward rates.

    The rate series share exact clock edges and one Budget. Supply a
    stock band at each edge for an affine stock interpolation on the
    slabs. Each knot represents the same inventory for both uses of that
    edge. The caller authenticates the physical cut and stock identity.

    The optional reference is an exact point rate per slab in the
    target direction. Its difference is evaluated at the same offset as
    the enclosed target rate. The numerical result has the scope of the
    supplied interpolation, rate bands and complete means.
    """

    def __init__(self, target, other, stocks, *, inward_coefficient: int, reference=None):
        require(type(other) is ConstantSupportSeries, "CONSERVATIVE_WINDOW_OTHER_SERIES")
        work = other.budget
        require(target is None or (type(target) is ConstantSupportSeries and target.edges == other.edges
                                   and target.budget is work), "CONSERVATIVE_WINDOW_COMMON_SERIES")
        require(type(inward_coefficient) is int and inward_coefficient in (-1, 1), "CONSERVATIVE_CUT_DIRECTION")
        require(type(stocks) in (tuple, list) and len(stocks) == len(other.edges), "CONSERVATIVE_WINDOW_STOCK_ROSTER")
        require(len(stocks) <= work.limits.objects, "RESOURCE_LIMIT", "Conservative stock knot roster")
        self.target, self.other, self.edges, self.budget = target, other, other.edges, work
        self.stocks = tuple(_band(row, work) for row in stocks)
        self.inward_coefficient = inward_coefficient
        self.reference = None
        if reference is not None:
            require(type(reference) in (tuple, list) and len(reference) == len(other.points),
                    "CONSERVATIVE_WINDOW_REFERENCE_ROSTER")
            points = tuple(_exact(value, work) for value in reference)
            self.reference = ConstantSupportSeries(self.edges, points, tuple((q, q) for q in points), budget=work)

    def _stock_weights(self, at):
        i = bisect_right(self.edges, at) - 1
        if at == self.edges[i]:
            return {i: ONE}
        left, right = self.edges[i], self.edges[i + 1]
        part = self.budget.fraction((at - left) / (right - left))
        return {i: self.budget.fraction(ONE - part), i + 1: part}

    def _stock_coefficients(self, start, end):
        coefficients = self._stock_weights(end)
        for knot, value in self._stock_weights(start).items():
            coefficients[knot] = self.budget.fraction(coefficients.get(knot, ZERO) - value)
        return coefficients

    def _stock_change(self, start, end):
        lower, upper = ZERO, ZERO
        for knot, scale in self._stock_coefficients(start, end).items():
            lo, hi = self.stocks[knot]
            if scale < 0:
                lo, hi = hi, lo
            lower = self.budget.fraction(lower + self.budget.fraction(scale * lo))
            upper = self.budget.fraction(upper + self.budget.fraction(scale * hi))
        return lower, upper

    def _stock_switches(self, start, end, offsets):
        points = set(offsets)
        coefficients = [self._stock_coefficients(start + at, end + at) for at in offsets]
        for a, b, left, right in zip(offsets[:-1], offsets[1:], coefficients[:-1], coefficients[1:], strict=True):
            for knot in left.keys() | right.keys():
                at = _zero_inside(a, b, left.get(knot, ZERO), right.get(knot, ZERO), self.budget)
                if at is not None:
                    points.add(at)
        return tuple(sorted(points))

    def _branch(self, start, end, duration):
        other = self.other.integral(start, end)
        direct = None if self.target is None else self.target.integral(start, end)
        require(other is not None and (self.target is None or direct is not None), "CONSERVATIVE_WINDOW_CLOCK")
        direct_rate = None if direct is None else tuple(self.budget.fraction(v / duration) for v in direct.bounds)
        closure = conservative_cut_rate(
            direct_rate, other.bounds, duration, inward_coefficient=self.inward_coefficient,
            storage_change=self._stock_change(start, end), budget=self.budget,
        )
        reference = None if self.reference is None else self.reference.integral(start, end)
        reference_rate = None if reference is None else self.budget.fraction(reference.nominal / duration)
        return _Branch(closure, reference_rate)

    def _rate_switches(self, branches, offsets):
        if self.target is None:
            return ()
        points = set()
        for a, b in zip(offsets[:-1], offsets[1:], strict=True):
            left, right = branches[a].closure, branches[b].closure
            for i in (0, 1):
                f_a = self.budget.fraction(left.direct_rate[i] - left.cut_rate[i])
                f_b = self.budget.fraction(right.direct_rate[i] - right.cut_rate[i])
                at = _zero_inside(a, b, f_a, f_b, self.budget)
                if at is not None:
                    points.add(at)
        return tuple(sorted(points))

    def mean(self, start, end, offset, nominal=ZERO) -> CutWindow:
        """Enclose the signed mean over a window translated by one shared offset."""
        work = self.budget
        start, end, nominal = (_exact(value, work) for value in (start, end, nominal))
        offset = _band(offset, work)
        require(start < end and offset[0] <= nominal <= offset[1], "CONSERVATIVE_WINDOW_CLOCK")
        base = CutWindow(start, end, offset, nominal, self.inward_coefficient)
        offsets = self.other.clock_breakpoints(start, end, offset, nominal)
        if offsets is None:
            return replace(base, reason="OUTSIDE_SHARED_SUPPORT")
        if self.target is not None:
            target_offsets = self.target.clock_breakpoints(start, end, offset, nominal)
            require(target_offsets is not None, "CONSERVATIVE_WINDOW_CLOCK")
            offsets = tuple(sorted(set(offsets) | set(target_offsets)))

        # Between these breakpoints the stock change is affine, including
        # a change in sign of the coefficient for a shared knot.
        offsets = self._stock_switches(start, end, offsets)
        require(len(offsets) <= work.limits.objects, "RESOURCE_LIMIT", "Conservative clock partition")
        duration = work.fraction(end - start)
        branches = {}
        for at in offsets:
            branch = self._branch(work.fraction(start + at), work.fraction(end + at), duration)
            branches[at] = branch
            if branch.closure.status == CONTRADICTED_CUT_RATE:
                return replace(base, status=CONTRADICTED_CUT_WINDOW, reason=branch.closure.reason,
                               offsets=offsets, contradiction_offset=at, contradiction=branch.closure)

        # Independent direct and cut endpoints are affine on each part.
        # Their max/min can attain the window extrema at an interior switch.
        switches = self._rate_switches(branches, offsets)
        require(len(branches) + len(switches) <= work.limits.objects, "RESOURCE_LIMIT", "Cut rate switch count")
        for at in switches:
            branch = self._branch(work.fraction(start + at), work.fraction(end + at), duration)
            require(branch.closure.status != CONTRADICTED_CUT_RATE, "CONSERVATIVE_WINDOW_AFFINE_CLOSURE")
            branches[at] = branch
        closures = tuple(branch.closure for branch in branches.values())
        base = replace(base, offsets=tuple(sorted(branches)),
                       storage_change=_hull(row.storage_change for row in closures),
                       other_increment=_hull(row.other_increment for row in closures),
                       cut_rate=_hull(row.cut_rate for row in closures))
        if self.target is None:
            return replace(base, reason="MISSING_DIRECT_RATE")

        probe = self.target.integral(work.fraction(start + nominal), work.fraction(end + nominal))
        differences = None
        if self.reference is not None:
            differences = _hull(tuple(work.fraction(edge - branch.reference) for edge in branch.closure.rate)
                                for branch in branches.values())
        return replace(base, status=ENCLOSED_CUT_WINDOW,
                       nominal=work.fraction(probe.nominal / duration),
                       direct_rate=_hull(row.direct_rate for row in closures),
                       rate=_hull(row.rate for row in closures), amount=_hull(row.amount for row in closures),
                       minus_reference=differences)
