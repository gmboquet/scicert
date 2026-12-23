"""Exact signed integral balance on a cut through conservative interfaces."""

from dataclasses import dataclass, replace
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require


ENCLOSED_CUT_RATE = "ENCLOSED_CUT_RATE"
OPEN_CUT_RATE = "OPEN_CUT_RATE"
CONTRADICTED_CUT_RATE = "CONTRADICTED_CUT_RATE"
Interval = tuple[Fraction, Fraction]


@dataclass(frozen=True)
class CutIncrement:
    bounds: tuple[Fraction, Fraction]
    internal: tuple[str, ...]
    boundary: tuple[tuple[str, int], ...]


def _valid_node(value):
    return type(value) is str and 0 < len(value) <= 256


def _band(value, budget):
    require(type(value) in (tuple, list) and len(value) == 2
            and all(type(endpoint) in (int, Fraction) for endpoint in value), "CONSERVATIVE_CUT_BAND")
    lo, hi = (budget.fraction(Fraction(endpoint)) for endpoint in value)
    require(lo <= hi, "CONSERVATIVE_CUT_BAND")
    return lo, hi


def conservative_cut_increment(sources, transfers, *, budget=None):
    """Enclose the increment of the cells named in sources.

    Each source is a signed local increment over the same support. Each
    transfer is one (tail, head, signed amount band) from an immutable
    oriented roster. An unnamed endpoint denotes the exterior. Negative
    transport reverses the nominal direction. A shared internal transport
    cancels algebraically before interval addition. Sources and interfaces
    must share conserved units and support; the caller establishes those
    physical premises.
    """
    budget = budget or Budget()
    require(type(sources) is dict and bool(sources) and type(transfers) is dict
            and len(sources) + len(transfers) <= budget.limits.objects
            and all(map(_valid_node, sources)) and all(map(_valid_node, transfers)), "CONSERVATIVE_CUT_ROSTER")
    lower, upper = Fraction(0), Fraction(0)
    for key in sorted(sources):
        lo, hi = _band(sources[key], budget)
        lower, upper = budget.fraction(lower + lo), budget.fraction(upper + hi)
    internal, boundary = [], []
    for key in sorted(transfers):
        item = transfers[key]
        require(type(item) in (tuple, list) and len(item) == 3, "CONSERVATIVE_CUT_INTERFACE")
        tail, head, amount = item
        require(tail != head and all(node is None or _valid_node(node) for node in (tail, head)),
                "CONSERVATIVE_CUT_INTERFACE")
        lo, hi = _band(amount, budget)
        if tail in sources and head in sources:
            internal.append(key)
        elif head in sources:
            boundary.append((key, 1))
            lower, upper = budget.fraction(lower + lo), budget.fraction(upper + hi)
        elif tail in sources:
            boundary.append((key, -1))
            lower, upper = budget.fraction(lower - hi), budget.fraction(upper - lo)
    return CutIncrement((lower, upper), tuple(internal), tuple(boundary))


@dataclass(frozen=True)
class CutRate:
    duration: Fraction
    inward_coefficient: int
    direct_rate: Interval | None
    other_increment: Interval | None
    endpoint_storage_change: Interval | None
    independent_storage_change: Interval | None
    status: str = OPEN_CUT_RATE
    reason: str | None = None
    storage_change: Interval | None = None
    cut_amount: Interval | None = None
    cut_rate: Interval | None = None
    rate: Interval | None = None
    amount: Interval | None = None


def _meet(left, right, budget):
    budget.tick()
    lo, hi = max(left[0], right[0]), min(left[1], right[1])
    return (lo, hi) if lo <= hi else None


def _difference(left, right, budget):
    return budget.fraction(left[0] - right[1]), budget.fraction(left[1] - right[0])


def conservative_cut_rate(
    direct_rate, other_increment, duration, *, inward_coefficient: int,
    opening_storage=None, closing_storage=None, storage_change=None, budget: Budget | None = None,
) -> CutRate:
    """Combine a direct signed mean rate with conservation on the same window.

    Each band refers to the same physical support and conserved quantity.
    Storage and increments are amounts. The balance equates storage change
    to other increment plus coefficient
    times target amount. Use +1 if the chosen positive target direction
    enters the cut, or -1 if it leaves the cut. The other increment
    includes all remaining signed contributions and can be a CutIncrement.

    Opening and closing storage can supply an endpoint-difference bound.
    An independently admitted storage-change band can also constrain it.
    Use exact zero change for zero storage. The duration is fixed and
    strictly positive, including a window that moves by a common clock
    offset. Missing or incompatible premises retain their disposition.
    """
    work = budget if budget is not None else Budget()
    require(type(duration) in (int, Fraction) and duration > 0, "CONSERVATIVE_CUT_DURATION")
    duration = work.fraction(Fraction(duration))
    require(type(inward_coefficient) is int and inward_coefficient in (-1, 1), "CONSERVATIVE_CUT_DIRECTION")

    if type(other_increment) is CutIncrement:
        other_increment = other_increment.bounds
    direct, other, before, after, independent = (
        None if row is None else _band(row, work)
        for row in (direct_rate, other_increment, opening_storage, closing_storage, storage_change)
    )
    endpoints = None if before is None or after is None else _difference(after, before, work)
    base = CutRate(duration, inward_coefficient, direct, other, endpoints, independent)
    if endpoints is None:
        change = independent
    elif independent is None:
        change = endpoints
    else:
        change = _meet(endpoints, independent, work)
        if change is None:
            return replace(base, status=CONTRADICTED_CUT_RATE, reason="STORAGE_CHANGE_CONTRADICTION")
    if change is None:
        return replace(base, reason="MISSING_STORAGE_CHANGE")
    base = replace(base, storage_change=change)
    if other is None:
        return replace(base, reason="MISSING_OTHER_INCREMENT")

    lo, hi = _difference(change, other, work)
    cut_amount = (lo, hi) if inward_coefficient == 1 else (-hi, -lo)
    cut_rate = tuple(work.fraction(value / duration) for value in cut_amount)
    base = replace(base, cut_amount=cut_amount, cut_rate=cut_rate)
    if direct is None:
        return replace(base, reason="MISSING_DIRECT_RATE")
    rate = _meet(direct, cut_rate, work)
    if rate is None:
        return replace(base, status=CONTRADICTED_CUT_RATE, reason="DIRECT_RATE_DISJOINT_FROM_CUT")
    amount = tuple(work.fraction(value * duration) for value in rate)
    return replace(base, status=ENCLOSED_CUT_RATE, rate=rate, amount=amount)
