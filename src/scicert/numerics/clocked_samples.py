"""Exact whole-support enclosures for values acquired with uncertain clocks."""

from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require

Interval = tuple[Fraction, Fraction]


@dataclass(frozen=True)
class ClockedSample:
    value: Interval
    time: Interval


def _distance(left: Interval, right: Interval) -> Fraction:
    return max(abs(left[0] - right[1]), abs(left[1] - right[0]))


def _check_intervals(intervals, budget):
    for interval in intervals:
        require(type(interval) is tuple and len(interval) == 2
                and all(type(edge) is Fraction for edge in interval) and interval[0] <= interval[1],
                "CLOCKED_SAMPLE_INTERVAL")
        for edge in interval:
            budget.fraction(edge)


def enclose_from_two_samples(
    first: ClockedSample, second: ClockedSample, support: Interval, maximum_rate: Fraction,
    budget: Budget | None = None,
) -> Interval:
    """Enclose one varying quantity within the given support.

    A supplied Lipschitz constant must apply between the support and both
    possible acquisition times. The pairwise gap and band intersection are
    necessary checks for an admissible trajectory.
    """
    budget = budget or Budget()
    require(type(first) is ClockedSample and type(second) is ClockedSample
            and type(maximum_rate) is Fraction and maximum_rate >= 0, "CLOCKED_SAMPLE_DOMAIN")
    _check_intervals((first.value, first.time, second.value, second.time, support), budget)
    budget.fraction(maximum_rate)
    separation = budget.fraction(maximum_rate * _distance(first.time, second.time))
    gap = max(first.value[0] - second.value[1], second.value[0] - first.value[1])
    require(gap <= separation, "CLOCKED_SAMPLE_CONTRADICTION")

    reach_first = budget.fraction(maximum_rate * _distance(first.time, support))
    reach_second = budget.fraction(maximum_rate * _distance(second.time, support))
    lower = max(first.value[0] - reach_first, second.value[0] - reach_second)
    upper = min(first.value[1] + reach_first, second.value[1] + reach_second)
    require(lower <= upper, "CLOCKED_SAMPLE_CONTRADICTION")
    return budget.fraction(lower), budget.fraction(upper)



def transport_forward_from_sample(
    sample: ClockedSample, support: Interval, signed_rate: Interval, budget: Budget | None = None,
) -> Interval:
    """Enclose a later value from a clocked acquisition and a signed rate range.

    The rate must bound the derivative throughout every intervening path.
    Both time intervals use the same clock units and the target follows
    even the latest admissible acquisition.
    """
    budget = budget or Budget()
    require(type(sample) is ClockedSample, "CLOCKED_SAMPLE_DOMAIN")
    _check_intervals((sample.value, sample.time, support, signed_rate), budget)
    first = budget.fraction(support[0] - sample.time[1])
    last = budget.fraction(support[1] - sample.time[0])
    require(first >= 0, "CLOCKED_SAMPLE_FORWARD_SUPPORT")
    displacements = tuple(budget.fraction(elapsed * rate) for elapsed in (first, last) for rate in signed_rate)
    return (budget.fraction(sample.value[0] + min(displacements)),
            budget.fraction(sample.value[1] + max(displacements)))
