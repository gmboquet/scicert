"""Enumerate the full sample roster in a history window with uncertain clocks."""

from dataclasses import dataclass

from ..core.budget import Budget
from ..core.errors import require


@dataclass(frozen=True)
class HistorySample:
    label_us: int
    earliest_us: int
    latest_us: int


def history_sample_supports(sample_origin_us, period_us, issue_bounds_us, gauge_offset_us, lookback_us, *, budget=None):
    """Return every lattice label that can lie in the closed history window.

    Each support contains just the possible times of that label that can
    participate in history. Availability checks must separately consider
    the entire original measurement support and its receipt clock.
    """
    budget = budget or Budget()
    first_issue, last_issue = issue_bounds_us
    early_offset, late_offset = gauge_offset_us
    require(all(type(q) is int for q in (sample_origin_us, period_us, lookback_us, first_issue, last_issue,
                                         early_offset, late_offset)), "HISTORY_CLOCK_EXACT_INPUT")
    require(period_us > 0 and lookback_us > 0 and first_issue <= last_issue and early_offset <= late_offset,
            "HISTORY_CLOCK_BOUNDS")
    earliest_history = first_issue - lookback_us
    earliest_label, latest_label = earliest_history - late_offset, last_issue - early_offset
    first = -((sample_origin_us - earliest_label) // period_us)
    last = (latest_label - sample_origin_us) // period_us
    require(last - first + 1 <= budget.limits.objects, "RESOURCE_LIMIT", "History sample roster exceeds its object budget")
    samples = []
    for index in range(first, last + 1):
        budget.tick()
        label = sample_origin_us + index * period_us
        samples.append(HistorySample(label, max(label + early_offset, earliest_history),
                                     min(label + late_offset, last_issue)))
    return tuple(samples)
