"""Bound threshold attainment and level contacts under a uniform Lipschitz cap."""

from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require

Interval = tuple[Fraction, Fraction]


@dataclass(frozen=True)
class Attainment:
    status: str
    earliest_possible: Fraction | None = None
    latest_guaranteed: Fraction | None = None


@dataclass(frozen=True)
class DirectedTransition:
    direction: str
    anchors: Interval


@dataclass(frozen=True)
class ThresholdStudy:
    first: Attainment
    possible_contact_windows: tuple[Interval, ...] | None
    guaranteed_transitions: tuple[DirectedTransition, ...]


def first_attainment(times: tuple[Fraction, ...], values: tuple[Interval, ...], rate: Fraction,
                      threshold: Interval, *, budget: Budget | None = None) -> Attainment:
    """Enclose first inclusive attainment on the sampled span.

    The threshold is fixed over the span and the caller warrants the rate cap.
    """
    budget = budget or Budget()
    lower, upper = _tightened(times, values, rate, threshold, budget)
    return _first_attainment(times, lower, upper, rate, threshold, budget)


def threshold_study(times: tuple[Fraction, ...], values: tuple[Interval, ...], rate: Fraction,
                    threshold: Interval, *, budget: Budget | None = None) -> ThresholdStudy:
    """Study equality contacts and guaranteed directed transitions on the same support.

    Each contact time is feasible for some signal and fixed threshold in their
    admitted sets. Different times can require different signals or thresholds.
    A transition bracket has opposite strict endpoint signs for every admitted
    signal and threshold. Multiple contacts within a bracket remain possible.
    """
    budget = budget or Budget()
    lower, upper = _tightened(times, values, rate, threshold, budget)
    first = _first_attainment(times, lower, upper, rate, threshold, budget)
    if first.status == "INCOMPATIBLE_POINTS":
        return ThresholdStudy(first, None, ())
    contacts = _contact_windows(times, lower, upper, rate, threshold, budget)
    transitions = _guaranteed_transitions(times, lower, upper, threshold, budget)
    return ThresholdStudy(first, tuple(contacts), tuple(transitions))


def _tightened(times, values, rate, threshold, budget):
    require(type(rate) is Fraction and rate >= 0 and len(times) == len(values) >= 2,
            "LIPSCHITZ_ATTAINMENT_SHAPE")
    require(all(type(t) is Fraction for t in times) and all(a < b for a, b in zip(times, times[1:])),
            "LIPSCHITZ_ATTAINMENT_TIME_ORDER")
    for band in (*values, threshold):
        require(type(band) is tuple and len(band) == 2 and all(type(x) is Fraction for x in band)
                and band[0] <= band[1], "LIPSCHITZ_ATTAINMENT_INTERVAL")
        for bound in band:
            budget.fraction(bound)
    budget.fraction(rate)
    spans = [budget.fraction(rate * budget.fraction(b - a)) for a, b in zip(times, times[1:])]
    lower, upper = map(list, zip(*values, strict=True))
    for i, span in enumerate(spans, 1):
        budget.tick()
        lower[i] = max(lower[i], budget.fraction(lower[i - 1] - span))
        upper[i] = min(upper[i], budget.fraction(upper[i - 1] + span))
    for i in range(len(spans) - 1, -1, -1):
        budget.tick()
        lower[i] = max(lower[i], budget.fraction(lower[i + 1] - spans[i]))
        upper[i] = min(upper[i], budget.fraction(upper[i + 1] + spans[i]))
    return lower, upper


def _first_attainment(times, lower, upper, rate, threshold, budget):
    if any(a > b for a, b in zip(lower, upper, strict=True)):
        return Attainment("INCOMPATIBLE_POINTS")
    if upper[0] >= threshold[0]:
        return Attainment("ANCHOR_NOT_DEFINITELY_LOW", times[0])
    if rate == 0:
        return Attainment("NO_ATTAINMENT")

    possible = None
    for i, (left, right) in enumerate(zip(times, times[1:])):
        budget.tick()
        if possible is None:
            enter = max(left, budget.fraction(left + budget.fraction((threshold[0] - upper[i]) / rate)))
            leave = min(right, budget.fraction(right - budget.fraction((threshold[0] - upper[i + 1]) / rate)))
            if enter <= leave:
                possible = enter
        if lower[i + 1] >= threshold[1]:
            guaranteed = max(left, budget.fraction(right - budget.fraction((lower[i + 1] - threshold[1]) / rate)))
            require(possible is not None and possible <= guaranteed, "LIPSCHITZ_ATTAINMENT_ORDER")
            return Attainment("ATTAINMENT_ENCLOSED", possible, guaranteed)
    if possible is None:
        return Attainment("NO_ATTAINMENT")
    return Attainment("ATTAINMENT_UNRESOLVED", possible)


def _contact_windows(times, lower, upper, rate, threshold, budget):
    threshold_lo, threshold_hi = threshold
    if rate == 0:
        intersects = lower[0] <= threshold_hi and threshold_lo <= upper[0]
        return [(times[0], times[-1])] if intersects else []

    windows = []
    for i, (left, right) in enumerate(zip(times, times[1:])):
        budget.tick()
        left_gap = max(Fraction(0), lower[i] - threshold_hi, threshold_lo - upper[i])
        right_gap = max(Fraction(0), lower[i + 1] - threshold_hi, threshold_lo - upper[i + 1])
        enter = budget.fraction(left + budget.fraction(budget.fraction(left_gap) / rate))
        leave = budget.fraction(right - budget.fraction(budget.fraction(right_gap) / rate))
        if enter > leave:
            continue
        if windows and enter == windows[-1][1]:
            windows[-1] = (windows[-1][0], leave)
        else:
            windows.append((enter, leave))
    return windows


def _guaranteed_transitions(times, lower, upper, threshold, budget):
    threshold_lo, threshold_hi = threshold
    previous_sign, previous_time = None, None
    transitions = []
    for time, lo, hi in zip(times, lower, upper, strict=True):
        budget.tick()
        sign = "low" if hi < threshold_lo else "high" if lo > threshold_hi else None
        if sign is None:
            continue
        if previous_sign is not None and previous_sign != sign:
            direction = "upward" if sign == "high" else "downward"
            transitions.append(DirectedTransition(direction, (previous_time, time)))
        previous_sign, previous_time = sign, time
    return transitions
