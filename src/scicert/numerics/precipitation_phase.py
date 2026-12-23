"""Bound precipitation-weighted phase from clocked temperature envelopes."""

from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require

Interval = tuple[Fraction, Fraction]


@dataclass(frozen=True)
class PhaseSupport:
    start: Fraction
    end: Fraction
    fraction: Interval


@dataclass(frozen=True)
class PhaseEnclosure:
    nominal: Fraction
    fraction: Interval
    supports: tuple[PhaseSupport, ...]


def enclose_precipitation_phase(
    duration: Fraction,
    opening: Interval,
    closing: Interval,
    max_temperature_rate: Fraction,
    cold: Fraction,
    warm: Fraction,
    precipitation: Interval,
    *,
    max_precipitation_rate: Fraction | None = None,
    max_support: Fraction | None = None,
    budget: Budget | None = None,
) -> PhaseEnclosure:
    """Use pointwise thermal bounds for precipitation of unknown timing.

    A finite precipitation-rate limit is optional. When supplied, its
    capacity in each sealed time support limits how much precipitation can
    be assigned to the most extreme phases. The nominal uses uniform timing
    and a feasible straight-line temperature trajectory.
    """
    budget = budget or Budget()
    require(all(type(x) is Fraction for x in (duration, max_temperature_rate, cold, warm))
            and duration > 0 and max_temperature_rate >= 0 and cold < warm, "PRECIPITATION_PHASE_SUPPORT")
    for interval in (opening, closing, precipitation):
        require(type(interval) is tuple and len(interval) == 2 and all(type(x) is Fraction for x in interval)
                and interval[0] <= interval[1], "PRECIPITATION_PHASE_INTERVAL")
        for edge in interval:
            budget.fraction(edge)
    require(precipitation[0] >= 0 and (max_precipitation_rate is None or
            (type(max_precipitation_rate) is Fraction and max_precipitation_rate >= 0
             and precipitation[1] <= max_precipitation_rate * duration)), "PRECIPITATION_PHASE_RATE_CAPACITY")
    require(max_support is None or type(max_support) is Fraction and max_support > 0, "PRECIPITATION_PHASE_PARTITION")
    for value in (duration, max_temperature_rate, cold, warm, max_precipitation_rate, max_support):
        if value is not None:
            budget.fraction(value)
    rate = max_temperature_rate
    allowance = budget.fraction(rate * duration)
    initial_low = max(opening[0], closing[0] - allowance)
    initial_high = min(opening[1], closing[1] + allowance)
    require(initial_low <= initial_high, "PRECIPITATION_PHASE_CONTRADICTORY_TEMPERATURE")
    initial_nominal = budget.fraction((initial_low + initial_high) / 2)
    nominal_low = max(closing[0], initial_nominal - allowance)
    nominal_high = min(closing[1], initial_nominal + allowance)
    end_nominal = budget.fraction((nominal_low + nominal_high) / 2)
    nominal_slope = budget.fraction((end_nominal - initial_nominal) / duration)

    def phase(temperature):
        return max(Fraction(0), min(Fraction(1), budget.fraction((warm - temperature) / (warm - cold))))

    lower_lines = ((opening[0], -rate), (budget.fraction(closing[0] - allowance), rate))
    upper_lines = ((opening[1], rate), (budget.fraction(closing[1] + allowance), -rate))
    cuts = {Fraction(0), duration}

    def mark(start_a, slope_a, start_b, slope_b):
        if slope_a != slope_b:
            crossing = budget.fraction((start_b - start_a) / (slope_a - slope_b))
            if 0 < crossing < duration:
                cuts.add(crossing)

    mark(*lower_lines[0], *lower_lines[1])
    mark(*upper_lines[0], *upper_lines[1])
    for intercept, slope in (*lower_lines, *upper_lines, (initial_nominal, nominal_slope)):
        for threshold in (cold, warm):
            mark(intercept, slope, threshold, Fraction(0))
    if max_support is not None:
        count = -(-duration // max_support)
        require(count <= budget.limits.objects, "PRECIPITATION_PHASE_PARTITION_LIMIT")
        cuts.update(budget.fraction(i * max_support) for i in range(1, count))

    def at(time):
        lower = max(budget.fraction(intercept + slope * time) for intercept, slope in lower_lines)
        upper = min(budget.fraction(intercept + slope * time) for intercept, slope in upper_lines)
        return phase(upper), phase(lower), phase(initial_nominal + nominal_slope * time)

    points = [(t, *at(t)) for t in sorted(cuts)]
    supports, nominal_integral = [], Fraction(0)
    for (a, low_a, high_a, n_a), (b, low_b, high_b, n_b) in zip(points, points[1:]):
        supports.append(PhaseSupport(a, b, (min(low_a, low_b), max(high_a, high_b))))
        nominal_integral = budget.fraction(nominal_integral + (b - a) * (n_a + n_b) / 2)

    minimum = precipitation[0]
    if minimum and max_precipitation_rate is not None:
        def allocate(side):
            remaining, solid = minimum, Fraction(0)
            ordered = sorted(supports, key=lambda row: row.fraction[side], reverse=bool(side))
            for row in ordered:
                volume = min(remaining, budget.fraction((row.end - row.start) * max_precipitation_rate))
                solid = budget.fraction(solid + volume * row.fraction[side])
                remaining -= volume
                if not remaining:
                    break
            return budget.fraction(solid / minimum)
        image = allocate(0), allocate(1)
    else:
        image = min(row.fraction[0] for row in supports), max(row.fraction[1] for row in supports)
    nominal = budget.fraction(nominal_integral / duration)
    require(image[0] <= nominal <= image[1], "PRECIPITATION_PHASE_NOMINAL")
    return PhaseEnclosure(nominal, image, tuple(supports))
