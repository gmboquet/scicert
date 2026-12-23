"""Exact joint assessment of two successive gains under one scalar reading."""

from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require

Exact = int | Fraction
Interval = tuple[Fraction, Fraction]
ALL_READINGS_GAIN = "ALL_READINGS_GAIN"
NO_JOINT_GAIN = "NO_JOINT_GAIN"
READING_DEPENDENT = "READING_DEPENDENT"


@dataclass(frozen=True)
class SuccessiveLossBounds:
    interval: Interval
    minimum_reading: Fraction
    maximum_reading: Fraction
    first_transition: Interval
    second_transition: Interval

    @property
    def status(self) -> str:
        """Classify strict improvement in both transitions at the same reading."""
        lower, upper = self.interval
        if lower > 0:
            return ALL_READINGS_GAIN
        if upper <= 0:
            return NO_JOINT_GAIN
        return READING_DEPENDENT


def successive_absolute_loss_bounds(
    coarse: Exact,
    middle: Exact,
    fine: Exact,
    observed: tuple[Exact, Exact],
    *,
    budget: Budget | None = None,
) -> SuccessiveLossBounds:
    """Return the sharp range of the smaller of two signed absolute-loss gains.

    Both gains evaluate their predictions against the same admitted reading.
    Subdivide its closed interval at the three forecasts. The gains are
    affine on each resulting segment. Their minimum is affine from each
    endpoint to the crossing, when one lies in the segment. The returned
    extrema witnesses are feasible readings, using the smallest in a tie.
    The individual transition ranges use the same interval.
    """
    work = budget if budget is not None else Budget()
    require(type(observed) is tuple and len(observed) == 2,
            "SUCCESSIVE_ABSOLUTE_LOSS_DOMAIN", "Expected a closed reading interval")
    supplied = (coarse, middle, fine, *observed)
    require(all(type(value) in (int, Fraction) for value in supplied),
            "SUCCESSIVE_ABSOLUTE_LOSS_RATIONAL", "Expected exact integer or fraction inputs")
    coarse, middle, fine, lower, upper = map(work.fraction, map(Fraction, supplied))
    require(lower <= upper, "SUCCESSIVE_ABSOLUTE_LOSS_DOMAIN", "Reading interval is reversed")

    forecasts = (coarse, middle, fine)
    knots = sorted({lower, upper} | {value for value in forecasts if lower < value < upper})
    at_knots = []
    for reading in knots:
        coarse_loss, middle_loss, fine_loss = (work.fraction(abs(reading - value)) for value in forecasts)
        first = work.fraction(coarse_loss - middle_loss)
        second = work.fraction(middle_loss - fine_loss)
        at_knots.append((reading, first, second))

    candidates = [(min(first, second), reading) for reading, first, second in at_knots]
    for left, right in zip(at_knots, at_knots[1:]):
        x_left, first_left, second_left = left
        x_right, first_right, second_right = right
        gap_left = work.fraction(first_left - second_left)
        gap_right = work.fraction(first_right - second_right)
        if gap_left < 0 < gap_right or gap_right < 0 < gap_left:
            gap_change = work.fraction(gap_left - gap_right)
            fraction = work.fraction(gap_left / gap_change)
            segment_length = work.fraction(x_right - x_left)
            gain_change = work.fraction(first_right - first_left)
            reading = work.fraction(x_left + work.fraction(segment_length * fraction))
            gain = work.fraction(first_left + work.fraction(gain_change * fraction))
            candidates.append((gain, reading))

    require(len(candidates) <= work.limits.objects,
            "RESOURCE_LIMIT", "Reading candidates exceed the object limit")
    minimum, minimum_reading = min(candidates)
    maximum, maximum_reading = max(candidates, key=lambda candidate: (candidate[0], -candidate[1]))
    first_gains = [first for _, first, _ in at_knots]
    second_gains = [second for _, _, second in at_knots]
    return SuccessiveLossBounds(
        (minimum, maximum), minimum_reading, maximum_reading,
        (min(first_gains), max(first_gains)), (min(second_gains), max(second_gains)),
    )
