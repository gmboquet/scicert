"""Exact bounded increments of calibrated cumulative counters."""

from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require

Interval = tuple[Fraction, Fraction]


def cumulative_increment(
    opening: Fraction,
    closing: Fraction,
    gain: Interval,
    opening_error: Interval,
    closing_error: Interval,
    *,
    budget: Budget | None = None,
) -> Interval:
    """Apply one positive gain and a common additive zero to both readings.

    The common zero cancels. Each supplied signed error bounds all remaining
    endpoint effects, including any calibration, support and clock allowance.
    """
    require(type(opening) is Fraction and type(closing) is Fraction and opening <= closing,
            "CUMULATIVE_COUNTER_ORDER")
    budget = budget or Budget()
    for band in (gain, opening_error, closing_error):
        require(type(band) is tuple and len(band) == 2 and all(type(value) is Fraction for value in band)
                and band[0] <= band[1], "CUMULATIVE_COUNTER_BAND")
        for edge in band:
            budget.fraction(edge)
    require(gain[0] > 0, "CUMULATIVE_COUNTER_GAIN")
    budget.fraction(opening)
    budget.fraction(closing)
    counted = budget.fraction(closing - opening)
    return (budget.fraction(gain[0] * counted + closing_error[0] - opening_error[1]),
            budget.fraction(gain[1] * counted + closing_error[1] - opening_error[0]))
