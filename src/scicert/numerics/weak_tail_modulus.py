"""Signed bounds on a sharp suffix inventory from a smoothed weak balance."""

from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require
from .dyadic_sqrt import sqrt_dyadic_hull

Exact = int | Fraction


@dataclass(frozen=True)
class SharpTailDifference:
    """Bounds on the final-minus-initial sharp inventory and their components."""

    lower: Fraction
    upper: Fraction
    smoothed_balance_bound: Fraction
    before_strip_error: Fraction
    after_strip_error: Fraction


def _nonnegative(value: Exact, work: Budget) -> Fraction:
    require(type(value) in (int, Fraction), "WEAK_TAIL_MODULUS_RATIONAL",
            "Expected an exact integer or fraction")
    value = Fraction(value)
    require(max(value.numerator.bit_length(), value.denominator.bit_length())
            <= work.limits.input_integer_bits,
            "INTEGER_LIMIT", "A weak-tail modulus operand exceeds the integer input limit")
    require(value >= 0, "WEAK_TAIL_MODULUS_DOMAIN", "Expected nonnegative bounds")
    return work.fraction(value)



def weighted_transport_work_bound(
    squared_defect: Exact,
    speed_moment: Exact,
    *,
    sqrt_bits: int = 32,
    budget: Budget | None = None,
) -> Fraction:
    """Enclose an absolute weighted transport sum by Cauchy–Schwarz.

    The first operand bounds the sum of weighted squared signed defects.
    The second bounds the squared test-weight differences in the dual
    weights, on the same support. For faces, space and time measures enter
    both operands. A zero-weight face must have zero defect or be handled
    separately. Neither operand has to be an attained value.
    """
    work = budget if budget is not None else Budget()
    defect = _nonnegative(squared_defect, work)
    moment = _nonnegative(speed_moment, work)
    squared = work.fraction(defect * moment)
    return sqrt_dyadic_hull(squared, squared, bits=sqrt_bits, budget=work)[1]


def sharp_tail_difference_bound(
    before_strip_l2_squared: Exact,
    after_strip_l2_squared: Exact,
    cross_section_length: Exact,
    transport_work: Exact,
    source_volume: Exact,
    radius: Exact,
    *,
    sqrt_bits: int = 32,
    budget: Budget | None = None,
) -> SharpTailDifference:
    """Enclose the signed change in the sharp suffix on a common footprint.

    The smoothed test rises linearly from zero at the cut to one at distance
    radius toward the suffix. The squared difference between the sharp and
    smoothed weighting integrates to at most cross_section_length * radius / 3.
    Cross-section length bounds every slice in that strip. The two L² inputs
    bound the spatial integrals of squared nonnegative density at the two
    times. They may bound the whole footprint instead of only the strip.

    The weak balance supplies transport_work as an absolute carrier integral
    before multiplying by the slope 1/radius, and source_volume as a bound
    on the magnitude of weighted sources and any independent edge input.
    The caller must establish these premises on the same space-time support.
    Since the test lies below the sharp indicator, the opening strip adds
    error only to the lower bound, and the closing strip only to the upper
    bound. Square-root error is rounded outward on a dyadic grid in the
    inventory units.
    """
    work = budget if budget is not None else Budget()
    before, after, width, transport, sources, radius = (
        _nonnegative(value, work) for value in (
            before_strip_l2_squared, after_strip_l2_squared, cross_section_length,
            transport_work, source_volume, radius,
        )
    )
    require(radius > 0, "WEAK_TAIL_MODULUS_RADIUS", "Expected a positive taper radius")
    squared_weight = work.fraction(width * radius / 3)
    smoothed = work.fraction(work.fraction(transport / radius) + sources)

    def strip_error(bound: Fraction) -> Fraction:
        squared = work.fraction(bound * squared_weight)
        return sqrt_dyadic_hull(squared, squared, bits=sqrt_bits, budget=work)[1]

    opening_error, closing_error = strip_error(before), strip_error(after)
    return SharpTailDifference(
        work.fraction(-smoothed - opening_error),
        work.fraction(smoothed + closing_error),
        smoothed,
        opening_error,
        closing_error,
    )
