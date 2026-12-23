from fractions import Fraction
from ..core.errors import require
from ..core.budget import Budget


def hoeffding_exponent(count, width, radius, budget):
    """Compute the exponent for a fixed sample with an already validated width."""
    scaled_radius = budget.fraction(Fraction(radius, width))
    squared = budget.fraction(scaled_radius**2)
    return budget.fraction(2 * count * squared)


def exp_lower(z, degree, lower, budget=None):
    budget = budget or Budget()
    require(type(z) in (int, Fraction) and type(lower) in (int, Fraction), 'EXP_RATIONAL_TYPE')
    require(z >= 0, 'EXP_ARGUMENT_RANGE')
    require(type(degree) is int and 0 <= degree <= 4096, 'EXP_DEGREE')
    z = budget.fraction(Fraction(z))
    lower = budget.fraction(Fraction(lower))
    term = total = Fraction(1)
    for k in range(1, degree + 1):
        term = budget.fraction(term * z / k)
        total = budget.fraction(total + term)
    require(total >= lower, 'TAIL_WITNESS')
    return total
