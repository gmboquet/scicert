"""Exact outward bounds for square roots on a chosen dyadic grid."""

from fractions import Fraction
from math import isqrt

from ..core.budget import Budget
from ..core.errors import require


def sqrt_dyadic_hull(lower, upper, *, bits, budget=None):
    """Return the outer dyadic endpoints of sqrt([lower, upper]).

    The endpoints use grid spacing 2**(-bits). Each endpoint rounds
    only in its prescribed outward direction. Exact grid points stay
    exact, including zero.
    """
    work = budget or Budget()
    require(type(bits) is int and bits >= 0, "DYADIC_SQRT_RESOLUTION")
    require(2 * bits < work.limits.arithmetic_bits, "ARITHMETIC_LIMIT")
    require(type(lower) in (int, Fraction) and type(upper) in (int, Fraction)
            and 0 <= lower <= upper, "DYADIC_SQRT_DOMAIN")
    scale = 1 << bits

    def grid_floor(value):
        squared = work.fraction(Fraction(value) * scale * scale)
        return work.fraction(Fraction(isqrt(squared.numerator // squared.denominator), scale))

    left = grid_floor(lower)
    right = grid_floor(upper)
    if work.fraction(right * right) < upper:
        right = work.fraction(right + Fraction(1, scale))
    return left, right


def within_two_square_roots(value, first, second, *, budget=None):
    """Decide value <= sqrt(first) + sqrt(second) using exact rationals.

    An allowance already deducted from value may make it negative. The
    radicands must be nonnegative. The comparison never rounds a root.
    """
    work = budget or Budget()
    require(all(type(item) in (int, Fraction) for item in (value, first, second))
            and first >= 0 and second >= 0, "SQUARE_ROOT_SUM_DOMAIN")
    value, first, second = (work.fraction(Fraction(item)) for item in (value, first, second))
    if value <= 0:
        return True
    squared_value = work.fraction(value * value)
    excess = work.fraction(squared_value - first - second)
    return excess <= 0 or work.fraction(excess * excess) <= work.fraction(4 * first * second)
