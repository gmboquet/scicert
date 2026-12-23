"""Rational bounds for pi by Machin's identity and alternating remainders."""
from fractions import Fraction


def _arctan_enclosure(inverse, terms):
    partial = sum(
        (Fraction((-1)**k, (2*k + 1) * inverse**(2*k + 1)) for k in range(terms)),
        Fraction(0),
    )
    adjacent = partial + Fraction((-1)**terms, (2*terms + 1) * inverse**(2*terms + 1))
    return min(partial, adjacent), max(partial, adjacent)


def _pi_enclosure():
    a, b = _arctan_enclosure(5, 12)
    c, d = _arctan_enclosure(239, 4)
    return 16*a - 4*d, 16*b - 4*c
