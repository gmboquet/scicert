"""Independent spectral reference for the mixed-square Poisson output.

The unit square has zero Dirichlet data on x=0 and y=0 and zero Neumann
data on x=1 and y=1. The load is constant on either side of x+y=1. The
functional integrates the x derivative below that diagonal and half the
y derivative above it. This computation uses the continuum eigenbasis
and no assembled operator, candidate field or equilibrating flux.
"""

from fractions import Fraction
from math import isqrt

from ..core.errors import require
from .rational import format_q


_OUTWARD_SCALE = 10**12
_MODE_COUNTS = (4, 8)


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


def _sine_cosine_integral(sine, cosine):
    """Return π times the integral of sin((sine+1/2)πt) cos((cosine+1/2)πt)."""
    total, difference = sine + cosine + 1, sine - cosine
    return Fraction(1, total) * (total % 2) + (
        Fraction(1, difference) * (difference % 2) if difference else 0
    )


def _mode_sums(loads, count):
    """Compute coefficients of 1/π⁴ and 1/π⁵ in the finite output sum."""
    left, right = loads
    inverse_fourth = inverse_fifth = Fraction(0)
    for m in range(count):
        a = Fraction(2*m + 1, 2)
        for n in range(count):
            b = Fraction(2*n + 1, 2)
            output = (2 * (-1)**m * _sine_cosine_integral(n, m) +
                      (-1)**n * (1/a - _sine_cosine_integral(m, n)))
            output /= a*a + b*b
            inverse_fifth += 2 * left * output / (a*b)
            if m == n:
                inverse_fourth += (right - left) * (-1)**n * output / b
    return inverse_fourth, inverse_fifth


def _sqrt_upper(value):
    scaled = value * _OUTWARD_SCALE**2
    root = isqrt(scaled.numerator // scaled.denominator)
    return Fraction(root + (root**2 < scaled), _OUTWARD_SCALE)


def _rounded_interval(lower, upper):
    floor = (lower * _OUTWARD_SCALE).__floor__()
    ceiling = (upper * _OUTWARD_SCALE).__ceil__()
    return {"lower": format_q(Fraction(floor, _OUTWARD_SCALE)),
            "upper": format_q(Fraction(ceiling, _OUTWARD_SCALE))}


def mixed_square_output_reference(loads: tuple[Fraction, Fraction]) -> dict:
    """Enclose the output of the mixed Poisson solution for the given cell loads."""
    require(type(loads) in (tuple, list) and len(loads) == 2
            and all(type(x) in (int, Fraction) for x in loads), "MIXED_SQUARE_LOADS")
    loads = tuple(map(Fraction, loads))
    pi_lower, pi_upper = _pi_enclosure()
    load_norm_squared = (loads[0]**2 + loads[1]**2) / 2
    dual_norm_squared = Fraction(5, 8)
    refinements = []
    for count in _MODE_COUNTS:
        lower = upper = Fraction(0)
        for degree, coefficient in enumerate(_mode_sums(loads, count), 4):
            endpoints = coefficient / pi_lower**degree, coefficient / pi_upper**degree
            lower += min(endpoints)
            upper += max(endpoints)
        next_eigenvalue = pi_lower**2 * (Fraction(2*count + 1, 2)**2 + Fraction(1, 4))
        tail = _sqrt_upper(load_norm_squared * dual_norm_squared / next_eigenvalue)
        refinements.append({
            "modes_per_axis": count,
            "partial_output_enclosure": _rounded_interval(lower, upper),
            "omitted_output_radius": format_q(tail),
            "output_enclosure": _rounded_interval(lower - tail, upper + tail),
        })
    return {
        "format": "scicert-e2e-mixed-square-spectral-reference/1",
        "cell_loads": [format_q(value) for value in loads],
        "refinements": refinements,
    }
