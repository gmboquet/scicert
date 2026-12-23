"""Whole-box polynomial range bounds using exact rational arithmetic."""
from fractions import Fraction
from math import comb


ZERO = Fraction(0)


def bernstein_bounds(poly, cell, budget):
    """Enclose a polynomial on a box in the exact tensor Bernstein basis."""
    if not poly:
        return ZERO, ZERO
    for axis, (left, right) in enumerate(cell):
        degree = max(powers[axis] for powers in poly)
        width = right - left
        budget.tick((degree + 1) ** 3 + (degree + 1) * len(poly))
        # Expand x^power after x = left + width*t, then express each t^k
        # in the common-degree Bernstein basis on the unit interval.
        controls = [
            [
                sum((
                    comb(power, k) * left ** (power - k) * width ** k
                    * Fraction(comb(index, k), comb(degree, k))
                    for k in range(min(index, power) + 1)
                ), ZERO)
                for power in range(degree + 1)
            ]
            for index in range(degree + 1)
        ]
        transformed = {}
        for powers, coefficient in poly.items():
            for index, weights in enumerate(controls):
                key = (*powers[:axis], index, *powers[axis + 1:])
                contribution = coefficient * weights[powers[axis]]
                transformed[key] = budget.fraction(transformed.get(key, ZERO) + contribution)
        poly = transformed
    return min(poly.values()), max(poly.values())
