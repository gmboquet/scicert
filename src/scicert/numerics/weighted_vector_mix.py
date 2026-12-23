"""Exact carrier-weighted vector mixing with a quadratic balance."""

from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require


@dataclass(frozen=True)
class QuadraticMix:
    weight: Fraction
    weighted_sum: tuple[Fraction, ...]
    mean: tuple[Fraction, ...]
    opening_square: Fraction
    mixed_square: Fraction
    squared_deviation: Fraction


def _number(value, budget):
    require(type(value) in (int, Fraction), "QUADRATIC_MIX_RATIONAL")
    return budget.fraction(Fraction(value))


def _square_norm(vector, budget):
    result = Fraction(0)
    for coordinate in vector:
        result = budget.fraction(result + budget.fraction(coordinate ** 2))
    return result


def mix_weighted_vectors(parts, *, budget=None):
    """Mix nonnegative rational weights and equal-length rational vectors.

    The returned squares use the full weights. In particular,
    opening_square - mixed_square equals squared_deviation. If the
    total weight is zero, the mean convention is the zero vector.
    """
    work = budget or Budget()
    require(type(parts) in (list, tuple) and 0 < len(parts) <= work.limits.objects,
            "QUADRATIC_MIX_PARTS")
    data = []
    dimension = None
    total = Fraction(0)
    opening = Fraction(0)
    for row in parts:
        require(type(row) in (list, tuple) and len(row) == 2 and type(row[1]) in (list, tuple),
                "QUADRATIC_MIX_ROW")
        weight, values = row
        if dimension is None:
            dimension = len(values)
            require(0 < dimension <= work.limits.objects // len(parts), "QUADRATIC_MIX_DIMENSION")
            weighted = [Fraction(0)] * dimension
        require(len(values) == dimension, "QUADRATIC_MIX_DIMENSION")
        weight = _number(weight, work)
        require(weight >= 0, "QUADRATIC_MIX_NEGATIVE_WEIGHT")
        vector = tuple(_number(value, work) for value in values)
        data.append((weight, vector))
        total = work.fraction(total + weight)
        opening = work.fraction(opening + work.fraction(weight * _square_norm(vector, work)))
        for i, value in enumerate(vector):
            weighted[i] = work.fraction(weighted[i] + work.fraction(weight * value))

    mean = tuple(work.fraction(value / total) if total else Fraction(0) for value in weighted)
    mixed = work.fraction(total * _square_norm(mean, work))
    deviation = Fraction(0)
    for weight, vector in data:
        delta = tuple(work.fraction(a - b) for a, b in zip(vector, mean, strict=True))
        deviation = work.fraction(deviation + work.fraction(weight * _square_norm(delta, work)))
    require(work.fraction(opening - mixed) == deviation and deviation >= 0, "QUADRATIC_MIX_IDENTITY")
    return QuadraticMix(total, tuple(weighted), mean, opening, mixed, deviation)
