"""Exact rational enclosures for positive, conservative affine compartment models."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require


def _fraction(value: int | Fraction, budget: Budget) -> Fraction:
    require(type(value) in (int, Fraction), "AFFINE_EXACT_INPUT")
    q = Fraction(value)
    require(max(abs(q.numerator).bit_length(), q.denominator.bit_length()) <= budget.limits.input_integer_bits,
            "AFFINE_INPUT_BITS")
    return budget.fraction(q)


def _outward(lower: Fraction, upper: Fraction, scale: int) -> tuple[Fraction, Fraction]:
    return Fraction((lower * scale) // 1, scale), Fraction(-((-upper * scale) // 1), scale)


def exp_decay_band(argument: int | Fraction, *, digits: int = 48,
                   budget: Budget | None = None) -> tuple[Fraction, Fraction]:
    """Use two alternating sums and outward squares to enclose exp(-argument).

    Digits are binary places after the point. The same range and Taylor degrees
    as the native linear-store comparator make its rounded operands auditable.
    """
    budget = budget or Budget()
    x = _fraction(argument, budget)
    require(0 <= x <= 2048 and type(digits) is int and 1 <= digits <= 256, "DECAY_SCOPE")
    if not x:
        return Fraction(1), Fraction(1)
    squares = 0
    while x > Fraction(1, 2):
        x /= 2
        squares += 1
    term = total = Fraction(1)
    for k in range(1, 8):
        term = budget.fraction(-term * x / k)
        total = budget.fraction(total + term)
    upper = budget.fraction(total - term * x / 8)
    scale = 1 << digits
    lower, upper = _outward(total, upper, scale)
    for _ in range(squares):
        lower, upper = _outward(budget.fraction(lower * lower), budget.fraction(upper * upper), scale)
    return lower, upper


@dataclass(frozen=True)
class AffineEnclosure:
    """Component bands with a shared exact total and documented series error."""

    lower: tuple[Fraction, ...]
    upper: tuple[Fraction, ...]
    total: Fraction
    poisson_mean: Fraction
    terms: int
    l1_tail_upper: Fraction


def _bounded_partial(
    matrix: tuple[tuple[Fraction, ...], ...],
    source: tuple[Fraction, ...],
    opening: tuple[Fraction, ...],
    duration: Fraction,
    frequency: Fraction,
    tolerance: Fraction,
    max_terms: int,
    budget: Budget,
) -> AffineEnclosure:
    mean = budget.fraction(frequency * duration)
    require(mean <= 128, "AFFINE_SEGMENT_SUBDIVISION_REQUIRED")
    transition = tuple(tuple(q / frequency + int(i == j) for j, q in enumerate(row))
                       for i, row in enumerate(matrix))
    addition = tuple(q / frequency for q in source)
    original_mass = sum(opening, Fraction(0))
    added_mass = budget.fraction(sum(source, Fraction(0)) * duration)
    total = budget.fraction(original_mass + added_mass)
    weight = normalizer = Fraction(1)
    term = partial = opening
    for n in range(max_terms):
        next_weight = budget.fraction(weight * mean / (n + 1))
        ratio = mean / (n + 2)
        if ratio < 1:
            right_tail = budget.fraction(next_weight / (1 - ratio))
            ge_n = min(Fraction(1), (weight + right_tail) / normalizer)
            gt_n = min(Fraction(1), right_tail / normalizer)
            tail = budget.fraction(original_mass * gt_n + added_mass * ge_n)
            denominator_hi = budget.fraction(normalizer + right_tail)
            partial_lo = tuple(budget.fraction(q / denominator_hi) for q in partial)
            # Missing vector mass certifies the total width after normalization.
            if total - sum(partial_lo) <= tolerance:
                lower_total = sum(partial_lo)
                upper = tuple(budget.fraction(min(
                    q / normalizer + tail, total - lower_total + lo,
                )) for q, lo in zip(partial, partial_lo, strict=True))
                return AffineEnclosure(partial_lo, upper, total, mean, n + 1, tail)
        if n + 1 == max_terms:
            break
        weight = next_weight
        normalizer = budget.fraction(normalizer + weight)
        successor = []
        for row, inflow in zip(transition, addition, strict=True):
            value = inflow
            for coefficient, coordinate in zip(row, term, strict=True):
                value = budget.fraction(value + budget.fraction(coefficient * coordinate))
            successor.append(value)
        term = tuple(successor)
        partial = tuple(budget.fraction(q + budget.fraction(weight * z))
                        for q, z in zip(partial, term, strict=True))
    require(False, "AFFINE_TAIL_NOT_ENCLOSED", "subdivide the support or increase the declared term budget")


def conservative_affine_enclosure(
    generator: Sequence[Sequence[int | Fraction]],
    source: Sequence[int | Fraction],
    opening: Sequence[int | Fraction],
    duration: int | Fraction,
    *,
    tolerance: int | Fraction,
    max_terms: int = 512,
    budget: Budget | None = None,
) -> AffineEnclosure:
    """Enclose x'=Ax+b on one constant segment in a common inventory unit.

    A has nonnegative off-diagonals and exact zero column sums. External exports
    must be included as accumulator coordinates; b and the state are
    nonnegative. The bounds include the infinite Poisson-series tail.
    """
    budget = budget or Budget()
    size = len(opening)
    require(1 <= size <= 64 and len(generator) == len(source) == size
            and all(len(row) == size for row in generator), "AFFINE_SHAPE")
    require(type(max_terms) is int and 1 <= max_terms <= 4096, "AFFINE_TERM_BUDGET")
    matrix = tuple(tuple(_fraction(q, budget) for q in row) for row in generator)
    initial = tuple(_fraction(q, budget) for q in opening)
    inflow = tuple(_fraction(q, budget) for q in source)
    span = _fraction(duration, budget)
    error = _fraction(tolerance, budget)
    require(span >= 0 and error > 0 and all(q >= 0 for q in (*initial, *inflow)), "AFFINE_DOMAIN")
    require(all(i == j or q >= 0 for i, row in enumerate(matrix) for j, q in enumerate(row)),
            "AFFINE_GENERATOR_SIGN")
    require(all(sum(col) == 0 for col in zip(*matrix, strict=True)), "AFFINE_GENERATOR_CONSERVATION")
    rate = max(-matrix[i][i] for i in range(size))
    if not rate or not span:
        result = tuple(budget.fraction(q + b * span) for q, b in zip(initial, inflow, strict=True))
        return AffineEnclosure(result, result, budget.fraction(sum(result)), Fraction(0), 1, Fraction(0))
    return _bounded_partial(matrix, inflow, initial, span, rate, error, max_terms, budget)
