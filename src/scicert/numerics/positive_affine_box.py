"""Exact comparison of positive affine trajectories with bounded coefficients."""

from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require
from .conservative_affine import AffineEnclosure, conservative_affine_enclosure, exp_decay_band


@dataclass(frozen=True)
class PositiveAffineBox:
    """Coordinate enclosure and evidence for the exact comparison calculations."""

    bands: tuple[tuple[Fraction, Fraction], ...]
    lower_reference: AffineEnclosure
    scaled_upper_reference: AffineEnclosure
    upper_growth_rate: Fraction
    upper_growth_factor: Fraction


def _exact(value, budget):
    require(type(value) in (int, Fraction), "AFFINE_BOX_EXACT_INPUT")
    return budget.fraction(Fraction(value))


def _with_sink(matrix, source, opening, growth, budget):
    """Remove the diagonal growth and hold the remaining losses in an inert sink."""
    size = len(matrix)
    columns = tuple(zip(*matrix, strict=True))
    exits = tuple(budget.fraction(growth - sum(column)) for column in columns)
    require(all(value >= 0 for value in exits), "AFFINE_BOX_NONCONSERVATIVE_CORNER")
    shifted = tuple(tuple(budget.fraction(value - growth) if i == j else value
                          for j, value in enumerate(row)) + (Fraction(0),)
                    for i, row in enumerate(matrix))
    return shifted + (exits + (Fraction(0),),), source + (Fraction(0),), opening + (Fraction(0),)


def positive_affine_box(generator_lower, generator_upper, source_lower, source_upper,
                        opening_bands, duration, *, tolerance, budget=None):
    """Enclose a positive linear flow with uncertain coefficients and source.

    Use elementwise comparison on nonnegative states. The lower generator
    must have nonpositive column sums. Remove the maximum positive column
    sum from the diagonal of the upper generator and add an inert sink to
    use the conservative reference. Rescaling by its bounded exponential
    covers upper growth. The scaled upper source can use the full source
    bound because each source coordinate is nonnegative.
    """
    budget = budget or Budget()
    n = len(opening_bands)
    require(1 <= n < 64 and len(generator_lower) == len(generator_upper) == len(source_lower) == len(source_upper) == n
            and all(len(row) == n for matrix in (generator_lower, generator_upper) for row in matrix)
            and all(len(band) == 2 for band in opening_bands), "AFFINE_BOX_SHAPE")
    lower, upper = (tuple(tuple(_exact(value, budget) for value in row) for row in matrix)
                    for matrix in (generator_lower, generator_upper))
    require(all(lo <= hi and (i == j or lo >= 0)
                for i, (a, b) in enumerate(zip(lower, upper, strict=True))
                for j, (lo, hi) in enumerate(zip(a, b, strict=True))), "AFFINE_BOX_GENERATOR_ORDER")
    bl, bu = (tuple(_exact(q, budget) for q in source) for source in (source_lower, source_upper))
    xlo, xhi = zip(*(tuple(_exact(value, budget) for value in bounds) for bounds in opening_bands), strict=True)
    require(all(0 <= lo <= hi for lo, hi in zip(bl, bu, strict=True))
            and all(0 <= lo <= hi for lo, hi in zip(xlo, xhi, strict=True)), "AFFINE_BOX_NONNEGATIVE_BANDS")
    span = _exact(duration, budget)
    require(span >= 0, "AFFINE_BOX_DURATION")
    growth = max(Fraction(0), *(budget.fraction(sum(column)) for column in zip(*upper, strict=True)))
    amplification = Fraction(1)
    if growth:
        lower_decay, _ = exp_decay_band(budget.fraction(growth * span), digits=192, budget=budget)
        require(lower_decay > 0, "AFFINE_BOX_GROWTH_SUBDIVISION_REQUIRED")
        amplification = budget.fraction(1 / lower_decay)
    minimum = conservative_affine_enclosure(*_with_sink(lower, bl, xlo, Fraction(0), budget), span,
                                           tolerance=tolerance, budget=budget)
    if lower == upper and bl == bu and xlo == xhi:
        maximum = minimum
    else:
        maximum = conservative_affine_enclosure(*_with_sink(upper, bu, xhi, growth, budget), span,
                                               tolerance=tolerance / amplification, budget=budget)
    bands = tuple((lo, budget.fraction(hi * amplification))
                  for lo, hi in zip(minimum.lower[:n], maximum.upper[:n], strict=True))
    require(all(lo <= hi for lo, hi in bands), "AFFINE_BOX_INVALID_IMAGE")
    return PositiveAffineBox(bands, minimum, maximum, growth, amplification)
