"""Exact signed suffix-inventory errors on a common piecewise-constant mesh."""

from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require

Exact = int | Fraction
Cells = list[Exact] | tuple[Exact, ...]
Interval = tuple[Fraction, Fraction]


def _exact(value: Exact, budget: Budget) -> Fraction:
    require(type(value) in (int, Fraction),
            "TAIL_DIFFERENCE_RATIONAL", "Expected an exact integer or fraction")
    return budget.fraction(Fraction(value))


def signed_tail_difference(
    coarse_density: Cells, fine_density: Cells, widths: Cells, *, budget: Budget | None = None
) -> tuple[Interval, tuple[Fraction, ...]]:
    """Return the signed fine-minus-coarse tail range and left-to-right edge values.

    The inputs supply constant nonnegative line densities on the same cells,
    with widths expressed in the corresponding length unit. For differing
    meshes, supply a common refinement with the original densities restricted
    to each new cell. Both densities may be zero on a gap. Within a cell the
    difference of integrated tails is affine, so its signed extrema occur at
    edges. An empty partition has one edge with zero inventory.
    """
    work = budget if budget is not None else Budget()
    require(all(type(values) in (list, tuple) for values in (coarse_density, fine_density, widths)),
            "TAIL_DIFFERENCE_ROSTER", "Expected finite density and width sequences")
    require(len(coarse_density) == len(fine_density) == len(widths),
            "TAIL_DIFFERENCE_ROSTER", "The two profiles must use the same cell roster")
    require(len(widths) + 1 <= work.limits.objects,
            "RESOURCE_LIMIT", "Tail edge count exceeds the object limit")

    tail = lower = upper = work.fraction(Fraction(0))
    edges = [tail]
    for coarse, fine, width in zip(reversed(coarse_density), reversed(fine_density),
                                    reversed(widths), strict=True):
        coarse = _exact(coarse, work)
        fine = _exact(fine, work)
        width = _exact(width, work)
        require(coarse >= 0 and fine >= 0 and width > 0,
                "TAIL_DIFFERENCE_DOMAIN", "Expected nonnegative densities and positive widths")
        delta = work.fraction(fine - coarse)
        tail = work.fraction(tail + work.fraction(width * delta))
        edges.append(tail)
        lower = min(lower, tail)
        upper = max(upper, tail)
    return (lower, upper), tuple(reversed(edges))
