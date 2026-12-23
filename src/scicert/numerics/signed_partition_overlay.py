"""Signed differences of piecewise-affine profiles on independently partitioned supports."""

from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require

Exact = int | Fraction
Values = tuple[Exact, ...] | list[Exact]
Interval = tuple[Fraction, Fraction]
ZERO = Fraction(0)


@dataclass(frozen=True)
class _Stencil:
    left: int
    right_weight: Fraction

    def evaluate(self, values: tuple[Fraction, ...], work: Budget) -> Fraction:
        value = values[self.left]
        if self.right_weight:
            increment = work.fraction(values[self.left + 1] - value)
            return work.fraction(value + work.fraction(self.right_weight * increment))
        work.tick()
        return value


@dataclass(frozen=True)
class SignedPartitionOverlay:
    """Reusable exact interpolation stencils for the union of the two vertex sets."""

    vertices: tuple[Fraction, ...]
    _coarse: tuple[_Stencil, ...]
    _fine: tuple[_Stencil, ...]
    _coarse_count: int
    _fine_count: int

    def interpolate(self, edge_values: Values, *, side: str, budget: Budget | None = None) -> tuple[Fraction, ...]:
        """Evaluate one side's linear interpolant at the merged vertices."""
        work = budget if budget is not None else Budget()
        require(side in ("coarse", "fine"), "PARTITION_OVERLAY_SIDE", "Expected coarse or fine")
        stencils, count = (self._coarse, self._coarse_count) if side == "coarse" else (self._fine, self._fine_count)
        require(len(stencils) <= work.limits.objects, "RESOURCE_LIMIT", "Partition overlay output exceeds object limit")
        return self._sample(edge_values, stencils, count, work)

    @staticmethod
    def _sample(edge_values: Values, stencils: tuple[_Stencil, ...], count: int, work: Budget) -> tuple[Fraction, ...]:
        require(type(edge_values) in (tuple, list) and len(edge_values) == count,
                "PARTITION_OVERLAY_PROFILE", "Expected one value per original vertex")
        values = tuple(_exact(value, work) for value in edge_values)
        return tuple(stencil.evaluate(values, work) for stencil in stencils)

    def signed_difference(
        self, coarse_edge_values: Values, fine_edge_values: Values, *, budget: Budget | None = None,
    ) -> tuple[Interval, tuple[Fraction, ...]]:
        """Return the exact signed fine-minus-coarse range and its merged vertex values."""
        work = budget if budget is not None else Budget()
        coarse = self.interpolate(coarse_edge_values, side="coarse", budget=work)
        fine = self.interpolate(fine_edge_values, side="fine", budget=work)
        values = tuple(work.fraction(b - a) for a, b in zip(coarse, fine, strict=True))
        return (min(values), max(values)), values


def _exact(value: Exact, work: Budget) -> Fraction:
    require(type(value) in (int, Fraction), "PARTITION_OVERLAY_RATIONAL", "Expected an exact integer or fraction")
    return work.fraction(Fraction(value))


def _offsets(widths: Values, work: Budget) -> tuple[Fraction, ...]:
    offsets = [ZERO]
    for value in widths:
        width = _exact(value, work)
        require(width > 0, "PARTITION_OVERLAY_WIDTH", "Expected strictly positive widths")
        offsets.append(work.fraction(offsets[-1] + width))
    return tuple(offsets)


def _place(edges: tuple[Fraction, ...], next_edge: int, vertex: Fraction, work: Budget) -> tuple[_Stencil, int]:
    if vertex == edges[next_edge]:
        return _Stencil(next_edge, ZERO), next_edge + 1
    left = next_edge - 1
    distance = work.fraction(vertex - edges[left])
    width = work.fraction(edges[next_edge] - edges[left])
    return _Stencil(left, work.fraction(distance / width)), next_edge


def overlay_edges(coarse_widths: Values, fine_widths: Values, *, budget: Budget | None = None) -> SignedPartitionOverlay:
    """Build a common overlay in linear time and preserve both native interpolants.

    Both ordered partitions start at zero and must have the same total length.
    Cell widths may be nonuniform and the breakpoint sets need not be nested.
    Register the physical origin and matching footprint before calling.
    Empty partitions of the same span retain one vertex at zero.

    Integrating a piecewise-constant density gives a piecewise-affine
    suffix profile. Signed cumulative component profiles may use the same
    operator when their declared within-cell reconstruction is affine.
    No density restriction, extrapolation, or interpolation of cell means
    enters the comparison. A difference of the two interpolants is affine
    between merged edges and attains both signed extrema at merged vertices.
    """
    work = budget if budget is not None else Budget()
    require(type(coarse_widths) in (list, tuple) and type(fine_widths) in (list, tuple),
            "PARTITION_OVERLAY_WIDTHS", "Expected finite width sequences")
    require(len(coarse_widths) + len(fine_widths) + 2 <= work.limits.objects,
            "RESOURCE_LIMIT", "Partition vertices exceed object limit")
    coarse_edges = _offsets(coarse_widths, work)
    fine_edges = _offsets(fine_widths, work)
    require(coarse_edges[-1] == fine_edges[-1], "PARTITION_OVERLAY_SPAN", "Partition spans must agree")
    vertices, coarse, fine = [], [], []
    i = j = 0
    while i < len(coarse_edges) and j < len(fine_edges):
        work.tick()
        vertex = min(coarse_edges[i], fine_edges[j])
        coarse_stencil, i = _place(coarse_edges, i, vertex, work)
        fine_stencil, j = _place(fine_edges, j, vertex, work)
        vertices.append(vertex)
        coarse.append(coarse_stencil)
        fine.append(fine_stencil)
    return SignedPartitionOverlay(tuple(vertices), tuple(coarse), tuple(fine), len(coarse_edges), len(fine_edges))
