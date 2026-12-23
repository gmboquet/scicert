"""Exact nested conservative matching on admitted simple polygon partitions."""

from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require
from .polygon_boundary import (
    PolygonBoundary,
    _bounds,
    _bounds_have_area,
    polygon_interiors_overlap,
    polygon_intersection_area,
)

ZERO = Fraction(0)
Partition = tuple[PolygonBoundary, ...] | list[PolygonBoundary]


@dataclass(frozen=True)
class PolygonChildMatch:
    child: int
    parent: int
    area: Fraction
    fraction: Fraction


@dataclass(frozen=True)
class NestedPolygonPartition:
    matches: tuple[PolygonChildMatch, ...]
    children_by_parent: tuple[tuple[int, ...], ...]


@dataclass(frozen=True)
class _SweepCell:
    is_child: bool
    index: int
    polygon: PolygonBoundary
    bounds: tuple[tuple[Fraction, Fraction], ...]


def _candidates(parents, children, work):
    cells = []
    for is_child, polygons in ((False, parents), (True, children)):
        for index, polygon in enumerate(polygons):
            require(type(polygon) is PolygonBoundary and type(polygon.area) is Fraction and polygon.area > 0,
                    "NESTED_POLYGON_CELL", str(index))
            work.fraction(polygon.area)
            work.tick(len(polygon.vertices))
            cells.append(_SweepCell(is_child, index, polygon, _bounds(polygon.vertices)))
    work.tick(len(cells) * len(cells).bit_length())
    active = []
    for cell in sorted(cells, key=lambda row: (row.bounds[0][0], row.is_child, row.index)):
        west = cell.bounds[0][0]
        work.tick(1 + len(active))
        active = [prior for prior in active if prior.bounds[0][1] > west]
        for prior in active:
            if _bounds_have_area(prior.bounds, cell.bounds):
                yield prior, cell
        active.append(cell)


def match_nested_polygon_partitions(
    parents: Partition, children: Partition, *, budget: Budget | None = None,
) -> NestedPolygonPartition:
    """Match complete nested cell partitions by their exact physical area.

    Each cell comes from polygon_boundary in a common plane. The two
    partitions are ordered independently. A positive-area intersection
    within either partition is an error. Every child must share its
    full area with one parent, and those child areas must sum to the
    area of each parent.

    The match tuple follows child input order. A match carries the common
    area and its fraction of the parent. The inverse tuple follows parent
    input order and contains child indices in their original order.
    Coincident cells are a valid unchanged part of the partition.
    """
    work = budget if budget is not None else Budget()
    require(type(parents) in (tuple, list) and parents and type(children) in (tuple, list) and children,
            "NESTED_POLYGON_PARTITION_ROSTER")
    require(len(parents) + len(children) <= work.limits.objects, "RESOURCE_LIMIT", "Nested polygon cell roster")
    matches = [None] * len(children)
    for first, second in _candidates(parents, children, work):
        if first.is_child == second.is_child:
            code = "NESTED_POLYGON_CHILD_OVERLAP" if first.is_child else "NESTED_POLYGON_PARENT_OVERLAP"
            require(not polygon_interiors_overlap(first.polygon, second.polygon, budget=work),
                    code, f"{first.index}/{second.index}")
            continue

        parent, child = (second, first) if first.is_child else (first, second)
        area = polygon_intersection_area(parent.polygon, child.polygon, budget=work)
        if area == 0:
            continue
        require(area == child.polygon.area, "NESTED_POLYGON_CHILD_CROSSES_PARENT", f"{child.index}/{parent.index}")
        require(matches[child.index] is None, "NESTED_POLYGON_CHILD_MULTIPLE_PARENTS", str(child.index))
        fraction = work.fraction(area / parent.polygon.area)
        matches[child.index] = PolygonChildMatch(child.index, parent.index, area, fraction)

    children_by_parent = [[] for _ in parents]
    covered = [ZERO] * len(parents)
    ordered_matches = []
    for child, match in enumerate(matches):
        work.tick()
        require(match is not None, "NESTED_POLYGON_UNCOVERED_CHILD", str(child))
        ordered_matches.append(match)
        children_by_parent[match.parent].append(child)
        covered[match.parent] = work.fraction(covered[match.parent] + match.area)
    for index, (area, parent) in enumerate(zip(covered, parents, strict=True)):
        work.tick()
        require(area == parent.area, "NESTED_POLYGON_UNCOVERED_PARENT", str(index))
    return NestedPolygonPartition(tuple(ordered_matches), tuple(tuple(indices) for indices in children_by_parent))
