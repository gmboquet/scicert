"""Exact simple polygon intersections with disjoint rectangular raster cells."""

from fractions import Fraction
from math import ceil, floor

from scicert.core.errors import require

from .affine_polygon import clip, integral
from .polygon_boundary import _inside, _intersect, _signed_fan, _simple


def _polygon(rings, budget):
    checked = []
    area, pieces = Fraction(0), []
    for ring in rings:
        edges = _simple(ring, budget)
        for _, other in checked:
            require(all(not _intersect(edge, candidate, budget) for edge in edges for candidate in other),
                    "PROJECTED_BOUNDARY_RING_CONTACT")
        if checked:
            require(_inside(ring[0], checked[0][0], budget)
                    and all(not (_inside(ring[0], hole, budget) or _inside(hole[0], ring, budget))
                            for hole, _ in checked[1:]), "PROJECTED_BOUNDARY_HOLE")
        ring_area, triangles = _signed_fan(ring, budget, code="PROJECTED_BOUNDARY_RING")
        sign = -1 if checked else 1
        area = budget.fraction(area + sign * ring_area)
        pieces.extend((sign * orientation, points) for orientation, points in triangles)
        checked.append((ring, edges))
    require(area > 0, "PROJECTED_BOUNDARY_AREA")
    return area, pieces


def raster_overlaps(rings, origin, spacing, shape, budget):
    """Return positive native-coordinate cell areas and the full polygon area."""
    area, triangles = _polygon(rings, budget)
    outer = rings[0]
    (x0, y0), (dx, dy), (rows, columns) = origin, spacing, shape
    first_x = max(0, floor((min(x for x, _ in outer) - x0) / dx))
    first_y = max(0, floor((min(y for _, y in outer) - y0) / dy))
    end_x = min(columns, ceil((max(x for x, _ in outer) - x0) / dx))
    end_y = min(rows, ceil((max(y for _, y in outer) - y0) / dy))
    cell_area = budget.fraction(dx * dy)
    overlaps = {}
    for row in range(first_y, end_y):
        y = budget.fraction(y0 + row * dy)
        for column in range(first_x, end_x):
            x = budget.fraction(x0 + column * dx)
            forms = ((-x, 1, 0), (x + dx, -1, 0), (-y, 0, 1), (y + dy, 0, -1))
            intersection = Fraction(0)
            for sign, triangle in triangles:
                polygon = triangle
                for form in forms:
                    polygon = clip(polygon, form, budget)
                    if not polygon:
                        break
                intersection = budget.fraction(intersection + sign * integral(polygon, (), budget))
            require(0 <= intersection <= cell_area, "PROJECTED_OVERLAP_CELL_BALANCE")
            if intersection:
                overlaps[row * columns + column] = intersection
    total = budget.fraction(sum(overlaps.values(), Fraction(0)))
    require(total <= area, "PROJECTED_OVERLAP_TARGET_BALANCE")
    return area, cell_area, overlaps
