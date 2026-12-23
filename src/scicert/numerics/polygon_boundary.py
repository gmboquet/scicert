"""Exact oriented boundary support for stationary two-dimensional cells."""

from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require
from .affine_polygon import clip, integral

Exact = int | Fraction
PointInput = tuple[Exact, Exact] | list[Exact]
Point = tuple[Fraction, Fraction]


@dataclass(frozen=True)
class PolygonBoundary:
    """An exact counterclockwise cell and the outward measure of each edge."""

    vertices: tuple[Point, ...]
    area: Fraction
    outward_normals: tuple[Point, ...]


def _turn(a, b, c, budget):
    return budget.fraction((b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]))


def _sides(ring):
    return tuple(zip(ring, (*ring[1:], ring[0]), strict=True))


def _bounds(ring):
    return tuple((min(values), max(values)) for values in zip(*ring, strict=True))


def _bounds_have_area(left, right):
    return all(max(lo_a, lo_b) < min(hi_a, hi_b) for (lo_a, hi_a), (lo_b, hi_b) in zip(left, right, strict=True))


def _overlap_bounds(left, right, budget):
    require(type(left) is PolygonBoundary and type(right) is PolygonBoundary,
            "POLYGON_BOUNDARY_TYPE", "Expected admitted polygon boundaries")
    count = len(left.vertices) + len(right.vertices)
    require(count <= budget.limits.objects, "RESOURCE_LIMIT", "Polygon overlap vertex roster exceeds object limit")
    budget.tick(count)
    return _bounds_have_area(_bounds(left.vertices), _bounds(right.vertices))


def _signed_fan(ring, budget, *, code):
    # The sum of oriented triangle indicators is the ring winding number
    # away from fan edges. Negative pieces cancel outside a concave ring.
    pieces = []
    signed_area = Fraction(0)
    for left, right in zip(ring[1:], ring[2:]):
        points = (ring[0], left, right)
        turn = _turn(*points, budget)
        if turn:
            signed_area = budget.fraction(signed_area + turn / 2)
            pieces.append((1 if turn > 0 else -1, points))
    require(signed_area != 0, code)
    orientation = 1 if signed_area > 0 else -1
    return abs(signed_area), [(orientation * sign, points) for sign, points in pieces]


def _on(a, b, p):
    return all(min(x, y) <= z <= max(x, y) for x, y, z in zip(a, b, p, strict=True))


def _segment_turns(first, second, budget):
    a, b = first
    c, d = second
    if any(max(min(x, y), min(z, w)) > min(max(x, y), max(z, w))
           for x, y, z, w in zip(a, b, c, d, strict=True)):
        budget.tick()
        return None
    return (_turn(a, b, c, budget), _turn(a, b, d, budget),
            _turn(c, d, a, budget), _turn(c, d, b, budget))


def _proper_crossing(turns):
    first_crosses = turns[0] < 0 < turns[1] or turns[1] < 0 < turns[0]
    second_crosses = turns[2] < 0 < turns[3] or turns[3] < 0 < turns[2]
    return first_crosses and second_crosses


def _intersect(first, second, budget):
    turns = _segment_turns(first, second, budget)
    if turns is None:
        return False
    a, b = first
    c, d = second
    return (any(t == 0 and _on(x, y, z) for t, (x, y, z) in
                zip(turns, ((a, b, c), (a, b, d), (c, d, a), (c, d, b)), strict=True))
            or _proper_crossing(turns))


def _contains(point, edges, budget, *, strict=False):
    winding = 0
    for a, b in edges:
        turn = _turn(a, b, point, budget)
        if strict and turn == 0 and _on(a, b, point):
            return False
        if a[1] <= point[1] < b[1] and turn > 0:
            winding += 1
        if b[1] <= point[1] < a[1] and turn < 0:
            winding -= 1
    return winding != 0


def _inside(point, ring, budget):
    return _contains(point, _sides(ring), budget)


def _simple(ring, budget, *, code="PROJECTED_BOUNDARY"):
    require(3 <= len(ring) and len(set(ring)) == len(ring), code + "_RING")
    for before, point, after in zip((ring[-1], *ring[:-1]), ring, (*ring[1:], ring[0]), strict=True):
        # Collinear vertices can continue along the same edge, but may not backtrack.
        require(_turn(before, point, after, budget) != 0 or _on(before, after, point), code + "_RING")
    edges = _sides(ring)
    for i, edge in enumerate(edges):
        stop = len(edges) - 1 if i == 0 else len(edges)
        for j in range(i + 2, stop):
            require(not _intersect(edge, edges[j], budget), code + "_SELF_INTERSECTION")
    return edges


def _point(value: PointInput, budget: Budget) -> Point:
    require(type(value) in (tuple, list) and len(value) == 2, "POLYGON_BOUNDARY_POINT",
            "Each ordered vertex must contain two exact coordinates")
    converted = []
    for coordinate in value:
        require(type(coordinate) in (int, Fraction), "POLYGON_BOUNDARY_RATIONAL",
                "Expected exact integer or fraction coordinates")
        coordinate = Fraction(coordinate)
        require(max(coordinate.numerator.bit_length(), coordinate.denominator.bit_length())
                <= budget.limits.input_integer_bits,
                "INTEGER_LIMIT", "A polygon coordinate exceeds the integer input limit")
        converted.append(budget.fraction(coordinate))
    return converted[0], converted[1]


def polygon_boundary(
    vertices: list[PointInput] | tuple[PointInput, ...], *, budget: Budget | None = None,
) -> PolygonBoundary:
    """Reconstruct a simple counterclockwise ring and its integrated outward normals.

    Supply each vertex once. Edge i runs from vertex i to vertex i+1 with
    the final edge returning to the first vertex. Distinct collinear vertices
    may subdivide one edge if they continue in order. Nonadjacent segments
    may not cross or touch.

    An edge displacement (dx, dy) contributes (dy, -dx). This is outward unit
    normal times length and remains exact without normalizing the edge.
    Area uses the signed sum about the first vertex and includes concavities.
    The boundary determines geometry only. It supplies no physical edge
    roles, flux traces, survey authority, or momentum source law.
    """
    work = budget if budget is not None else Budget()
    require(type(vertices) in (tuple, list) and len(vertices) >= 3, "POLYGON_BOUNDARY_RING",
            "Expected at least three ordered vertices")
    require(len(vertices) <= work.limits.objects, "RESOURCE_LIMIT", "Polygon vertex roster exceeds object limit")
    ring = tuple(_point(value, work) for value in vertices)
    edges = _simple(ring, work, code="POLYGON_BOUNDARY")
    double_area = Fraction(0)
    for start, end in edges[1:-1]:
        double_area = work.fraction(double_area + _turn(ring[0], start, end, work))
    require(double_area > 0, "POLYGON_BOUNDARY_ORIENTATION", "Expected strictly positive counterclockwise area")
    normals = tuple((work.fraction(end[1] - start[1]), work.fraction(start[0] - end[0])) for start, end in edges)
    return PolygonBoundary(ring, work.fraction(double_area / 2), normals)


def _same_side_coincidence(first, second):
    # A CCW edge has its interior on the left. A shared piece has the
    # same interior side exactly when the two collinear directions agree.
    a, b = first
    c, d = second
    axis = 0 if a[0] != b[0] else 1
    p, q, r, s = a[axis], b[axis], c[axis], d[axis]
    return (p < q) == (r < s) and max(min(p, q), min(r, s)) < min(max(p, q), max(r, s))


def _segment_inside(edge, cuts, target_edges, work):
    axis = 0 if edge[0][0] != edge[1][0] else 1
    work.tick(len(cuts))
    points = sorted(cuts, key=lambda point: point[axis])
    for left, right in zip(points[:-1], points[1:], strict=True):
        midpoint = tuple(work.fraction((a + b) / 2) for a, b in zip(left, right, strict=True))
        if _contains(midpoint, target_edges, work, strict=True):
            return True
    return False


def polygon_interiors_overlap(first: PolygonBoundary, second: PolygonBoundary, *, budget: Budget | None = None) -> bool:
    """Test already-admitted simple CCW polygons for intersection of their interiors.

    Transverse crossings and coincident boundary segments with the same
    interior side imply overlap. At other contacts, split each edge at
    contact vertices. An open piece between cuts is wholly on the boundary,
    strictly inside, or strictly outside the other polygon. Its midpoint
    classifies the piece exactly.

    If open interiors intersect, some boundary arc enters the other interior
    or their shared boundary has the same interior side. A vertex or a shared
    piece with opposite interior sides alone permits both cells.
    """
    work = budget if budget is not None else Budget()
    if not _overlap_bounds(first, second, work):
        return False
    left_edges, right_edges = _sides(first.vertices), _sides(second.vertices)
    left_cuts = [set(edge) for edge in left_edges]
    right_cuts = [set(edge) for edge in right_edges]
    for i, left in enumerate(left_edges):
        for j, right in enumerate(right_edges):
            turns = _segment_turns(left, right, work)
            if turns is None:
                continue
            if _proper_crossing(turns) or (not any(turns) and _same_side_coincidence(left, right)):
                return True
            for t, point in zip(turns[:2], right, strict=True):
                if t == 0 and _on(*left, point):
                    left_cuts[i].add(point)
            for t, point in zip(turns[2:], left, strict=True):
                if t == 0 and _on(*right, point):
                    right_cuts[j].add(point)
    return (any(_segment_inside(edge, cuts, right_edges, work)
                for edge, cuts in zip(left_edges, left_cuts, strict=True))
            or any(_segment_inside(edge, cuts, left_edges, work)
                   for edge, cuts in zip(right_edges, right_cuts, strict=True)))


def _triangle_halfplanes(points, orientation, budget):
    forms = []
    for start, end in _sides(points):
        a = budget.fraction(orientation * (start[1] - end[1]))
        b = budget.fraction(orientation * (end[0] - start[0]))
        constant = budget.fraction(-budget.fraction(a * start[0]) - budget.fraction(b * start[1]))
        forms.append((constant, a, b))
    return tuple(forms)


def polygon_intersection_area(
    left: PolygonBoundary, right: PolygonBoundary, *, budget: Budget | None = None,
) -> Fraction:
    """Measure the intersection of two admitted simple counterclockwise cells.

    Each cell indicator equals its signed fan sum away from edges. The
    product therefore integrates to a signed sum of convex triangle
    intersections. This accommodates concave cells, including disconnected
    common support. Shared boundaries alone have zero measure.
    """
    work = budget if budget is not None else Budget()
    if not _overlap_bounds(left, right, work):
        return Fraction(0)

    left_area, left_fan = _signed_fan(left.vertices, work, code="POLYGON_INTERSECTION_FAN")
    right_area, right_fan = _signed_fan(right.vertices, work, code="POLYGON_INTERSECTION_FAN")
    require(left_area == left.area and right_area == right.area, "POLYGON_INTERSECTION_FAN")
    # The admitted rings are counterclockwise, so each signed weight
    # also gives its individual triangle's orientation.
    right_pieces = [(sign, _bounds(points), _triangle_halfplanes(points, sign, work)) for sign, points in right_fan]
    area = Fraction(0)
    for left_sign, points in left_fan:
        bounds = _bounds(points)
        for right_sign, right_bounds, forms in right_pieces:
            work.tick()
            if not _bounds_have_area(bounds, right_bounds):
                continue
            polygon = points
            for form in forms:
                polygon = clip(polygon, form, work)
                if len(polygon) < 3:
                    break
            piece = integral(polygon, (), work)
            area = work.fraction(area + left_sign * right_sign * piece)
    require(0 <= area <= min(left_area, right_area), "POLYGON_INTERSECTION_AREA")
    return area
