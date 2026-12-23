"""Closed polyhedral solids from exact mesh coordinates or planar CAD data.

Coordinates are exact decimals or IEEE binary32 values. The supplied scale is metres per file unit.
Only facet winding defines the surface. A nonzero STL normal must agree in
sign with that winding. CAD units must agree with the declared scale.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd, isfinite, lcm
import re
from struct import Struct


_MAX_TRIANGLES = 512
_NUMBER = re.compile(r"[+-]?(?:[0-9]{1,24}(?:\.[0-9]{0,24})?|\.[0-9]{1,24})(?:[eE]([+-]?[0-9]{1,3}))?")


def _check(condition, message):
    if not condition:
        raise ValueError(message)


def _number(token):
    match = _NUMBER.fullmatch(token)
    _check(match and abs(int(match[1] or 0)) <= 64, "Expected a bounded finite decimal")
    return Fraction(token)


def _sub(a, b):
    return a[0] - b[0], a[1] - b[1], a[2] - b[2]


def _dot(a, b):
    return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]


def _cross(a, b):
    return a[1]*b[2] - a[2]*b[1], a[2]*b[0] - a[0]*b[2], a[0]*b[1] - a[1]*b[0]


def _normal(a, b, c):
    return _cross(_sub(b, a), _sub(c, a))


def _area_vector(loop):
    """Twice the signed area times the unit normal, even for a reflex first corner."""
    return tuple(map(sum, zip(*(_cross(a, b) for a, b in zip(loop, loop[1:] + loop[:1])))))


def _binary_stl(raw):
    # Every valid bounded binary STL has zero bytes in the triangle count.
    record = Struct("<12fH")
    count = int.from_bytes(raw[80:84], "little")
    _check(4 <= count <= _MAX_TRIANGLES and len(raw) == 84 + count * record.size,
           "Invalid binary STL facet count or length")
    _check(b"COLOR=" not in raw[:80] and b"MATERIAL=" not in raw[:80], "Unsupported STL material metadata")
    index, faces = {}, []
    for row in record.iter_unpack(raw[84:]):
        _check(row[-1] == 0 and all(map(isfinite, row[:-1])), "Expected finite binary STL and no attributes")
        # A widening conversion from binary32 to binary64 is exact.
        data = tuple(map(Fraction, row[:-1]))
        normal, a, b, c = (data[i:i+3] for i in range(0, 12, 3))
        _check(not any(normal) or _dot(normal, _normal(a, b, c)) > 0, "STL normal opposes winding")
        faces.append(tuple(index.setdefault(p, len(index)) for p in (a, b, c)))
    return list(index), faces


def _stl(lines):
    _check(lines and lines[0][0].lower() == "solid" and lines[-1][0].lower() == "endsolid",
           "Expected one ASCII STL solid")
    _check(not lines[-1][1:] or lines[-1][1:] == lines[0][1:], "STL names differ")
    _check((len(lines) - 2) % 7 == 0 and len(lines) <= 7 * _MAX_TRIANGLES + 2,
           "Expected at most 512 triangular STL facets")
    index, faces = {}, []
    for start in range(1, len(lines) - 1, 7):
        header, outer, a, b, c, end, close = [list(map(str.lower, line)) for line in lines[start:start+7]]
        _check(len(header) == 5 and header[:2] == ["facet", "normal"] and outer == ["outer", "loop"]
               and end == ["endloop"] and close == ["endfacet"]
               and all(len(row) == 4 and row[0] == "vertex" for row in (a, b, c)), "Malformed STL facet")
        normal = tuple(map(_number, header[2:]))
        points = [tuple(map(_number, row[1:])) for row in (a, b, c)]
        _check(not any(normal) or _dot(normal, _normal(*points)) > 0, "STL normal opposes winding")
        faces.append(tuple(index.setdefault(p, len(index)) for p in points))
    return list(index), faces


def _obj(lines):
    points, faces = [], []
    for source in lines:
        row = " ".join(source).partition("#")[0].split()
        if not row:
            continue
        if row[0] == "v":
            _check(len(row) == 4 and len(points) < _MAX_TRIANGLES, "Expected bounded OBJ xyz vertices")
            points.append(tuple(map(_number, row[1:])))
            continue
        _check(row[0] == "f" and 4 <= len(row) <= 65, "Only OBJ v and f records are supported")
        ids = []
        for token in row[1:]:
            _check(re.fullmatch(r"-?[1-9][0-9]{0,5}", token), "Expected plain OBJ vertex references")
            i = int(token)
            i = i - 1 if i > 0 else len(points) + i
            _check(0 <= i < len(points), "OBJ index outside declared vertices")
            ids.append(i)
        _check(len(set(ids)) == len(ids), "Repeated OBJ face vertex")
        faces.append(ids)
        _check(len(faces) <= _MAX_TRIANGLES, "Too many OBJ faces")
    _check(len(set(points)) == len(points), "Coincident OBJ vertices")
    return points, faces


def _ear_clip(ids, poly, n):
    # Project onto a nondegenerate coordinate plane. Keep the sign of the
    # original polygon including the sign change when dropping the y axis.
    axis = max(range(3), key=lambda i: abs(n[i]))
    xy = {i: p[:axis] + p[axis+1:] for i, p in zip(ids, poly)}
    sign = 1 if n[axis] * (-1)**axis > 0 else -1

    def turn(i, j, k):
        return sign * _orient(xy[i], xy[j], xy[k])

    ring = list(ids)
    while len(ring) > 3:
        for idx, j in enumerate(ring):
            i, k = ring[idx - 1], ring[(idx + 1) % len(ring)]
            if turn(i, j, k) <= 0:
                continue
            if any(min(turn(i, j, p), turn(j, k, p), turn(k, i, p)) >= 0
                   for p in ring if p not in (i, j, k)):
                continue
            yield i, j, k
            del ring[idx]
            break
        else:
            raise ValueError("Cannot triangulate this polygon without overlap")
    _check(turn(*ring) > 0, "Folded or degenerate polygon")
    yield tuple(ring)


def _triangles(points, faces, convex):
    _check(sum(len(f) - 2 for f in faces) <= _MAX_TRIANGLES, "At most 512 triangles after subdivision")
    for ids in faces:
        if len(ids) > 3:
            poly = [points[i] for i in ids]
            n = _area_vector(poly)
            _check(any(n), "Zero-area polygon")
            _check(all(_dot(n, _sub(p, poly[0])) == 0 for p in poly), "Nonplanar polygon")
            if not convex:
                # The global coplanar checks below include the original edges
                # as well as all new diagonals, so a crossing loop cannot pass.
                yield from _ear_clip(ids, poly, n)
                continue
            # Every other vertex must be strictly to the same side of every
            # directed edge. This rules out stars as well as concave polygons.
            for a, b in zip(poly, poly[1:] + poly[:1]):
                _check(all(_dot(n, _normal(a, b, p)) > 0 for p in poly if p != a and p != b),
                       "Expected a strictly convex polygon")
        for i in range(1, len(ids) - 1):
            yield ids[0], ids[i], ids[i+1]


def _orient(a, b, p):
    return (b[0] - a[0])*(p[1] - a[1]) - (b[1] - a[1])*(p[0] - a[0])


def _check_plane(normal, faces, points):
    # In each plane disallow T-junctions, interior vertices and
    # crossing diagonals, even if the abstract edge incidence is correct.
    axis = max(range(3), key=lambda i: abs(normal[i]))
    offset = _dot(normal, points[faces[0][0]])
    xy = {i: p[:axis] + p[axis+1:] for i, p in enumerate(points) if _dot(normal, p) == offset}
    edges = set()
    for face in faces:
        a, b, c = (xy[i] for i in face)
        for i, p in xy.items():
            if i in face:
                continue
            sides = _orient(a, b, p), _orient(b, c, p), _orient(c, a, p)
            _check(min(sides) < 0 < max(sides), "A vertex lies on or inside another triangle")
        for i, j in combinations(face, 2):
            edges.add(tuple(sorted((i, j))))
    for (i, j), (k, l) in combinations(edges, 2):
        if i in (k, l) or j in (k, l):
            continue
        a, b, c, d = xy[i], xy[j], xy[k], xy[l]
        _check(_orient(a, b, c) * _orient(a, b, d) >= 0 or _orient(c, d, a) * _orient(c, d, b) >= 0,
               "Crossing triangle edges")


def _shells(triangles, directed):
    # Two opposite uses of each edge close the faces. The link of each
    # vertex must also be a single cycle, ruling out pinched vertices.
    links = defaultdict(dict)
    adjacent = [set() for _ in triangles]
    for face, (a, b, c) in enumerate(triangles):
        for i, j, k in ((a, b, c), (b, c, a), (c, a, b)):
            _check((j, i) in directed, "Surface is not closed")
            adjacent[face].add(directed[j, i])
            links[i][j] = k
    for link in links.values():
        start = cursor = next(iter(link))
        seen = set()
        while cursor not in seen:
            seen.add(cursor)
            cursor = link[cursor]
        _check(cursor == start and len(seen) == len(link), "Nonmanifold vertex")
    shells = []
    remaining = set(range(len(triangles)))
    while remaining:
        pending, shell = [next(iter(remaining))], []
        while pending:
            face = pending.pop()
            if face in remaining:
                remaining.remove(face)
                shell.append(face)
                pending.extend(adjacent[face])
        shells.append(shell)
    return shells


def _section(poly, distances, axis):
    """Exact projection of a plane/triangle cut onto a nonconstant axis."""
    values = [p[axis] for p, d in zip(poly, distances) if d == 0]
    for i, j in ((0, 1), (1, 2), (2, 0)):
        a, b = distances[i], distances[j]
        if a * b < 0:
            values.append(Fraction(a * poly[j][axis] - b * poly[i][axis], a - b))
    return min(values), max(values)


def _check_intersections(points, triangles, equations):
    # Coplanar pairs are handled by _check_plane. For all other intersecting
    # planes, both sections lie on the same line. Projecting along any
    # nonzero component of that line preserves exact interval overlap.
    polys = [[points[i] for i in tri] for tri in triangles]
    bounds = [[(min(col), max(col)) for col in zip(*poly)] for poly in polys]
    for i, j in combinations(range(len(polys)), 2):
        if equations[i] == equations[j] or any(a > d or c > b for (a, b), (c, d) in zip(bounds[i], bounds[j])):
            continue
        common = set(triangles[i]).intersection(triangles[j])
        if len(common) == 2:
            continue  # The shared edge is the entire common section.
        n, h = equations[i]
        m, k = equations[j]
        left = [_dot(m, p) - k for p in polys[i]]
        if min(left) > 0 or max(left) < 0:
            continue
        right = [_dot(n, p) - h for p in polys[j]]
        if min(right) > 0 or max(right) < 0:
            continue
        direction = _cross(n, m)
        _check(any(direction), "Inconsistent coplanar facets")
        axis = next(i for i, x in enumerate(direction) if x)
        a, b = _section(polys[i], left, axis)
        c, d = _section(polys[j], right, axis)
        lo, hi = max(a, c), min(b, d)
        _check(lo > hi or (common and lo == hi == points[next(iter(common))][axis]),
               "Surface triangles intersect away from shared vertices or edges")


def _inside(p, shell, points, triangles, equations):
    """Ray parity for a point known to be disjoint from the closed shell."""
    # Cast along +x from (x, y + e, z + e²) for symbolic positive e. The
    # first nonzero coefficient resolves any edge or vertex hit. A sufficiently
    # small perturbation stays on the same side of the surface as the query.
    hits = 0
    for index in shell:
        n, offset = equations[index]
        if not n[0]:
            continue
        a, b, c = (points[i][1:] for i in triangles[index])
        signs = []
        for u, v in ((a, b), (b, c), (c, a)):
            side = _orient(u, v, p[1:]) or u[1] - v[1] or v[0] - u[0]
            signs.append(side > 0)
        if all(signs) or not any(signs):
            distance = (offset - _dot(n, p)) * n[0]
            _check(distance, "Shells touch")
            hits += distance > 0
    return hits % 2 == 1


def _material(points, triangles, equations, shells, volumes):
    # Each shell is now a connected, embedded, oriented closed surface.
    # Signed volumes distinguish the outer boundary from the voids.
    sizes = [sum(volumes[i] for i in shell) for shell in shells]
    _check(all(sizes) and sum(x > 0 for x in sizes) == 1, "Expected exactly one outward shell")
    for i, size in enumerate(sizes):
        if size < 0:
            sample = points[triangles[shells[i][0]][0]]
            for j, other in enumerate(shells):
                if i != j:
                    _check(_inside(sample, other, points, triangles, equations) == (sizes[j] > 0),
                           "Each cavity must be inside the solid and outside all other cavities")
    return max(sizes), [size for size in sizes if size < 0]


def _cad_surface(polygons):
    """Share exact vertices across face loops without snapping or repairing gaps."""
    indices, faces = {}, []
    for loop in polygons:
        _check(3 <= len(loop) <= 64 and len(set(loop)) == len(loop), "Invalid CAD face loop")
        _check(len(faces) < _MAX_TRIANGLES, "Too many CAD faces")
        faces.append([indices.setdefault(point, len(indices)) for point in loop])
    return list(indices), faces


def _closed_lines(lines):
    _check(3 <= len(lines) <= 64, "Expected a CAD boundary with 3 to 64 segments")
    _check(all(a[1] == b[0] for a, b in zip(lines, lines[1:] + lines[:1])),
           "CAD segments are disconnected or out of order")
    return [edge[0] for edge in lines]


def solid(raw: bytes, format_name: str, scale: Fraction, *, topology="convex", entity=None) -> dict:
    """Return exact material volume, axis extents and counts for one bounded solid."""
    _check(type(topology) is str and topology in ("convex", "manifold"), "Expected convex or manifold topology")
    convex = topology == "convex"
    _check(type(raw) is bytes and 0 < len(raw) <= 131072, "Expected at most 131072 geometry bytes")
    _check(type(format_name) is str and format_name in ("stl", "obj", "step", "iges"),
           "Expected stl, obj, step or iges")
    _check(type(scale) in (int, Fraction) and scale > 0
           and max(scale.numerator.bit_length(), scale.denominator.bit_length()) <= 256, "Invalid length scale")
    binary = format_name == "stl" and b"\0" in raw
    _check(binary or re.fullmatch(rb"[\t\r\n -~]+", raw), "Expected ASCII geometry or binary STL")
    native = None
    if binary:
        raw_points, faces = _binary_stl(raw)
    elif format_name == "step":
        from .step import read_step
        raw_points, faces, *details = read_step(raw.decode("ascii"), scale, entity=entity)
        if details:
            native = details[0]
    elif format_name == "iges":
        from .iges import read_iges
        raw_points, faces, *details = read_iges(raw.decode("ascii"), scale, entity=entity)
        if details:
            native = details[0]
    else:
        lines = [line.split() for line in raw.decode("ascii").splitlines() if line.strip()]
        _check(len(lines) <= 4096 and all(len(line) <= 128 for line in lines), "Excessive geometry records")
        raw_points, faces = (_obj if format_name == "obj" else _stl)(lines)
    if entity is not None and native is None:
        _check(entity == "entire", "An OBJ or STL input supports a single explicitly selected entire mesh")
        native = {"entity": entity, "faces": list(range(1, len(faces) + 1)),
                  "trimming": "stated_facets", "winding": "native_checked"}
    _check(4 <= len(raw_points) <= _MAX_TRIANGLES, "Invalid solid vertex count")
    # Use a common integer lattice so all geometric predicates are exact.
    denominator = lcm(*(x.denominator for p in raw_points for x in p))
    points = [tuple(int(x * denominator) for x in p) for p in raw_points]
    triangles = list(_triangles(points, faces, convex))
    directed, planes, equations, volumes = {}, defaultdict(list), [], []
    for index, face in enumerate(triangles):
        a, b, c = (points[i] for i in face)
        n = _normal(a, b, c)
        factor = gcd(*n)
        _check(factor, "Degenerate triangle")
        offset = _dot(n, a)
        if convex:
            _check(all(_dot(n, p) <= offset for p in points), "Nonconvex solid or reversed winding")
        volumes.append(offset)
        # Parallel faces need separate planes. Opposing windings on the
        # same plane must be checked together for overlaps and crossings.
        if next(x for x in n if x) < 0:
            factor = -factor
        plane = tuple(x // factor for x in n), offset // factor
        planes[plane].append(face)
        equations.append(plane)
        for edge in zip(face, face[1:] + face[:1]):
            _check(edge not in directed, "Duplicate directed edge")
            directed[edge] = index
    _check({i for i, _ in directed} == set(range(len(points))), "Unused vertices")
    shells = _shells(triangles, directed)
    for (normal, _), group in planes.items():
        _check_plane(normal, group, points)
    unit = Fraction(scale) / denominator
    volume_unit = unit**3 / 6
    measured = {"volume": sum(volumes) * volume_unit,
                "extent": [(max(axis) - min(axis)) * unit for axis in zip(*points)],
                "vertices": len(points), "triangles": len(triangles)}
    if convex:
        _check(len(shells) == 1 and len(points) - len(directed)//2 + len(triangles) == 2,
               "Expected a connected single shell")
    else:
        _check_intersections(points, triangles, equations)
        _check(format_name != "step" or len(shells) == 1, "STEP CLOSED_SHELL must be connected")
        gross, cavities = _material(points, triangles, equations, shells, volumes)
        measured.update(topology="manifold", shells=len(shells), cavities=len(cavities),
                        outer_volume=gross * volume_unit, cavity_volume=-sum(cavities) * volume_unit)
    _check(measured["volume"] > 0, "Expected a positive three-dimensional volume")
    if native is not None:
        measured["native"] = native
    return measured
