"""Exact planar STEP import, with a deliberately small Part 21 grammar.

Admit a single root representation. Verify straight edges against their
vertices, plane equations and any supplied parametric line representations.
Reject unsupported shapes rather than using an approximate bounding box.
"""
from collections import Counter
from fractions import Fraction
import re

from .geometry import _area_vector, _cad_surface, _check, _closed_lines, _cross, _dot, _number, _sub


_TOKEN = re.compile(
    r"\s+|/\*.*?\*/|'(?:[^']|'')*'|END-ISO-10303-21|ISO-10303-21|#[1-9]\d{0,8}"
    r"|\.[A-Z0-9_]+\.|[A-Z][A-Z0-9_]*|[(),;=*$]|[+-]?\d+(?:\.\d*)?(?:E[+-]?\d+)?",
    re.S,
)
_METADATA = {
    "APPLICATION_PROTOCOL_DEFINITION", "APPLICATION_CONTEXT", "PRODUCT_CONTEXT",
    "PRODUCT_DEFINITION_CONTEXT", "PRODUCT", "PRODUCT_DEFINITION",
    "PRODUCT_DEFINITION_FORMATION", "PRODUCT_DEFINITION_SHAPE",
    "PRODUCT_RELATED_PRODUCT_CATEGORY", "SHAPE_DEFINITION_REPRESENTATION",
}
_METRE = {"$": 1, ".MILLI.": Fraction(1, 1000), ".CENTI.": Fraction(1, 100),
          ".MICRO.": Fraction(1, 10**6), ".KILO.": 1000}


def _tokens(text):
    cursor = 0
    for match in _TOKEN.finditer(text):
        _check(match.start() == cursor, f"Invalid STEP syntax at byte {cursor}")
        token = match[0]
        cursor = match.end()
        if not token.isspace() and not token.startswith("/*"):
            yield token
    _check(cursor == len(text), "Invalid STEP trailer")


def _parse(text):
    tokens = iter(_tokens(text))
    current = next(tokens, None)
    references = set()

    def take(expected=None):
        nonlocal current
        _check(current is not None and (expected is None or current == expected),
               f"Invalid STEP syntax, expected {expected or 'a token'}")
        token, current = current, next(tokens, None)
        return token

    def arguments(depth=0):
        _check(depth <= 6, "Excessive STEP nesting")
        take("(")
        result = []
        if current != ")":
            while True:
                if current == "(":
                    result.append(arguments(depth + 1))
                else:
                    token = take()
                    if token.startswith("#"):
                        references.add(token)
                    if token == "LENGTH_MEASURE":
                        token = arguments(depth + 1)
                        _check(len(token) == 1, "Invalid STEP length measure")
                        token = token[0]
                    result.append(token)
                if current != ",":
                    break
                take(",")
        take(")")
        return tuple(result)

    def record():
        name = take()
        _check(name[0].isalpha(), "Expected a STEP entity name")
        return name, arguments()

    for token in ("ISO-10303-21", ";", "HEADER", ";"):
        take(token)
    header = {}
    for _ in range(3):
        key, fields = record()
        header[key] = fields
        take(";")
    _check(header.keys() == {"FILE_NAME", "FILE_SCHEMA", "FILE_DESCRIPTION"} and
           len(header["FILE_NAME"]) == 7 and len(header["FILE_DESCRIPTION"]) == 2,
           "Invalid STEP header")
    schema = header["FILE_SCHEMA"]
    _check(len(schema) == 1 and type(schema[0]) is tuple and len(schema[0]) == 1 and
           type(schema[0][0]) is str and re.fullmatch(
               r"'(?:AUTOMOTIVE_DESIGN|CONFIG_CONTROL_DESIGN|AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF)"
               r"(?: \{[ 0-9]+\})?'", schema[0][0]), "Unsupported STEP schema")
    for token in ("ENDSEC", ";", "DATA", ";"):
        take(token)
    table = {}
    while current != "ENDSEC":
        key = take()
        _check(key.startswith("#") and key not in table and len(table) < 4096,
               "Duplicate, invalid or excessive STEP entity")
        take("=")
        parts = {}
        complex_entity = current == "("
        if complex_entity:
            take("(")
        while True:
            name, fields = record()
            _check(name not in parts and len(parts) < 8, f"Invalid STEP complex entity {key}")
            parts[name] = fields
            if not complex_entity or current == ")":
                break
        if complex_entity:
            take(")")
        take(";")
        table[key] = parts
    for token in ("ENDSEC", ";", "END-ISO-10303-21", ";"):
        take(token)
    _check(current is None and references <= table.keys(), "Extra STEP data or missing reference")
    return table


def _sense(value):
    _check(value in (".T.", ".F."), "Invalid STEP orientation")
    return value == ".T."


def _refs(values, lo, hi):
    _check(type(values) is tuple and lo <= len(values) <= hi and
           all(type(v) is str and v.startswith("#") for v in values),
           "Invalid STEP reference list")
    return values


def _real(token):
    _check(type(token) is str, "Expected a STEP number")
    return _number(token)


class _Solid:
    def __init__(self, table):
        self.table = table
        self.visited = set()
        self.edge_uses = Counter()
        self.boundary_uses = set()
        self.vertices = {}

    def parts(self, ref):
        _check(type(ref) is str and ref in self.table, "Expected a STEP entity reference")
        self.visited.add(ref)
        return self.table[ref]

    def entity(self, ref, name, size):
        parts = self.parts(ref)
        _check(parts.keys() == {name} and len(parts[name]) == size, f"Expected STEP {name} at {ref}")
        return parts[name]

    def context(self, ref, scale):
        context = self.parts(ref)
        required = {"GEOMETRIC_REPRESENTATION_CONTEXT", "GLOBAL_UNIT_ASSIGNED_CONTEXT",
                    "REPRESENTATION_CONTEXT"}
        _check(required <= context.keys() <= required | {"GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT"} and
               context["GEOMETRIC_REPRESENTATION_CONTEXT"] == ("3",) and
               len(context["GLOBAL_UNIT_ASSIGNED_CONTEXT"]) == 1, "Expected 3D STEP units")
        dimensions = {}
        for unit_ref in _refs(context["GLOBAL_UNIT_ASSIGNED_CONTEXT"][0], 1, 3):
            unit = self.parts(unit_ref)
            kind = unit.keys() - {"SI_UNIT", "NAMED_UNIT"}
            _check(len(kind) == 1 and unit.get("NAMED_UNIT") == ("*",) and
                   len(unit.get("SI_UNIT", ())) == 2, f"Unsupported STEP unit at {unit_ref}")
            name = kind.pop()
            _check(name not in dimensions and not unit[name], "Duplicate or malformed STEP unit")
            dimensions[name] = (unit_ref, unit["SI_UNIT"])
        _check("LENGTH_UNIT" in dimensions, "Missing STEP length unit")
        length, (prefix, base) = dimensions.pop("LENGTH_UNIT")
        _check(base == ".METRE." and _METRE.get(prefix) == scale, "STEP units disagree with the study")
        for name, (_, unit) in dimensions.items():
            _check(unit == ("$", {"PLANE_ANGLE_UNIT": ".RADIAN.", "SOLID_ANGLE_UNIT": ".STERADIAN."}.get(name)),
                   "Unsupported STEP angular unit")
        if "GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT" in context:
            uncertainties = context["GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT"]
            _check(len(uncertainties) == 1, "Invalid STEP uncertainty record")
            for item in _refs(uncertainties[0], 1, 1):
                value, unit_ref, _, _ = self.entity(item, "UNCERTAINTY_MEASURE_WITH_UNIT", 4)
                _check(unit_ref == length and _real(value) >= 0, "Invalid STEP uncertainty unit or value")

    def vector(self, ref, kind, dim=3):
        _, components = self.entity(ref, kind, 2)
        _check(type(components) is tuple and len(components) == dim, f"Invalid STEP coordinates at {ref}")
        return tuple(map(_real, components))

    def frame(self, ref):
        _, pos, z, x = self.entity(ref, "AXIS2_PLACEMENT_3D", 4)
        origin = self.vector(pos, "CARTESIAN_POINT")
        _check((z == "$") == (x == "$"), "Incomplete STEP placement axes")
        normal = self.vector(z, "DIRECTION") if z != "$" else (0, 0, 1)
        basis = self.vector(x, "DIRECTION") if x != "$" else (1, 0, 0)
        _check(any(normal) and any(basis) and not _dot(normal, basis), "Invalid STEP placement axes")
        return origin, basis, _cross(normal, basis), normal

    def plane(self, ref):
        _, frame = self.entity(ref, "PLANE", 2)
        return self.frame(frame)

    def line(self, ref, dim):
        _, pos, vector = self.entity(ref, "LINE", 3)
        _, unit, magnitude = self.entity(vector, "VECTOR", 3)
        direction = self.vector(unit, "DIRECTION", dim)
        _check(_real(magnitude) > 0 and any(direction), "Invalid STEP line direction")
        return self.vector(pos, "CARTESIAN_POINT", dim), direction

    def parametric_line(self, ref, point, direction):
        _, plane, definition = self.entity(ref, "PCURVE", 3)
        _, items, ctx = self.entity(definition, "DEFINITIONAL_REPRESENTATION", 3)
        context = self.parts(ctx)
        _check(context.keys() == {"GEOMETRIC_REPRESENTATION_CONTEXT", "PARAMETRIC_REPRESENTATION_CONTEXT",
                                  "REPRESENTATION_CONTEXT"} and
               context["GEOMETRIC_REPRESENTATION_CONTEXT"] == ("2",), "Invalid STEP parameter space")
        uv, delta = self.line(_refs(items, 1, 1)[0], 2)
        origin, x, y, _ = self.plane(plane)
        _check(_dot(x, x) == _dot(y, y) == 1, "Parametric STEP lines require exact unit axes")
        start = tuple(o + a*uv[0] + b*uv[1] for o, a, b in zip(origin, x, y))
        slope = tuple(a*delta[0] + b*delta[1] for a, b in zip(x, y))
        _check(not any(_cross(direction, _sub(start, point))) and not any(_cross(slope, direction))
               and _dot(slope, direction) > 0, f"STEP parameter line {ref} disagrees with 3D line")
        return plane

    def edge(self, ref, plane):
        _check(ref not in self.boundary_uses, "Repeated STEP oriented edge")
        self.boundary_uses.add(ref)
        _, first, last, edge, orientation = self.entity(ref, "ORIENTED_EDGE", 5)
        self.edge_uses[edge] += 1
        _check(self.edge_uses[edge] <= 2, "Repeated STEP edge")
        _check(first == last == "*", "Expected derived STEP edge endpoints")
        _, a, b, curve, same = self.entity(edge, "EDGE_CURVE", 5)
        points = []
        for vertex in (a, b):
            _, position = self.entity(vertex, "VERTEX_POINT", 2)
            p = self.vector(position, "CARTESIAN_POINT")
            _check(self.vertices.setdefault(p, vertex) == vertex, "Coincident STEP vertices")
            points.append(p)
        if "SURFACE_CURVE" in self.parts(curve):
            _, line, pcurves, preferred = self.entity(curve, "SURFACE_CURVE", 4)
            _check(preferred in (".CURVE_3D.", ".PCURVE_S1.", ".PCURVE_S2."), "Unknown STEP curve type")
            point, direction = self.line(line, 3)
            planes = {self.parametric_line(p, point, direction) for p in _refs(pcurves, 2, 2)}
            _check(len(planes) == 2 and plane in planes, "STEP surface curve misses its face")
        else:
            point, direction = self.line(curve, 3)
        _check(all(not any(_cross(direction, _sub(p, point))) for p in points) and
               (_dot(direction, _sub(points[1], points[0])) > 0) == _sense(same),
               f"STEP edge {edge} disagrees with its line")
        return points if _sense(orientation) else points[::-1]

    def face(self, ref, faceted):
        _, bounds, plane, same = self.entity(ref, "FACE_SURFACE" if faceted else "ADVANCED_FACE", 4)
        bound = _refs(bounds, 1, 1)[0]
        name = "FACE_OUTER_BOUND" if "FACE_OUTER_BOUND" in self.parts(bound) else "FACE_BOUND"
        _, loop, orientation = self.entity(bound, name, 3)
        _, items = self.entity(loop, "POLY_LOOP" if faceted else "EDGE_LOOP", 2)
        references = _refs(items, 3, 64)
        if faceted:
            polygon = []
            for point in references:
                p = self.vector(point, "CARTESIAN_POINT")
                _check(self.vertices.setdefault(p, point) == point, "Coincident STEP vertices")
                polygon.append(p)
        else:
            polygon = _closed_lines([self.edge(e, plane) for e in references])
        if not _sense(orientation):
            polygon.reverse()
        origin, _, _, normal = self.plane(plane)
        _check(all(_dot(normal, _sub(p, origin)) == 0 for p in polygon) and
               (_dot(_area_vector(polygon), normal) > 0) == _sense(same),
               f"STEP plane or winding inconsistent at {ref}")
        return polygon

    def read(self, scale, entity=None):
        roots = [key for key, row in self.table.items()
                 if {"ADVANCED_BREP_SHAPE_REPRESENTATION", "FACETED_BREP_SHAPE_REPRESENTATION"} & row.keys()]
        _check(len(roots) == 1, "Expected one faceted or planar STEP boundary representation")
        root = roots[0]
        _check(len(self.parts(root)) == 1, "Invalid STEP shape representation")
        name = next(iter(self.parts(root)))
        faceted = name == "FACETED_BREP_SHAPE_REPRESENTATION"
        _, items, ctx = self.entity(root, name, 3)
        self.context(ctx, scale)
        solids = []
        for item in _refs(items, 1, 2):
            if "AXIS2_PLACEMENT_3D" in self.parts(item):
                origin, x, _, z = self.frame(item)
                _check(not any(origin) and x == (1, 0, 0) and z == (0, 0, 1), "Unsupported STEP global transform")
            else:
                solids.append(item)
        _check(len(solids) == 1, "Expected one STEP solid")
        body = solids[0]
        if entity is not None:
            _check(entity == body, f"Expected registered STEP body {body}, received {entity}")
        _, shell = self.entity(body, "FACETED_BREP" if faceted else "MANIFOLD_SOLID_BREP", 2)
        _, faces = self.entity(shell, "CLOSED_SHELL", 2)
        references = _refs(faces, 4, 512)
        _check(len(set(references)) == len(references), "Repeated STEP face")
        surface = _cad_surface(self.face(face, faceted) for face in references)
        _check(all(n == 2 for n in self.edge_uses.values()), "Incomplete STEP edge sharing")
        for key in self.table.keys() - self.visited:
            _check(len(self.table[key]) == 1 and self.table[key].keys() <= _METADATA,
                   f"Unsupported or unused STEP entity {key}")
            if "SHAPE_DEFINITION_REPRESENTATION" in self.table[key]:
                relation = self.table[key]["SHAPE_DEFINITION_REPRESENTATION"]
                _check(len(relation) == 2 and relation[1] == root, "Unrelated STEP shape definition")
        if entity is None:
            return surface
        return (*surface, {"entity": entity, "representation": root, "shell": shell,
                           "faces": list(references),
                           "trimming": "exact_planar_outer_polygon", "winding": "native_checked"})


def read_step(text, scale, *, entity=None):
    return _Solid(_parse(text)).read(scale, entity)
