"""Read selected fixed-width ASCII IGES solids without a CAD kernel.

The planar surface profile uses a single group of explicitly trimmed faces.
Its trim references must describe a closed, consistently wound shell in 3D.
"""
from fractions import Fraction
import re

from .geometry import _area_vector, _cad_surface, _check, _closed_lines, _cross, _dot, _number


_UNITS = {"2": ("MM", Fraction(1, 1000)), "6": ("M", 1), "10": ("CM", Fraction(1, 100))}
_FORMS = {402: 1, 144: 0, 142: 0, 108: 0, 102: 0, 110: 0, 150: 0, 152: 0}
_STRING = re.compile(r"([0-9]{1,5})[Hh]")


def _integer(s):
    _check(type(s) is str and re.fullmatch(r"[ ]*\d{1,8}", s), "Expected an IGES integer")
    return int(s)


def _real(s):
    _check(type(s) is str, "Expected an IGES number")
    return _number(s.replace("D", "E").replace("d", "e"))


def _fields(text):
    """Read delimited parameter fields, including length-prefixed metadata strings."""
    result = []
    pos = 0
    while True:
        while pos < len(text) and text[pos] == " ":
            pos += 1
        match = _STRING.match(text, pos)
        if match:
            end = match.end() + int(match[1])
            value = (text[match.end():end],)
            pos = end
            while pos < len(text) and text[pos] == " ":
                pos += 1
        else:
            start = pos
            while pos < len(text) and text[pos] not in ",;":
                pos += 1
            value = text[start:pos].strip()
        _check(pos < len(text) and text[pos] in ",;" and len(result) < 516, "Malformed IGES fields")
        result.append(value)
        pos += 1
        if text[pos-1] == ";":
            _check(not text[pos:].strip(), "Trailing IGES parameters")
            return result


def _sections(text, scale):
    sections = {key: [] for key in "SGDPT"}
    prior = "S"
    for line in text.splitlines():
        _check(len(line) == 80, "Expected 80 columns per IGES record")
        key = line[72]
        _check(key in sections and "SGDPT".index(prior) <= "SGDPT".index(key) and
               _integer(line[73:]) == len(sections[key]) + 1, "Invalid IGES section or sequence")
        sections[key].append(line[:72])
        prior = key
    _check(all(sections.values()) and len(sections["T"]) == 1, "Incomplete IGES file")
    end = sections["T"][0]
    for i, key in enumerate("SGDP"):
        _check(end[i*8] == key and _integer(end[i*8+1:i*8+8]) == len(sections[key]),
               "Wrong IGES section count")
    _check(not end[32:].strip(), "Unsupported IGES termination data")
    header = _fields("".join(sections["G"]))
    _check(21 <= len(header) <= 26 and header[0] in ("", (",",)) and header[1] in ("", (";",))
           and _real(header[12]) == 1, "Unsupported IGES delimiters or scale")
    _check(header[13] in _UNITS and type(header[14]) is tuple and
           _UNITS[header[13]] == (header[14][0].upper(), scale), "IGES units disagree with the study")
    _check(_real(header[18]) > 0, "Invalid IGES resolution")
    return sections["D"], sections["P"]


def _directory(text, scale):
    records, parameters = _sections(text, scale)
    _check(len(records) % 2 == 0, "Unpaired IGES directory record")
    next_line = 1
    table = {}
    for i in range(0, len(records), 2):
        key = i + 1
        first, second = records[i:i+2]
        kind, start = _integer(first[:8]), _integer(first[8:16])
        size, form = _integer(second[24:32]), _integer(second[32:40])
        _check(kind == _integer(second[:8]) and _FORMS.get(kind) == form,
               f"Unsupported IGES type or form at directory record {key}")
        for field in (first[16:24], first[40:48], first[48:56], first[56:64]):
            _check(not field.strip() or _integer(field) == 0, "Unsupported IGES transform, view or reference")
        _check(first[64:66] == "00" and first[66:68] in ("00", "01", "02") and
               first[68:70] in ("00", "05") and first[70:72] == "00", "Unsupported IGES status")
        _check(start == next_line and 1 <= size <= len(parameters) - start + 1, "Invalid IGES parameter span")
        chunk = parameters[start-1:start-1+size]
        next_line += size
        _check(all(row[64] == " " and _integer(row[65:]) == key for row in chunk),
               "Wrong IGES parameter owner")
        data = _fields("".join(row[:64] for row in chunk))
        _check(_integer(data[0]) == kind, "IGES parameter type differs from directory")
        table[key] = (kind, data[1:])
    _check(next_line == len(parameters) + 1, "Unused IGES parameters")
    return table


def _primitive(kind, fields):
    dimensions = 3 if kind == 150 else 4
    _check(len(fields) in (dimensions, dimensions + 3, dimensions + 9),
           "Expected explicit IGES lengths and optional placement")
    lx, ly, lz = map(_real, fields[:3])
    end = lx if kind == 150 else _real(fields[3])
    _check(min(lx, ly, lz) > 0 and (kind == 150 or 0 <= end < lx), "Invalid IGES block or wedge")
    pose = list(map(_real, fields[dimensions:]))
    origin = pose[:3] or [0, 0, 0]
    x, z = pose[3:6] or [1, 0, 0], pose[6:] or [0, 0, 1]
    _check(_dot(x, x) == _dot(z, z) == 1 and _dot(x, z) == 0, "Nonorthonormal IGES axes")
    y = _cross(z, x)
    base = [(0, 0), (lx, 0)] + ([(end, ly)] if end else []) + [(0, ly)]

    def vertex(u, v, w):
        return tuple(o + a*u + b*v + c*w for o, a, b, c in zip(origin, x, y, z))

    low, high = [[vertex(u, v, w) for u, v in base] for w in (0, lz)]
    walls = [[low[i-1], low[i], high[i], high[i-1]] for i in range(len(base))]
    return _cad_surface([low[::-1], high, *walls])


def read_iges(text, scale, *, entity=None):
    table = _directory(text, scale)
    if len(table) == 1:
        kind, fields = table[1]
        _check(kind in (150, 152), "Expected an IGES block or wedge")
        geometry = _primitive(kind, fields)
        if entity is None:
            return geometry
        _check(entity == "D1", f"Expected registered IGES entity D1, received {entity}")
        return (*geometry, {"entity": entity, "primitive": kind, "trimming": "primitive_closed",
                            "winding": "native_checked"})

    used = set()

    def get(key, kind, count=None):
        ref = _integer(key)
        _check(ref in table and table[ref][0] == kind and ref not in used,
               f"Expected unique IGES type {kind} at {ref}")
        used.add(ref)
        data = table[ref][1]
        _check(count is None or len(data) == count, f"Invalid IGES parameters at {ref}")
        return data

    def trim(key):
        plane, outer, holes, curve = get(key, 144, 4)
        _check((outer, holes) == ("1", "0"), "Expected one IGES outer trim and no holes")
        p = get(plane, 108, 9)
        n, offset = tuple(map(_real, p[:3])), _real(p[3])
        _check(any(n) and p[4] == "0" and _real(p[8]) >= 0, "Invalid IGES plane")
        # Consume and type-check the display symbol coordinates even when its size is zero.
        for coordinate in p[5:8]:
            _real(coordinate)
        method, parent, param, edge_list, preference = get(curve, 142, 5)
        _check(method in ("0", "1", "2", "3") and parent == plane and param == "0" and preference == "2", "Expected explicit 3D IGES trim")
        edges = get(edge_list, 102)
        _check(edges and _integer(edges[0]) == len(edges)-1, "Wrong IGES edge count")
        segments = []
        for ref in edges[1:]:
            data = tuple(map(_real, get(ref, 110, 6)))
            segments.append((data[:3], data[3:]))
        boundary = _closed_lines(segments)
        _check(all(_dot(n, point) == offset for point in boundary) and
               _dot(n, _area_vector(boundary)) > 0, f"IGES plane or winding inconsistent at {plane}")
        return boundary

    groups = [str(key) for key, (kind, _) in table.items() if kind == 402]
    _check(len(groups) == 1, "Expected one group of IGES plane trims")
    group = get(groups[0], 402)
    _check(group and _integer(group[0]) == len(group) - 1, "Wrong IGES face count")
    surface = _cad_surface(trim(key) for key in group[1:])
    _check(used == table.keys(), "Unused IGES entity")
    if entity is None:
        return surface
    identifier = "D" + groups[0]
    _check(entity == identifier, f"Expected registered IGES entity {identifier}, received {entity}")
    return (*surface, {"entity": entity, "faces": ["D" + str(_integer(face)) for face in group[1:]],
                       "trimming": "exact_planar_outer_polygon", "winding": "native_checked"})
