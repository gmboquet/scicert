"""Static unit and support contracts for source-bound scientific graphs."""

from fractions import Fraction

from scicert.core.errors import VerificationError
from scicert.language.typed_ir import FrameId, SetId, TimeId

from .ast import LanguageError, export
from .exact_wire import format_rational, parse_rational
from .questions import semantic_tree
from .scientific_spatial import DIRECTIONS, common_frame_transition, orientation
from .types import unit_info


SPATIAL_KINDS = {"scalar", "point", "line", "area", "volume", "set"}
DATUM_PLACEHOLDERS = frozenset({"unknown", "unspecified", "none", "open", "ambiguous", "default", "null"})
_LENGTH = list(unit_info("m")[0])
_INDEX_KINDS = {"line": 1, "area": 2, "volume": 3}
ERROR_KINDS = {"numerical", "representation", "model_discrepancy", "initial",
               "parameter", "forcing", "geometry", "measurement"}


def need(condition, code, message, node):
    if not condition:
        raise LanguageError("SCI_RSI_" + code, message, node.span)


def fields(node, required, optional=()):
    need(node.kind == "record_value", "FIELD", "expected a named record", node)
    known = set(required) | set(optional)
    values = {}
    for member in node["members"]:
        key = member["name"]
        need(key in known and key not in values, "FIELD", f"unexpected or repeated field {key}", member)
        values[key] = member["value"]
    missing = set(required) - values.keys()
    need(not missing, "FIELD", f"missing fields: {', '.join(sorted(missing))}", node)
    return values


def elements(node):
    need(node.kind == "array", "FIELD", "expected an array", node)
    return node["items"]


def label(node):
    need(node.kind == "string" and bool(node["value"]), "FIELD", "expected a nonempty name literal", node)
    return node["value"]


def _identifier(node, construct):
    name = label(node)
    try:
        return construct(name).name
    except VerificationError as error:
        raise LanguageError("SCI_RSI_SUPPORT", "invalid support identifier", node.span) from error


def unit(node):
    return _unit_text(label(node), node)


def _unit_text(text, node):
    try:
        dimensions, scale = unit_info(text)
    except LanguageError as error:
        raise LanguageError(error.code, error.message, node.span) from error
    return {"expression": text, "dimension": list(dimensions), "scale": format_rational(scale)}


def annotation_unit(annotation):
    if annotation.kind == "type" and annotation["name"] == "Quantity":
        return _unit_text(annotation["args"][0], annotation)
    return None


def budget(node, *, positive=False, maximum=2**63 - 1):
    is_literal = node.kind == "number" and node["text"].isdigit() and len(node["text"]) <= 19
    need(is_literal, "BUDGET", "expected a bounded integer literal", node)
    bound = int(node["text"])
    need(int(positive) <= bound <= maximum, "BUDGET", "limit is outside the signed 64-bit range", node)
    return bound


def _signed_literal(node):
    if node.kind == "unary" and node["op"] == "-":
        return -1, node["operand"]
    return 1, node


def _bounded_decimal(literal):
    text = literal["text"]
    mantissa, _, exponent = text.lower().partition("e")
    signed_exp = exponent.removeprefix("+").removeprefix("-")
    need(len(mantissa) <= 1024 and len(signed_exp) <= 4
         and (not exponent or abs(int(exponent)) <= 1024), "BUDGET",
         "exact support quantity exceeds the literal budget", literal)
    return Fraction(text)


def _coordinate(node, expected):
    sign, literal = _signed_literal(node)
    need(literal.kind == "quantity", "UNIT", "expected an exact quantity on the declared support", node)
    chart = _unit_text(literal["unit"], literal)
    need(chart["dimension"] == expected, "UNIT", "quantity dimensions disagree with the support", node)
    return sign * _bounded_decimal(literal) * parse_rational(chart["scale"])


def _factor(node):
    need(node.kind == "number", "FIELD", "a scale factor must be a positive exact decimal", node)
    return _bounded_decimal(node)


def _pair(node, decode):
    bounds = elements(node)
    need(len(bounds) == 2, "FIELD", "an enclosure needs two endpoints", node)
    left, right = map(decode, bounds)
    need(left <= right, "SUPPORT", "enclosure bounds are reversed", node)
    return left, right


def _cartesian_axis(axis, chart, direction):
    need(chart["dimension"] == _LENGTH, "UNIT", "Cartesian coordinate units must denote length", axis["unit"])
    need(direction in DIRECTIONS, "SUPPORT", "unsupported signed Cartesian axis", axis["direction"])
    basis, sign = DIRECTIONS[direction]
    origin, calibration = ["0/1", "0/1"], ["1/1", "1/1"]
    if "origin" in axis:
        origin = list(map(format_rational, _pair(axis["origin"], lambda item: _coordinate(item, _LENGTH))))
    if "calibration" in axis:
        factors = _pair(axis["calibration"], _factor)
        need(factors[0] > 0, "SUPPORT", "Cartesian calibration must preserve the declared axis sign", axis["calibration"])
        calibration = list(map(format_rational, factors))
    source = axis.get("source")
    need(source is not None or not (axis.keys() & {"origin", "calibration"}), "SUPPORT",
         "an explicit axis calibration or origin needs a source", axis["id"])
    return {"basis": basis, "sign": sign, "origin_m": origin, "calibration": calibration,
            "calibration_source": None if source is None else label(source)}


def frame(node):
    if node.kind == "string":
        name = _identifier(node, FrameId)
        return {"id": name, "kind": "scalar" if name == "scalar" else "nominal"}
    values = fields(node, {"id", "datum", "axes"}, {"handedness", "vertical"})
    name = _identifier(values["id"], FrameId)
    need(name != "scalar", "SUPPORT", "the scalar marker cannot name a coordinate frame", values["id"])
    cartesian = values["datum"].kind == "record_value"
    conventions = {"handedness", "vertical"}
    need((values.keys() & conventions) == (conventions if cartesian else set()), "SUPPORT",
         "a Cartesian frame declares its datum, handedness and vertical convention together", node)
    axes = []
    for item in elements(values["axes"]):
        axis = fields(item, {"id", "unit", "direction"}, {"origin", "calibration", "source"} if cartesian else ())
        chart = unit(axis["unit"])
        direction = label(axis["direction"])
        axes.append({"id": label(axis["id"]), "unit": chart, "direction": direction,
                     **(_cartesian_axis(axis, chart, direction) if cartesian else {})})
    need(bool(axes) and len({axis["id"] for axis in axes}) == len(axes), "SUPPORT",
         "a coordinate frame needs distinct axis names", values["axes"])
    if not cartesian:
        return {"id": name, "kind": "coordinate", "datum": label(values["datum"]), "axes": axes}

    need(len({axis["basis"] for axis in axes}) == len(axes), "SUPPORT",
         "multiple axes cannot name the same physical axis", values["axes"])
    handedness, vertical = label(values["handedness"]), label(values["vertical"])
    need(handedness == ("right" if orientation(axes) > 0 else "left"), "SUPPORT",
         "handedness disagrees with axis order or direction", values["handedness"])
    vertical_sign = next((axis["sign"] for axis in axes if axis["basis"] == 2), 0)
    need(vertical == {-1: "down", 0: "none", 1: "up"}[vertical_sign], "SUPPORT",
         "vertical convention disagrees with the signed vertical axis", values["vertical"])
    datum_fields = fields(values["datum"], {"horizontal", "epoch"}, {"vertical"} if vertical_sign else ())
    need(not vertical_sign or "vertical" in datum_fields, "SUPPORT",
         "a vertical axis requires a specific vertical datum", values["datum"])
    datum = {key: label(value) for key, value in datum_fields.items()}
    need(all(value.casefold() not in DATUM_PLACEHOLDERS and value == value.strip()
             for value in datum.values()), "SUPPORT", "datum components must identify a specific reference", values["datum"])
    return {"id": name, "kind": "cartesian", "datum": datum, "axes": axes,
            "handedness": handedness, "vertical": vertical}


def time(node):
    if node.kind == "string":
        return {"clock": _identifier(node, TimeId), "kind": "nominal"}
    values = fields(node, {"clock", "epoch", "kind", "bounds", "endpoints"})
    kind, closure = label(values["kind"]), label(values["endpoints"])
    bounds = elements(values["bounds"])
    need(kind in {"point", "interval", "duration"} and len(bounds) == 2, "SUPPORT",
         "a clock support needs a kind and two exact bounds", node)
    dimensions = unit_info("s")[0]
    seconds = [_coordinate(bound, list(dimensions)) for bound in bounds]
    if kind == "point":
        valid = closure == "closed" and seconds[0] == seconds[1]
    else:
        valid = closure in {"closed", "left_closed", "right_closed", "open"} and seconds[0] < seconds[1]
    need(valid and (kind != "duration" or seconds[0] >= 0), "SUPPORT",
         "point/interval bounds and endpoint convention must agree", node)
    return {"clock": _identifier(values["clock"], TimeId), "epoch": label(values["epoch"]),
            "kind": kind, "endpoints": closure, "seconds": [format_rational(value) for value in seconds]}


def _native_coordinate(node, axis):
    return _coordinate(node, _LENGTH) / parse_rational(axis["unit"]["scale"])


def _index_axis(node, frame_axis):
    row = fields(node, {"axis", "start", "count", "anchor", "origin", "spacing"})
    axis = label(row["axis"])
    need(axis == frame_axis["id"], "SUPPORT", "index axes must follow the declared frame order", row["axis"])
    sign, start = _signed_literal(row["start"])
    start = sign * budget(start, maximum=2**63 if sign < 0 else 2**63 - 1)
    count = budget(row["count"], positive=True)
    need(start + count - 1 < 2**63, "BUDGET", "index domain exceeds the signed 64-bit range", row["count"])
    anchor = label(row["anchor"])
    need(anchor in {"centre", "edge"}, "SUPPORT", "index origin must be a cell centre or leading edge", row["anchor"])
    origin = _native_coordinate(row["origin"], frame_axis)
    spacing = _native_coordinate(row["spacing"], frame_axis)
    need(spacing > 0, "SUPPORT", "cell spacing must be strictly positive in native index order", row["spacing"])
    return {"axis": axis, "start": start, "count": count, "anchor": anchor,
            "origin": format_rational(origin), "spacing": format_rational(spacing)}


def space(node, frame_value=None):
    if node.kind == "string":
        return {"id": _identifier(node, SetId), "kind": "nominal"}
    values = fields(node, {"id", "kind"}, {"index", "point"})
    kind = label(values["kind"])
    need(kind in SPATIAL_KINDS, "SUPPORT", "unknown spatial measure", values["kind"])
    result = {"id": _identifier(values["id"], SetId), "kind": kind}
    if not ({"index", "point"} & values.keys()):
        return result
    need(frame_value is not None and frame_value["kind"] == "cartesian", "SUPPORT",
         "coordinates and index domains require a complete Cartesian frame", node)
    axes = frame_value["axes"]
    if "point" in values:
        entries = elements(values["point"])
        need(kind == "point" and "index" not in values and len(entries) == len(axes), "SUPPORT",
             "point coordinates must have one value per axis in frame order", values["point"])
        result["point"] = [format_rational(_native_coordinate(entry, axis))
                           for entry, axis in zip(entries, axes, strict=True)]
    else:
        entries = elements(values["index"])
        need(_INDEX_KINDS.get(kind) == len(axes) == len(entries), "SUPPORT",
             "a line, area or volume needs one index domain per frame axis", values["index"])
        result["index"] = [_index_axis(row, axis) for row, axis in zip(entries, axes, strict=True)]
    return result


def support(frame_value, space_value, time_value):
    return {"frame": frame_value, "space": space_value, "time": time_value}


def equal_support(actual, expected, node, message):
    need(actual == expected, "SUPPORT", message, node)


def uncertainty(node):
    """Keep independent error sources and exact enclosures separate."""
    records = []
    for item in elements(node):
        declaration = fields(item, {"source", "category", "unit", "support", "enclosure"})
        source, category = label(declaration["source"]), label(declaration["category"])
        need(category in ERROR_KINDS, "FIELD", "unknown uncertainty category", declaration["category"])
        chart = unit(declaration["unit"])
        enclosed = declaration["enclosure"]
        if enclosed.kind == "string":
            need(label(enclosed) == "open", "BOUND_OPEN", "unknown enclosures use an explicit open marker", enclosed)
            bounds = None
        else:
            terms = elements(enclosed)
            need(len(terms) == 2, "FIELD", "an enclosure needs two endpoints", enclosed)
            bounds = [_coordinate(term, chart["dimension"]) for term in terms]
            need(bounds[0] <= bounds[1], "TYPE", "uncertainty enclosure bounds are reversed", enclosed)
            scale = Fraction(chart["scale"])
            bounds = [format_rational(bound / scale) for bound in bounds]
        records.append({"source": source, "category": category, "unit": chart,
                        "support": semantic_tree(declaration["support"]), "bounds": bounds, "at": export(item.span)})
    return records


def transform(node, actual, expected, source_support, target_support, source_unit, target_unit):
    """Resolve a finite Cartesian route and retain its adoption obligation."""
    spec = fields(node, {"from", "to", "method", "uncertainty"}, {"via"})
    old, new = label(spec["from"]), label(spec["to"])
    need(old == actual and new == expected, "SUPPORT", "transform must bind the actual and requested supports", node)
    method = label(spec["method"])
    need(method in {"identity", "cartesian_affine"}, "SUPPORT", "unsupported scientific transform method", spec["method"])
    need(source_unit["dimension"] == target_unit["dimension"] and source_unit["scale"] == target_unit["scale"],
         "UNIT", "a coordinate transform cannot change the measured quantity or its unit scale", node)
    need(source_support is not None and target_support is not None, "SUPPORT",
         "a coordinate transform needs declared endpoint supports", node)
    result = {"from": old, "to": new, "method": method, "uncertainty": uncertainty(spec["uncertainty"]),
              "status": "OPEN_ADOPTION"}
    if method == "identity":
        need("via" not in spec, "SUPPORT", "an identity transform has no intermediate frame", node)
        equal_support(source_support, target_support, node, "an identity transform cannot change support")
        return result

    need(source_support["time"] == target_support["time"], "SUPPORT", "Cartesian transport cannot change time support", node)
    intermediates = elements(spec["via"]) if "via" in spec else []
    need(len(intermediates) <= 16, "BUDGET", "Cartesian route admits at most sixteen intermediate frames", node)
    route = [source_support["frame"], *(frame(entry) for entry in intermediates), target_support["frame"]]
    need(all(chart is not None and chart["kind"] == "cartesian" for chart in route), "SUPPORT",
         "Cartesian transport requires complete frames with explicit datums", node)
    datum = route[0]["datum"]
    basis = {axis["basis"] for axis in route[0]["axes"]}
    charts = {}
    for chart in route:
        need(chart["datum"] == datum and {axis["basis"] for axis in chart["axes"]} == basis, "SUPPORT",
             "Cartesian route changes its datum, reference epoch or physical axes", node)
        need(chart["id"] not in charts or charts[chart["id"]] == chart, "SUPPORT",
             "one frame name cannot acquire a different coordinate convention in a route", node)
        charts[chart["id"]] = chart
    left, right = source_support["space"], target_support["space"]
    domain = "point" if left["kind"] == "point" else "index"
    need(left["kind"] == right["kind"] and domain in left and domain in right, "SUPPORT",
         "Cartesian transport needs explicit point or grid geometry of the same measure kind", node)
    try:
        result["geometry"] = common_frame_transition(route, left, right)
    except VerificationError as error:
        raise LanguageError("SCI_RSI_SUPPORT", "Cartesian chart exceeds the admitted exact frame contract", node.span) from error
    if any(entry["bounds"] != ["0/1", "0/1"] for entry in result["uncertainty"]):
        result["geometry"]["coincidence"] = "OPEN_GEOMETRY"
    return result
