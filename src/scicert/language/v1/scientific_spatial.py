"""Exact common-frame geometry for the scientific source graph."""

from fractions import Fraction
from math import prod

from scicert.core.scientific_types import decode_declaration, encode_declaration, frame_jacobian, transform_point

from .exact_wire import format_rational, parse_rational


# Aliases for the same signed local axes. This is a Cartesian chart, including
# for the compass spellings. Longitude and latitude use different geometry.
DIRECTIONS = {
    "east": (0, 1), "west": (0, -1), "north": (1, 1), "south": (1, -1), "up": (2, 1), "down": (2, -1),
    "positive_x": (0, 1), "negative_x": (0, -1), "positive_y": (1, 1), "negative_y": (1, -1),
    "positive_z": (2, 1), "negative_z": (2, -1),
}
BASIS = ("x", "y", "z")


def orientation(axes):
    order = [axis["basis"] for axis in axes]
    inversions = sum(left > right for index, left in enumerate(order) for right in order[index + 1:])
    return (-1)**inversions * prod(axis["sign"] for axis in axes)


def _wire(bounds):
    return [format_rational(bound) for bound in bounds]


def _product(left, right):
    products = [first * second for first in left for second in right]
    return min(products), max(products)


def _point_bounds(coordinate, origin, signed_scale):
    lower, upper = _product(coordinate, signed_scale)
    return lower + origin[0], upper + origin[1]


def _axis_map(axis, index):
    magnitude = tuple(parse_rational(factor) * parse_rational(axis["unit"]["scale"])
                      for factor in axis["calibration"])
    signed = tuple(sorted(axis["sign"] * factor for factor in magnitude))
    origin = tuple(map(parse_rational, axis["origin_m"]))
    return {"native_index": index, "magnitude": magnitude, "scale": signed, "origin": origin}


def _nominal_map(chart, ordered):
    dimension = len(ordered)
    matrix, translations = [], []
    for mapping in ordered:
        row = ["0/1"] * dimension
        row[mapping["native_index"]] = format_rational(sum(mapping["scale"]) / 2)
        matrix.append(row)
        translations.append(format_rational(sum(mapping["origin"]) / 2))
    declaration = decode_declaration(encode_declaration("local-chart", "frame", {
        "dimension": dimension, "parent": "physical",
        "transform": {"matrix": matrix, "translation": translations},
    }))
    return {"declaration": declaration.denotation_digest, "common_axes": sorted(axis["basis"] for axis in chart["axes"]),
            "matrix": matrix, "jacobian": frame_jacobian(declaration),
            "translation_m": transform_point(declaration, ["0/1"] * dimension)["coordinates"]}


def common_chart(chart):
    native = {axis["basis"]: _axis_map(axis, index) for index, axis in enumerate(chart["axes"])}
    ordered = [native[basis] for basis in sorted(native)]
    absolute = (prod(axis["magnitude"][0] for axis in ordered), prod(axis["magnitude"][1] for axis in ordered))
    sign = orientation(chart["axes"])
    return ordered, {
        "frame": chart["id"], "handedness": chart["handedness"], "vertical": chart["vertical"],
        "nominal": _nominal_map(chart, ordered),
        "jacobian": {"absolute": _wire(absolute), "signed": _wire(sorted(sign * bound for bound in absolute))},
        "axis_maps": [
            {"native_axis": chart["axes"][axis["native_index"]]["id"],
             "calibration_source": chart["axes"][axis["native_index"]]["calibration_source"],
             "metres_per_native_unit": _wire(axis["scale"]), "origin_m": _wire(axis["origin"])}
            for axis in ordered
        ],
    }


def native_grid_edges(grid):
    """Read the leading and trailing cell edges in native axis order."""
    first = parse_rational(grid["origin"])
    spacing = parse_rational(grid["spacing"])
    if grid["anchor"] == "centre":
        first -= spacing / 2
    return first, first + grid["count"] * spacing


def _grid_axis(grid, mapping):
    first, last = native_grid_edges(grid)
    spacing = parse_rational(grid["spacing"])
    lower, upper = (_point_bounds((v, v), mapping["origin"], mapping["scale"]) for v in (first, last))
    direction = 1 if mapping["scale"][0] > 0 else -1
    if direction < 0:
        lower, upper = upper, lower
    return {"lower_edge_m": _wire(lower), "upper_edge_m": _wire(upper),
            "cell_width_m": _wire(spacing * size for size in mapping["magnitude"]),
            "count": grid["count"], "start": grid["start"],
            "index_at_lower_edge": grid["start"] if direction > 0 else grid["start"] + grid["count"] - 1,
            "native_index_direction": direction}


def common_footprint(space, ordered):
    if space["kind"] == "point":
        native = tuple(map(parse_rational, space["point"]))
        return {"point_m": [_wire(_point_bounds((native[axis["native_index"]],) * 2, axis["origin"], axis["scale"]))
                            for axis in ordered]}
    axes = [_grid_axis(space["index"][axis["native_index"]], axis) for axis in ordered]
    size = [prod(parse_rational(axis["cell_width_m"][endpoint]) for axis in axes) for endpoint in (0, 1)]
    return {"index_axes": axes, "cell_measure_si": _wire(size), "measure_length_power": len(axes)}


def exact_footprint_match(left, right):
    """Only singleton physical coordinates prove index-for-index coincidence."""
    if "point_m" in left:
        return _same_singletons(left["point_m"], right["point_m"])
    keys = ("lower_edge_m", "upper_edge_m", "cell_width_m")
    return all(first["count"] == second["count"]
               and _same_singletons([first[key] for key in keys], [second[key] for key in keys])
               for first, second in zip(left["index_axes"], right["index_axes"], strict=True))


def _same_singletons(left, right):
    return all(first == second and first[0] == first[1] for first, second in zip(left, right, strict=True))


def _native_transition(source_axes, target_axes, identical):
    result = []
    for source, target in zip(source_axes, target_axes, strict=True):
        if identical:
            offset, scale = (Fraction(0),) * 2, (Fraction(1),) * 2
        else:
            inverse = (1 / target["scale"][1], 1 / target["scale"][0])
            offset = _product((source["origin"][0] - target["origin"][1],
                               source["origin"][1] - target["origin"][0]), inverse)
            scale = _product(source["scale"], inverse)
        result.append({"from_native_index": source["native_index"], "to_native_index": target["native_index"],
                       "scale": _wire(scale), "offset": _wire(offset)})
    return result


def common_frame_transition(route, source, target):
    # Compose through the common physical anchor, rather than treating a
    # chart and its inverse as two independent uncertain measurements.
    charts = [common_chart(chart) for chart in route]
    first = common_footprint(source, charts[0][0])
    last = common_footprint(target, charts[-1][0])
    return {
        "datum": route[0]["datum"],
        "axes": [BASIS[basis] for basis in charts[0][1]["nominal"]["common_axes"]],
        "route": [receipt for _, receipt in charts],
        "native_transition": _native_transition(charts[0][0], charts[-1][0], route[0] == route[-1]),
        "from_footprint": first, "to_footprint": last,
        "coincidence": "EXACT" if exact_footprint_match(first, last) else "OPEN_GEOMETRY",
    }
