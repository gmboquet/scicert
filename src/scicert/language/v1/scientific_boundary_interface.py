"""Connect one pair of physically matching full Cartesian interface faces."""

from scicert.core.errors import VerificationError

from .ast import LanguageError
from .exact_wire import format_rational, parse_rational
from .scientific_spatial import common_chart, common_footprint
from .scientific_support import need


def _geometry(port, node):
    chart, face = (port["support"][key] for key in ("frame", "space"))
    axes = {axis["id"]: axis for axis in chart["axes"]}
    axis = axes[face["axis"]]
    physical_normal = axis["sign"] * face["outward_native_sign"]
    try:
        maps, receipt = common_chart(chart)
        footprint = common_footprint(face["domain"], maps)
    except VerificationError as error:
        raise LanguageError("SCI_RSI_BOUNDARY_INTERFACE_GEOMETRY",
                            "the interface exceeds the admitted exact Cartesian frame contract", node.span) from error
    physical_axes = receipt["nominal"]["common_axes"]
    domain_axes = dict(zip(physical_axes, footprint["index_axes"], strict=True))
    normal_axis = axis["basis"]
    edge = "lower_edge_m" if physical_normal < 0 else "upper_edge_m"
    return {"datum": chart["datum"], "axis": normal_axis, "outward_sign": physical_normal,
            "position_m": domain_axes[normal_axis][edge],
            "tangential": {str(basis): {key: grid[key] for key in (
                "count", "lower_edge_m", "upper_edge_m", "cell_width_m",
                "index_at_lower_edge", "native_index_direction",
            )} for basis, grid in domain_axes.items() if basis != normal_axis}}


def _matched_geometry(left, right, node):
    need(left["datum"] == right["datum"] and left["axis"] == right["axis"]
         and left["tangential"].keys() == right["tangential"].keys(), "BOUNDARY_INTERFACE_GEOMETRY",
         "interface faces need a common datum, physical normal axis and tangential axes", node)
    need(left["outward_sign"] == -right["outward_sign"], "BOUNDARY_INTERFACE_NORMAL",
         "the two outward physical normals must oppose", node)
    pairs = [(left["position_m"], right["position_m"])]
    for axis, first in left["tangential"].items():
        second = right["tangential"][axis]
        need(first["count"] == second["count"], "BOUNDARY_INTERFACE_GEOMETRY",
             "a one-to-one interface needs the same tangential cell count", node)
        pairs.extend((first[key], second[key]) for key in ("lower_edge_m", "upper_edge_m", "cell_width_m"))
    exact = True
    for first, second in pairs:
        a, b = map(parse_rational, first)
        c, d = map(parse_rational, second)
        need(max(a, c) <= min(b, d), "BOUNDARY_INTERFACE_GEOMETRY",
             "interface coordinates or tangential cell sizes are disjoint", node)
        exact = exact and a == b == c == d
    return exact


def boundary_interface_map(left, right, node):
    """Use a shared physical face and exact sign/scale instead of a nominal join."""
    need(left["support"]["time"] == right["support"]["time"], "BOUNDARY_INTERFACE_TIME",
         "interface faces need identical clock, interval and endpoint support", node)
    chart_left, chart_right = left["support"]["frame"], right["support"]["frame"]
    need(chart_left["id"] != chart_right["id"] or chart_left == chart_right, "BOUNDARY_INTERFACE_GEOMETRY",
         "one frame identifier cannot denote two different interface charts", node)
    face_left, face_right = _geometry(left, node), _geometry(right, node)
    exact = _matched_geometry(face_left, face_right, node)
    lower_left, upper_left = map(parse_rational, left["boundary_interface"]["opening_outward_flux_si"])
    lower_right, upper_right = map(parse_rational, right["boundary_interface"]["opening_outward_flux_si"])
    opening_low, opening_high = max(lower_left, -upper_right), min(upper_left, -lower_right)
    need(opening_low <= opening_high, "BOUNDARY_INTERFACE_OPENING",
         "the outward opening flux enclosures cannot be negatives of one another", node)
    same_exact_opening = lower_left == upper_left == -lower_right == -upper_right
    factor = -parse_rational(left["unit"]["scale"]) / parse_rational(right["unit"]["scale"])
    index_map = None
    if exact:
        index_map = {}
        for axis, source in face_left["tangential"].items():
            target = face_right["tangential"][axis]
            index_map[axis] = {"source_start": source["index_at_lower_edge"],
                               "target_start": target["index_at_lower_edge"],
                               "step": source["native_index_direction"] * target["native_index_direction"],
                               "count": source["count"]}
    return {"method": "opposed_cartesian_face", "geometry": "EXACT" if exact else "OPEN_GEOMETRY",
            "source_face": face_left, "target_face": face_right, "tangential_index_map": index_map,
            "native_value_factor": format_rational(factor), "si_value_sign": -1,
            "opening_outward_from_si": [format_rational(opening_low), format_rational(opening_high)],
            "opening_sources": [left["boundary_interface"]["at"], right["boundary_interface"]["at"]],
            "opening_status": "MATCHED_EXACT" if same_exact_opening else "OPEN_INTERVAL_COMPATIBILITY",
            "opening_realization": "OPEN_METHOD_TRACE"}
