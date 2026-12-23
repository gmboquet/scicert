"""Physical line cuts through a fixed rectangular volume and exact nested transfer."""

from math import prod

from scicert.core.errors import VerificationError

from .ast import LanguageError, export
from .exact_wire import format_rational as wire, parse_rational as read
from .scientific_spatial import common_chart, common_footprint
from .scientific_support import _coordinate, budget, elements, fields, label, need
from .types import unit_info


def geometry(model, node):
    footprint = model["space_time"]
    frame, space = footprint["frame"], footprint["space"]
    need(space["kind"] == "volume" and "index" in space and frame["kind"] == "cartesian"
         and "geometry" not in model, "COLUMN_SUPPORT",
         "use an indexed, unlayered rectangular physical volume", node)
    selected = next((a for a in frame["axes"] if a["id"] == label(node)), None)
    need(selected is not None, "COLUMN_AXIS", "select a model axis for the columns", node)
    try:
        maps, chart = common_chart(frame)
        axes = common_footprint(space, maps)["index_axes"]
    except VerificationError as exc:
        raise LanguageError("SCI_RSI_COLUMN_SUPPORT", "the chart exceeds the physical geometry contract", node.span) from exc
    dimensions = dict(zip(chart["nominal"]["common_axes"], axes, strict=True))
    lengths = {}
    for basis, grid in dimensions.items():
        low, high = map(read, grid["cell_width_m"])
        need(low == high and low > 0, "COLUMN_SUPPORT", "require calibrated positive singleton cell widths", node)
        lengths[basis] = grid["count"] * low
    normal = selected["basis"]
    left, right = map(read, dimensions[normal]["lower_edge_m"])
    need(left == right, "COLUMN_SUPPORT", "use one exact physical position for the column origin", node)
    section = prod(v for k, v in lengths.items() if k != normal)
    return {"axis": normal, "axis_name": selected["id"], "sense": selected["sign"],
            "first": left, "last": left + lengths[normal], "area": section, "widths": lengths}


def partition(node, box, parent=None):
    raw = fields(node, {"faces", "volumes"}, {"parents", "diagnostic"})
    coords = elements(raw["faces"])
    volumes = elements(raw["volumes"])
    need(3 <= len(coords) <= 129 and len(volumes) + 1 == len(coords), "COLUMN_SIZE",
         "supply 2 to 128 cells, each with one independent active volume", node)
    faces = [_coordinate(value, list(unit_info("m")[0])) for value in coords]
    low, high = box["first"], box["last"]
    need(faces[0] <= low < faces[1] and faces[-2] < high <= faces[-1] and
         all(a < b for a, b in zip(faces, faces[1:])), "COLUMN_COVERAGE",
         "cover both physical edges and leave a positive active width in every computational cell", raw["faces"])
    active = [low, *faces[1:-1], high]
    cells = []
    for i, value in enumerate(volumes):
        a, b = active[i:i+2]
        nominal = faces[i+1] - faces[i]
        measured = _coordinate(value, list(unit_info("m^3")[0]))
        expected = (b-a)*box["area"]
        need(measured == expected, "COLUMN_VOLUME",
             f"cell {i} has active volume {wire(expected)} cubic metres after clipping", value)
        cells.append({"cell": i, "start_m": wire(a), "end_m": wire(b), "width_m": wire(b-a),
                      "centroid_m": wire((a+b)/2), "volume_m3": wire(expected),
                      "filled_fraction": wire((b-a)/nominal),
                      "nominal_support_m": [wire(faces[i]), wire(faces[i+1])], "at": export(value.span)})
    need(("parents" in raw) == (parent is not None), "COLUMN_MAP",
         "only a refinement names one zero-based parent for each active child", node)
    mapping = []
    if parent is not None:
        declared = elements(raw["parents"])
        need(len(cells) > len(parent) and len(declared) == len(cells), "COLUMN_MAP",
             "each declared refinement must add cells and cover every child", raw["parents"])
        sums = [0] * len(parent)
        for child, term in zip(cells, declared, strict=True):
            index = budget(term, maximum=len(parent)-1)
            original = parent[index]
            need(read(original["start_m"]) <= read(child["start_m"]) < read(child["end_m"]) <= read(original["end_m"]),
                 "COLUMN_MAP", "the active child crosses or misses its declared parent", term)
            ratio = read(child["volume_m3"]) / read(original["volume_m3"])
            sums[index] += ratio
            mapping.append({"child": child["cell"], "parent": index, "amount_prolongation": wire(ratio),
                            "mean_restriction": wire(ratio), "amount_restriction": "1/1",
                            "mean_prolongation": "1/1", "at": export(term.span)})
        need(all(x == 1 for x in sums), "COLUMN_MAP", "active children must exactly cover each parent", node)
    return cells, mapping, raw.get("diagnostic")
