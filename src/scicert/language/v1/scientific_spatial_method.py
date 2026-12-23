"""Compile conservative finite-volume incidence on exact Cartesian slabs."""

from fractions import Fraction
from math import prod

from scicert.core.errors import VerificationError

from .ast import LanguageError, export
from .compiler import digest
from .exact_wire import format_rational as wire, parse_rational as read
from .modules import _expression_path
from .scientific_spatial import BASIS, common_chart, common_footprint
from .scientific_support import _coordinate, elements, fields, label, need
from .types import unit_info


FORMAT = "mapped_cartesian_slabs/1"
_MAX_CELLS = 64


def selected(node):
    return node.kind == "record_value" and any(
        item["name"] == "kind" and item["value"].kind == "string"
        and item["value"]["value"].startswith("mapped_cartesian_slabs/") for item in node["members"])


def _measure_dimension(axes):
    return [power * len(axes) for power in unit_info("m")[0]]


def _exact_edge(band, site):
    lo, hi = map(read, band)
    need(lo == hi, "SPATIAL_GEOMETRY", "spatial assembly needs exact physical edges", site)
    return lo


def _cell_geometry(support, site):
    chart, space = support["frame"], support["space"]
    need(chart["kind"] == "cartesian" and "index" in space, "SPATIAL_GEOMETRY",
         "select a fixed indexed Cartesian control volume", site)
    try:
        maps, frame = common_chart(chart)
        footprint = common_footprint(space, maps)
    except VerificationError as error:
        raise LanguageError("SCI_RSI_SPATIAL_GEOMETRY",
                            "the control volume exceeds the exact frame contract", site.span) from error
    axes = frame["nominal"]["common_axes"]
    boxes = {
        axis: (_exact_edge(part["lower_edge_m"], site), _exact_edge(part["upper_edge_m"], site))
        for axis, part in zip(axes, footprint["index_axes"], strict=True)
    }
    need(all(lo < hi for lo, hi in boxes.values()), "SPATIAL_GEOMETRY",
         "each physical control-volume width must be positive", site)
    return boxes


def _inventory_cell(node, participants, rows, seen):
    spec = fields(node, {"state", "measure"})
    path = _expression_path(spec["state"])
    need(path and len(path) == 2 and path[0] in participants and path[0] not in seen,
         "SPATIAL_CELL", "select one extensive balance state from each participating model", spec["state"])
    member, state = path
    model = rows[member]["model"]
    law = next((item for item in model.get("conservation", ()) if item["storage_name"] == state), None)
    need(law is not None, "SPATIAL_CELL", "a spatial cell needs a checked extensive balance", spec["state"])
    boxes = _cell_geometry(law["support"], spec["state"])
    measure = prod(hi - lo for lo, hi in boxes.values())
    stated = _coordinate(spec["measure"], _measure_dimension(boxes))
    need(stated == measure, "SPATIAL_MEASURE",
         "the declared cell measure disagrees with its exact physical support", spec["measure"])
    faces_by_name = {face["face"]: face for face in model["boundary_contract"]["faces"]}
    faces = {}
    for term in law["terms"]:
        if term["kind"] == "outward_face":
            face = faces_by_name[term["face"]]
            face_key = face["outward_cartesian_axis"], face["outward_cartesian_sign"]
            faces[face_key] = term
    rates = []
    for term in law["terms"]:
        if term["kind"] == "outward_face":
            continue
        rates.append({"term": term, "representation": "cell_integrated_rate",
                      "status": "CONDITIONAL_SOURCE_CELL_RATE_INTEGRAL" if "rate_calendar" in term
                      else "OPEN_AUTHORED_CELL_RATE_AND_PHYSICAL_QUADRATURE"})
    variation = next(item for item in model["variations"]["requests"]
                     if item["kind"] == "balance" and item["source_identity"] == law["identity"])
    dimensions = [x - y for x, y in zip(law["storage_unit"]["dimension"], _measure_dimension(boxes), strict=True)]
    subject = {"model": rows[member]["identity"], "state": law["storage"], "law": law["identity"],
               "variation": variation["identity"], "at": export(node.span), "support": law["support"],
               "quantity": law["quantity"], "bounds_m": {BASIS[axis]: list(map(wire, side)) for axis, side in boxes.items()},
               "measure_si": wire(measure), "mean": {"dimension": dimensions, "inverse_measure_si": wire(1 / measure)},
               "rate_dimension": law["rate_dimension"], "source_integrals": rates, "law_cuts": law["cuts"]}
    widths = {BASIS[axis]: wire(measure * (hi - lo)**2 / 24) for axis, (lo, hi) in boxes.items()}
    curvature_unit = [rate - length * (len(boxes) + 2)
                      for rate, length in zip(law["rate_dimension"], unit_info("m")[0], strict=True)]
    subject["midpoint_obligation"] = {
        "status": "OPEN_SPATIAL_QUADRATURE_REGULARITY",
        "applies_to": "tensor_midpoint_for_independently_bound_spatial_rate_density",
        "premises": ["density_on_exact_cell_in_same_frame_and_physical_time",
                     "continuous_pure_second_partials_with_uniform_absolute_bounds_on_closed_cell",
                     "no_jump_or_front_in_cell_interior"],
        "pure_second_partial_factors_si": widths, "pure_second_partial_dimension": curvature_unit,
        "integrated_rate_error_si": None,
    }
    seen.add(member)
    return member, boxes, measure, faces, subject


def _face_use(cell, axis, sign):
    member, boxes, _, faces, subject = cell
    at = boxes[axis][0 if sign < 0 else 1]
    area = prod((hi - lo for other, (lo, hi) in boxes.items() if other != axis), start=Fraction(1))
    term = faces[axis, sign]
    return {"cell": subject["state"], "operand": term.get("port"), "endpoint": [member, term.get("port_name")],
            "term": term, "normal_sign": sign, "axis": BASIS[axis], "position_m": wire(at),
            "face_measure_si": wire(area), "centre_distance_m": wire((boxes[axis][1] - boxes[axis][0]) / 2),
            "balance_coefficient": -1}


def _internal_faces(cells, axis, solve):
    coupled = (solve or {}).get("conservation") or {}
    by_edge = {row["edge"]: row for row in coupled.get("interfaces", ()) if "edge" in row}
    exact = {}
    for edge in (solve or {}).get("interfaces", ()):
        ledger = by_edge.get(edge["identity"], {})
        if ledger.get("status") == "CANCELS_GIVEN_ONE_SHARED_FLUX":
            exact[frozenset((tuple(edge["out"]), tuple(edge["into"])))] = ledger
    result = []
    for left, right in zip(cells, cells[1:]):
        a, b = _face_use(left, axis, 1), _face_use(right, axis, -1)
        ledger = exact.get(frozenset((tuple(a["endpoint"]), tuple(b["endpoint"]))))
        common = {"faces": [a, b], "position_m": a["position_m"], "measure_si": a["face_measure_si"]}
        if ledger is None:
            result.append({**common, "status": "OPEN_LOCAL_INTERNAL_FLUX_DEFECT", "shared_flux": None,
                           "outward_sum_operands": [a["operand"], b["operand"]], "outward_sum_si": None,
                           "global_balance_defect_coefficient": -1})
            continue
        signs = {item["port"]: item["coefficient"] for item in ledger["contributions"]}
        result.append({**common, "status": "CANCELS_GIVEN_ONE_SHARED_FLUX", "shared_flux": ledger["shared_si_flux"],
                       "cell_balance_coefficients": [signs[a["operand"]], signs[b["operand"]]],
                       "coefficient_sum": ledger["coefficient_sum"], "opening": ledger["opening_status"],
                       "realization": "OPEN_SHARED_NUMERICAL_FLUX_REALIZATION"})
    return result


def _restriction(node, cells, axis):
    if node is None:
        return []
    entries = elements(node)
    need(1 <= len(entries) <= len(cells), "SPATIAL_REFINEMENT", "declare a complete coarse partition", node)
    roster = {item[0]: pos for pos, item in enumerate(cells)}
    result, seen = [], set()
    for entry in entries:
        spec = fields(entry, {"id", "cells", "measure"})
        name = label(spec["id"])
        need(name not in seen, "SPATIAL_REFINEMENT", "use distinct coarse cell names", spec["id"])
        seen.add(name)
        selected = elements(spec["cells"])
        paths = [_expression_path(item) for item in selected]
        indices = [roster.get(path[0]) if path and len(path) == 1 else None for path in paths]
        need(bool(indices) and all(pos is not None for pos in indices), "SPATIAL_REFINEMENT",
             "a coarse cell must select participating fine models", spec["cells"])
        start = sum(len(row["fine"]) for row in result)
        need(indices == list(range(start, start + len(indices))), "SPATIAL_REFINEMENT",
             "coarse cells must partition the fine slabs once in physical order", spec["cells"])
        pieces = [cells[pos] for pos in indices]
        total = sum(item[2] for item in pieces)
        need(_coordinate(spec["measure"], _measure_dimension(pieces[0][1])) == total, "SPATIAL_REFINEMENT_MEASURE",
             "the coarse measure must equal the sum of its fine measures", spec["measure"])
        result.append({"id": name, "measure_si": wire(total),
                       "normal_bounds_m": [wire(pieces[0][1][axis][0]), wire(pieces[-1][1][axis][1])],
                       "fine": [{"cell": cell[4]["state"], "inventory_weight": 1, "mean_weight": wire(cell[2] / total)}
                                for cell in pieces], "at": export(entry.span)})
    need(sum(len(row["fine"]) for row in result) == len(cells), "SPATIAL_REFINEMENT",
         "coarse cells leave unassigned fine slabs", node)
    return result


def lower(node, name, rows):
    """Generate the selected spatial operators without replacing the authored law."""
    spec = fields(node, {"kind", "axis", "cells"}, {"coarse"})
    need(label(spec["kind"]) == FORMAT, "SPATIAL_KIND",
         "select exact aligned Cartesian slabs with one cell per model", spec["kind"])
    normal = label(spec["axis"])
    need(normal in BASIS, "SPATIAL_AXIS", "select a physical x, y or z axis", spec["axis"])
    axis = BASIS.index(normal)
    solve = rows[name].get("solve")
    participants = set(solve["models"]) if solve is not None else {name}
    cell_nodes = elements(spec["cells"])
    need(0 < len(cell_nodes) == len(participants) <= _MAX_CELLS, "SPATIAL_ROSTER",
         "provide one declared balance cell per participating model, at most 64", spec["cells"])
    seen = set()
    cells = [_inventory_cell(entry, participants, rows, seen) for entry in cell_nodes]
    first = cells[0]
    transverse = {other: v for other, v in first[1].items() if other != axis}
    support = first[4]["support"]
    need(axis in first[1] and all(
        axis in boxes and {other: v for other, v in boxes.items() if other != axis} == transverse
        and subject["quantity"] == first[4]["quantity"]
        and subject["rate_dimension"] == first[4]["rate_dimension"]
        and subject["support"]["frame"]["datum"] == support["frame"]["datum"]
        and subject["support"]["time"] == support["time"]
        for _, boxes, _, _, subject in cells), "SPATIAL_SUPPORT",
        "slabs must share tangential bounds, Cartesian datum, quantity and physical time", spec["cells"])
    cells.sort(key=lambda cell: cell[1][axis][0])
    need(all(left[1][axis][1] == right[1][axis][0] for left, right in zip(cells, cells[1:])),
         "SPATIAL_PARTITION", "slabs must tile the axis without a physical gap or overlap", spec["cells"])
    internal = _internal_faces(cells, axis, solve)
    boundary = [_face_use(cells[0], axis, -1), _face_use(cells[-1], axis, 1)]
    boundary.extend(_face_use(cell, other, sign) for cell in cells for other in transverse for sign in (-1, 1))
    for face in boundary:
        face["status"] = ("SOURCE_PRESCRIBED_OUTWARD_FLUX_AT_FITTED_BOUNDARY" if "rate_calendar" in face["term"]
                          else "OPEN_EXTERNAL_BOUNDARY_STENCIL")
    refinement = _restriction(spec.get("coarse"), cells, axis)
    result = {"format": "scicert-scientific-spatial-slabs/1", "axis": normal, "system": rows[name]["identity"],
              "status": ("OPEN_INTERNAL_FLUX_DEFECT" if any(edge["shared_flux"] is None for edge in internal)
                         else "CONDITIONAL_DISCRETE_SPATIAL_OPERATOR"),
              "measure_dimension": _measure_dimension(first[1]), "rate_dimension": first[4]["rate_dimension"],
              "cells": [subject for _, _, _, _, subject in cells], "internal_faces": internal, "boundary_faces": boundary,
              "refinement_restriction": refinement, "refinement_prolongation": "OPEN_WITHIN_CELL_RECONSTRUCTION",
              "spatial_error": {"geometry": "EXACT_DECLARED_SLAB_SUPPORT",
                                "face_trace": "OPEN_FLUX_CONSISTENCY_AND_TRACE_REGULARITY",
                                "unfitted_cut": "OPEN_CUT_GEOMETRY_AND_FACE_QUADRATURE",
                                "closure": "OPEN_CELL_SOURCE_REPRESENTATION_AND_TRUNCATION",
                                "stability": "OPEN_METHOD_SPATIAL_STABILITY_AND_CONVERGENCE",
                                "bound_si": None},
              "execution_authorized": False, "at": export(node.span)}
    return {**result, "identity": digest(result)}
