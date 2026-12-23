"""Select a fixed-volume finite-volume operator on an exact physical column."""

from .ast import export
from .compiler import digest
from .exact_wire import format_rational as wire, parse_rational as read
from .modules import _expression_path
from .scientific_column_flux import operators, regularity, show
from .scientific_column_grid import geometry, partition
from .scientific_support import _coordinate, elements, fields, label, need
from .types import unit_info

FORMAT = "conservative_columns/1"


def selected(node):
    return node.kind == "record_value" and any(
        item["name"] == "kind" and item["value"].kind == "string"
        and item["value"]["value"].startswith("conservative_columns/") for item in node["members"])


def lower(node, name, row, step_node):
    spec = fields(node, {"kind", "state", "axis", "velocity", "diffusivity", "regularity", "levels"})
    model = row.get("model")
    need(label(spec["kind"]) == FORMAT and model is not None, "COLUMN_FAMILY",
         "select the supported fixed scalar column model", node)
    path = _expression_path(spec["state"])
    need(path and len(path) == 2 and path[0] == name, "COLUMN_STATE", "select the model inventory", spec["state"])
    law = next((l for l in model.get("conservation", []) if l["storage_name"] == path[1]), None)
    need(law is not None and law["quantity"]["kind"] != "momentum", "COLUMN_STATE",
         "select one scalar extensive balance, with separate treatment for momentum", spec["state"])
    match = next(r for r in model["variations"]["requests"] if r["kind"] == "balance"
                 and r["source_identity"] == law["identity"])
    box = geometry(model, spec["axis"])
    u = _coordinate(spec["velocity"], list(unit_info("m/s")[0]))
    d = _coordinate(spec["diffusivity"], list(unit_info("m^2/s")[0]))
    h = _coordinate(step_node, list(unit_info("s")[0]))
    need(d >= 0 and h > 0, "COLUMN_PARAMETERS", "use nonnegative diffusivity and a positive trial step", node)
    bound = regularity(spec["regularity"], law)
    meshes = elements(spec["levels"])
    need(1 <= len(meshes) <= 4, "COLUMN_SIZE", "use one to four nested levels", spec["levels"])
    levels = []
    for level, grid in enumerate(meshes):
        parent = levels[-1] if levels else None
        cells, mapping, probe = partition(grid, box, parent["cells"] if parent else None)
        data = operators(law, model["boundary_contract"], cells, box, u, d, bound, probe)
        limits = [(c["cell"], read(c["transport_only_max_explicit_step_s"])) for c in cells
                  if c["transport_only_max_explicit_step_s"] is not None]
        dt = min((v for _, v in limits), default=None)
        record = {**data, "level": level, "parent": parent["identity"] if parent else None,
                  "refinement": mapping, "transport_only_step_s": show(dt),
                  "excessive_explicit_step_cells": [i for i, v in limits if h > v],
                  "initial_projection": "OPEN_SPATIAL_INITIAL_DISTRIBUTION",
                  "transfer_error": "OPEN_SUBCELL_RECONSTRUCTION" if parent else None,
                  "at": export(grid.span)}
        levels.append({**record, "identity": digest(record)})
    body = {"format": FORMAT, "system": row["identity"], "state": law["storage"], "law": law["identity"],
            "variations": match["identity"], "physical_axis": box["axis"], "native_axis": box["axis_name"],
            "native_sign": box["sense"], "physical_edges_m": [wire(box["first"]), wire(box["last"])],
            "section_m2": wire(box["area"]), "total_volume_m3": wire((box["last"] - box["first"])*box["area"]),
            "velocity_m_s": wire(u), "diffusivity_m2_s": wire(d), "trial_step_s": wire(h),
            "regularity_si": {key: show(value) for key, value in bound.items()},
            "levels": levels, "time": law["support"]["time"], "cuts": law["cuts"],
            "rate_dimension": law["rate_dimension"],
            "obligations": ["physical_support_and_fixed_section", "transverse_average_closure",
                            "spatial_derivative_bounds_on_each_smooth_slab", "transverse_flux_and_end_traces",
                            "source_and_loss_localization", "positivity_and_temporal_amplification",
                            "independent_neighbor_residual", "initial_projection_and_refinement_error"],
            "status": "OPEN_SPATIAL_ERROR", "execution_authorized": False, "at": export(node.span)}
    return {**body, "identity": digest(body)}
