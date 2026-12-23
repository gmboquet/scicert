"""Compile a conditional two-point diffusion reference on mapped Cartesian faces."""

from fractions import Fraction
from math import prod

from scicert.core.errors import VerificationError
from scicert.numerics.resistive_interface import TwoPointContact, signed_residual_bounds

from .ast import LanguageError, export
from .compiler import digest
from .exact_wire import format_rational, parse_rational
from .modules import _expression_path
from .scientific_schedule import quantity_bounds, wire_bounds
from .scientific_spatial import common_chart, common_footprint
from .scientific_support import _coordinate, budget, elements, fields, label, need
from .types import unit_info


_LENGTH = list(unit_info("m")[0])


def _conductivity(node, member, model, expected):
    path = _expression_path(node)
    if path is None:
        value = _coordinate(node, expected)
        source = {"kind": "exact_literal", "at": export(node.span)}
    else:
        registered = {item["port_name"]: item for item in model.get("parameter_contracts", ())}
        selected = registered.get(path[1]) if len(path) == 2 and path[0] == member else None
        need(selected is not None and selected["value_status"] == "SOURCE_LITERAL_IN_RANGE"
             and selected["spatial_status"] == "COMMON_MODEL_SUPPORT"
             and selected["support"]["frame"] == model["space_time"]["frame"],
             "COUPLING_DIFFUSION_CONDUCTIVITY", "select a constant registered conductivity on the full control volume", node)
        port = next(item for item in model["ports"] if item["name"] == path[1])
        need(port["unit"]["dimension"] == expected, "COUPLING_DIFFUSION_UNIT",
             "the conductivity must convert a potential gradient into a physical flux density", node)
        value = parse_rational(selected["value_si"][0])
        source = {"kind": "registered_literal", "port": selected["port"], "at": export(node.span)}
    need(value > 0, "COUPLING_DIFFUSION_CONDUCTIVITY", "the two-point contact requires strictly positive conductivities", node)
    return value, {**source, "conductivity_si": format_rational(value), "unit": expected}


def _positive_singleton(bounds, node):
    lo, hi = map(parse_rational, bounds)
    need(lo == hi and lo > 0, "COUPLING_DIFFUSION_GEOMETRY", "use exact positive physical cell widths", node)
    return lo


def _centre(node, path, geometry, rows):
    member, boundary_name = path
    model = rows[member]["model"]
    ports = {port["name"]: port for port in model["ports"]}
    face_port = ports[boundary_name]
    face = face_port["support"]["space"]
    selected = _expression_path(node)
    centre = ports.get(selected[1]) if selected and len(selected) == 2 and selected[0] == member else None
    whole_inventory = {law["storage"] for law in model.get("conservation", ())}
    need(centre is not None and centre["role"] == "state" and centre["unit"] is not None
         and centre["support"] == model["space_time"] and face["domain"] == centre["support"]["space"]
         and centre["contract_identity"] not in whole_inventory, "COUPLING_DIFFUSION_TRACE",
         "select a typed local field on the adjacent fixed grid, separate from the whole-volume inventory", node)
    chart = face_port["support"]["frame"]
    try:
        maps, receipt = common_chart(chart)
        footprint = common_footprint(face["domain"], maps)
    except VerificationError as error:
        raise LanguageError("SCI_RSI_COUPLING_DIFFUSION_GEOMETRY", "cannot derive the physical adjacent-cell geometry", node.span) from error
    ordered = receipt["nominal"]["common_axes"]
    axis_width = footprint["index_axes"][ordered.index(geometry["axis"])]["cell_width_m"]
    distance = _positive_singleton(axis_width, node) / 2
    native_grid = next(axis for axis in face["domain"]["index"] if axis["axis"] == face["axis"])
    normal_index = native_grid["start"] + (native_grid["count"] - 1 if face["side"] == "upper" else 0)
    result = {"model": rows[member]["identity"], "state": centre["contract_identity"], "flux_port": face_port["contract_identity"],
              "unit": centre["unit"], "support": centre["support"], "normal_axis": face["axis"], "normal_index": normal_index,
              "distance_to_face_m": format_rational(distance), "outward_cartesian_sign": geometry["outward_sign"],
              "tangential_index": {
                  axis: {"offset_zero": part["index_at_lower_edge"], "offset_step": part["native_index_direction"],
                         "native_axis": next(entry["id"] for entry in chart["axes"] if entry["basis"] == int(axis))}
                  for axis, part in geometry["tangential"].items()
              }, "centre_at": export(node.span)}
    return model, distance, centre["unit"]["dimension"], face_port["unit"]["dimension"], result


def _number(value, unit):
    return {"value": format_rational(Fraction(value)), "unit": list(unit)}


def _algebra(contact, flux_dimension, trace_dimension):
    """Assemble A [common trace, outward source flux] = B [source center, target center]."""
    unit = [rate - trace for rate, trace in zip(flux_dimension, trace_dimension, strict=True)]
    left, right, zero = (_number(value, unit)
                         for value in (contact.left_conductance, contact.right_conductance, 0))
    scalar = [0] * len(unit)
    return {
        "unknowns": [{"name": "common_trace", "unit": trace_dimension}, {"name": "source_outward_flux", "unit": flux_dimension}],
        "differential_operands": [{"name": "source_centre", "unit": trace_dimension},
                                  {"name": "target_centre", "unit": trace_dimension}],
        "constraints": [{"id": "source_half_cell", "unit": flux_dimension, "algebraic": [left, _number(1, scalar)],
                         "differential": [left, zero], "offset": _number(0, flux_dimension)},
                        {"id": "target_half_cell", "unit": flux_dimension, "algebraic": [right, _number(-1, scalar)],
                         "differential": [zero, right], "offset": _number(0, flux_dimension)}],
        "determinant_coefficient_si": format_rational(-contact.conductance_sum), "determinant_unit": unit,
        "algebraic_rank": "NONSINGULAR_FOR_DECLARED_POSITIVE_CONDUCTIVITIES",
        "eliminated": {"common_trace_weights": wire_bounds(contact.trace_weights),
                       "shared_flux_difference_factor_si": format_rational(contact.effective_conductance),
                       "outward_si_coefficients": [1, -1]},
    }


def _opening(node, tangents, left, right, trace_dimension, contact, paired):
    if node is None:
        return {"status": "OPEN_DIFFUSION_OPENING_CENTRE_TRACES"}
    seen = set()
    result = []
    lo = hi = Fraction(0)
    for item in elements(node):
        spec = fields(item, {"offset", "source_centre", "target_centre"})
        coordinates = elements(spec["offset"])
        need(len(coordinates) == len(tangents), "COUPLING_DIFFUSION_OPENING_ROSTER",
             "give offsets in the physical tangential axis order", spec["offset"])
        offsets = tuple(budget(value, maximum=part["count"] - 1)
                        for value, part in zip(coordinates, tangents.values(), strict=True))
        need(offsets not in seen, "COUPLING_DIFFUSION_OPENING_ROSTER", "select each paired opening cell once", spec["offset"])
        seen.add(offsets)
        a, b = (quantity_bounds(spec[key], trace_dimension, "COUPLING_DIFFUSION_OPENING")
                for key in ("source_centre", "target_centre"))
        trace, band = contact.enclose(a, b)
        lo += band[0]
        hi += band[1]
        index = []
        for side in (left, right):
            native = {side["normal_axis"]: side["normal_index"]}
            for axis, offset in zip(tangents, offsets, strict=True):
                lattice = side["tangential_index"][axis]
                native[lattice["native_axis"]] = lattice["offset_zero"] + lattice["offset_step"] * offset
            index.append(native)
        result.append({"tangential_offsets": list(offsets), "native_cell_indices": index,
                       "source_centre_si": wire_bounds(a), "target_centre_si": wire_bounds(b),
                       "common_trace_si": wire_bounds(trace),
                       "source_outward_rate_si": wire_bounds(band),
                       "target_outward_rate_si": wire_bounds((-band[1], -band[0])), "at": export(item.span)})
    need(len(seen) == prod(part["count"] for part in tangents.values()), "COUPLING_DIFFUSION_OPENING_ROSTER",
         "the declared opening reference must cover every paired face cell", node)
    reported = tuple(map(parse_rational, paired))
    residual = signed_residual_bounds((lo, hi), reported)
    clock = left["support"]["time"]
    tick = {**clock, "kind": "point", "endpoints": "closed", "seconds": [clock["seconds"][0]] * 2}
    return {"status": "DISJOINT_DECLARED_DIFFUSION_OPENING" if residual[0] > 0 or residual[1] < 0
            else "CONDITIONAL_DIFFUSION_OPENING_COMPARISON", "paired_cells": result, "time": tick,
            "source_outward_rate_si": wire_bounds((lo, hi)), "target_outward_rate_si": wire_bounds((-hi, -lo)),
            "reference_minus_mapped_opening_si": wire_bounds(residual), "evidence": "OPEN_PHYSICAL_CENTRE_TRACES"}


def lower_spatial_fluxes(node, solve, selected, rows):
    """Give a distinct conditional spatial flux reference without replacing the authored operator."""
    by_name = {edge["name"]: edge for edge in solve["interfaces"]}
    admitted = {entry["name"]: entry for entry in selected}
    output = []
    seen = set()
    for item in elements(node):
        spec = fields(item, {"interface", "kind", "source", "target"}, {"thickness", "opening"})
        name = label(spec["interface"])
        need(name in admitted and name not in seen, "COUPLING_DIFFUSION_INTERFACE",
             "select one admitted exact opposed interface", spec["interface"])
        need(label(spec["kind"]) == "two_point_diffusion", "COUPLING_DIFFUSION_OPERATOR",
             "select the static two-point diffusion reference", spec["kind"])
        seen.add(name)
        edge, reference = by_name[name], admitted[name]
        map_ = reference["topology"]
        left_spec, right_spec = (fields(spec[key], {"centre", "conductivity"}) for key in ("source", "target"))
        lm, ld, lt, lf, left = _centre(left_spec["centre"], edge["out"], map_["source_face"], rows)
        rm, rd, rt, rf, right = _centre(right_spec["centre"], edge["into"], map_["target_face"], rows)
        need(lt == rt and lf == rf, "COUPLING_DIFFUSION_UNIT",
             "the paired potential and total outward rate must have the same physical dimensions", item)
        tangents = dict(sorted(map_["source_face"]["tangential"].items(), key=lambda entry: int(entry[0])))
        need(len(tangents) in {1, 2}, "COUPLING_DIFFUSION_GEOMETRY",
             "the bridge needs a physical surface or an explicitly extruded planar face", item)
        need(("thickness" in spec) == (len(tangents) == 1), "COUPLING_DIFFUSION_GEOMETRY",
             "declare a physical thickness for a planar face only", item)
        thickness = _coordinate(spec["thickness"], _LENGTH) if "thickness" in spec else Fraction(1)
        need(thickness > 0, "COUPLING_DIFFUSION_GEOMETRY", "the extruded thickness must be positive", item)
        area = thickness * prod(_positive_singleton(part["cell_width_m"], item) for part in tangents.values())
        conductivity_unit = [f - t - length for f, t, length in zip(lf, lt, _LENGTH, strict=True)]
        lk, left_source = _conductivity(left_spec["conductivity"], edge["out"][0], lm, conductivity_unit)
        rk, right_source = _conductivity(right_spec["conductivity"], edge["into"][0], rm, conductivity_unit)
        gl, gr = lk * area / ld, rk * area / rd
        contact = TwoPointContact(gl, gr)
        body = {"name": name, "edge": edge["identity"], "coupled_interface": reference["identity"],
                "kind": "two_point_diffusion", "use": "independent_spatial_interface_reference",
                "source": {**left, **left_source, "conductance_si": format_rational(gl)},
                "target": {**right, **right_source, "conductance_si": format_rational(gr)},
                "common_clock": left["support"]["time"], "face_cell_area_m2": format_rational(area),
                "tangential_axes": list(tangents), "tangential_index_map": map_["tangential_index_map"],
                "algebraic_contact": _algebra(contact, lf, lt),
                "opening": _opening(spec.get("opening"), tangents, left, right, lt, contact,
                                    map_["opening_outward_from_si"]),
                "physical_applicability": "OPEN_TWO_POINT_DIFFUSION_APPLICABILITY",
                "trajectory_and_trace_realization": "OPEN_SPATIAL_INTERFACE_REALIZATION", "at": export(item.span)}
        if "thickness" in spec:
            body["extrusion"] = {"thickness_m": format_rational(thickness), "at": export(spec["thickness"].span)}
        output.append({**body, "identity": digest(body)})
    need(bool(output), "COUPLING_DIFFUSION_INTERFACE", "select at least one independently modeled face", node)
    return output
