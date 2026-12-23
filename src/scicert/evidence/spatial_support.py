"""Check typed spatial readings on a conforming refinement of one triangle."""

from collections import defaultdict
from fractions import Fraction

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.identity import build_identity
from ..language.v1.physical_polynomial import FIELD_REQUEST_FORMAT
from ..language.v1.physical_source import _quantity
from ..language.v1.scientific import bind_source
from ..numerics.fem_certificates import _facet_conormal
from ..numerics.fem_refinement import _barycentric
from ..numerics.fem_transfer import _verify_fem_transfer
from ..numerics.rational import format_q, rational
from .geolean_handoff_common import fields, original_reader


FORMAT = "scicert-spatial-support-conformance-fixture/1"
RESULT_FORMAT = "scicert-spatial-support-result/1"
_ROLES = ("source", "field_request", "field_candidate", "nodal_transfer", "reference_geometry", "expected")
_READINGS = ("point", "cell-average", "integral", "oriented-face-flux")
_AXES = ["x", "y"]
_LENGTH = [1, 0, 0, 0, 0, 0, 0]
_VELOCITY = [1, 0, -1, 0, 0, 0, 0]
_EDGES = ((0, 1, 2), (1, 2, 0), (2, 0, 1))


def _target_readings(value):
    code = "SPATIAL_SUPPORT_READING"
    require(type(value) is list and len(value) == len(_READINGS), code)
    entries = []
    for kind, entry, unit in zip(_READINGS, value, ("m", "m", "m^3", "m^2/s"), strict=True):
        common = ("kind", "field", "support", "unit")
        if kind == "oriented-face-flux":
            require(type(entry) is dict and entry.get("required_obligation") == "per-face oriented conservation",
                    "SPATIAL_SUPPORT_FLUX_OBLIGATION", "The selected flux reading must require per-face oriented conservation")
            common += ("orientation", "required_obligation")
        entry = fields(entry, common, code)
        require(entry["kind"] == kind and entry["unit"] == unit, code)
        location = "vertex" if kind == "point" else "parent_cell"
        index = fields(entry["support"], (location,), code)[location]
        require(type(index) is int and index >= 0 and (kind == "point" or index == 0), code)
        entries.append(entry)
    point, mean, integral, flux = entries
    scalar, vector = point["field"], flux["field"]
    require(type(scalar) is str and scalar == mean["field"] == integral["field"], code)
    require(type(vector) is list and len(vector) == 2 and all(type(name) is str for name in vector)
            and len({scalar, *vector}) == 3 and flux["orientation"] == "outward_from_counterclockwise_cell", code)
    return point["support"]["vertex"], scalar, vector


def _polynomial(rows, degree, budget):
    require(all(sum(entry["powers"]) <= degree for entry in rows), "SPATIAL_SUPPORT_FIELD_BASIS",
            "This route requires an affine scalar field and a constant flux vector")
    return {tuple(entry["powers"]): budget.fraction(_quantity(entry["coefficient"]).value) for entry in rows}


def _readings(element, geometry, points, nodal, flux, budget):
    triangle = [points[index] for index in element]
    mean = budget.fraction(sum(nodal[index] for index in element) / 3)
    area = geometry["measure"]
    integral = budget.fraction(area * mean)
    faces = []
    for first, last, opposite in _EDGES:
        budget.tick()
        conormal = _facet_conormal(triangle, opposite, budget)
        value = budget.fraction(sum(a * b for a, b in zip(flux, conormal, strict=True)))
        faces.append(((element[first], element[last]), conormal, value))
    row = {"area": format_q(area), "mean": format_q(mean), "integral": format_q(integral),
           "outward_fluxes": [format_q(value) for _, _, value in faces]}
    return row, integral, faces


def _conservation(mesh, child_faces, parent_faces, budget):
    """Close interior pairs and each parent edge on the exact child boundary."""
    weights = [_barycentric(point, mesh.parents[0], 2, budget) for point in mesh.child_points]
    boundary = defaultdict(list)
    interior = []
    for edge, faces in sorted(child_faces.items()):
        budget.tick()
        if len(faces) == 2:
            first, second = faces
            require(first[0] == second[0][::-1] and first[1] == tuple(-n for n in second[1])
                    and first[2] + second[2] == 0, "SPATIAL_SUPPORT_INTERIOR_FLUX")
            interior.append({"vertices": list(edge), "sum": "0/1"})
            continue
        require(len(faces) == 1, "SPATIAL_SUPPORT_FACE_INCIDENCE")
        left, right = (weights[index] for index in edge)
        matches = [index for index, (a, b) in enumerate(zip(left, right, strict=True)) if a == b == 0]
        require(len(matches) == 1, "SPATIAL_SUPPORT_BOUNDARY_FACE")
        boundary[matches[0]].append(faces[0])

    witnesses = []
    outer_total = Fraction(0)
    for (_, _, opposite), (edge, normal, flux) in zip(_EDGES, parent_faces, strict=True):
        children = boundary[opposite]
        require(bool(children), "SPATIAL_SUPPORT_BOUNDARY_FACE")
        child_normal = tuple(budget.fraction(sum(row[1][axis] for row in children)) for axis in range(2))
        child_flux = budget.fraction(sum(row[2] for row in children))
        require(child_normal == normal and child_flux == flux, "SPATIAL_SUPPORT_BOUNDARY_FLUX")
        outer_total = budget.fraction(outer_total + child_flux)
        witnesses.append({"parent_edge": list(edge), "child_edges": [list(row[0]) for row in children],
                          "parent_flux": format_q(flux), "child_flux_sum": format_q(child_flux)})
    return interior, witnesses, outer_total


def verify_spatial_support(selection, approved_selection_sha256, original, *, limits=None):
    """Verify four distinct readings of the same typed affine triangle and its refinement."""
    budget = Budget(limits)
    size = budget.limits.bytes
    document = fields(decode(selection, budget.limits), ("format", "original_roles", "support", "selected_readings"),
                      "SPATIAL_SUPPORT_REQUEST")
    require(document["format"] == FORMAT, "SPATIAL_SUPPORT_REQUEST")
    require(document["support"] == {"chart": "exact-cartesian-si", "axes": _AXES, "temporal_axis": None},
            "SPATIAL_SUPPORT_CHART")
    point_index, scalar, vector = _target_readings(document["selected_readings"])
    require(raw_digest(selection) == approved_selection_sha256, "SPATIAL_SUPPORT_SELECTION",
            "Use the exact host-selected spatial reading request")
    require(callable(original), "SPATIAL_SUPPORT_ORIGINAL")
    pins = fields(document["original_roles"], _ROLES, "SPATIAL_SUPPORT_ORIGINAL")
    read = original_reader(original, (), prefix="SPATIAL_SUPPORT")
    source, request, packet, transfer_raw, geometry_raw, expected_raw = (read(pins[role], size) for role in _ROLES)
    target = decode(request, budget.limits)
    require(type(target) is dict and target.get("format") == FIELD_REQUEST_FORMAT
            and type(target.get("model")) is str, "SPATIAL_SUPPORT_FIELD")
    binding = bind_source(source).binding(target["model"])
    model = binding.value
    require(type(model) is dict and binding.profile == "supplied-physical-equations/v1"
            and {"time_variable", "domains", "states"} <= model.keys() and model["time_variable"] is None,
            "SPATIAL_SUPPORT_FIELD")
    domains = model["domains"]
    dimensions = {state["name"]: state["dimension"] for state in model["states"]}
    require([row["variable"] for row in domains] == _AXES and all(row["dimension"] == _LENGTH for row in domains)
            and dimensions.get(scalar) == _LENGTH and all(dimensions.get(name) == _VELOCITY for name in vector),
            "SPATIAL_SUPPORT_FIELD_UNITS")
    field = binding.verify(request=request, attachments={pins["field_candidate"]: packet})
    require(field.get("candidate_satisfies_equations_on_box") is True
            and field["model_source_sha256"] == pins["source"] and field["request_sha256"] == pins["field_request"]
            and field["candidate_sha256"] == pins["field_candidate"], "SPATIAL_SUPPORT_FIELD")

    states = decode(packet, budget.limits)["states"]
    zero = Fraction()
    affine = _polynomial(states[scalar], 1, budget)
    slopes = (affine.get((1, 0), zero), affine.get((0, 1), zero))
    flux = tuple(_polynomial(states[name], 0, budget).get((0, 0), zero) for name in vector)
    box = [tuple(rational(value, budget.limits.input_integer_bits) for value in field["closed_box_si"][axis]) for axis in _AXES]
    origin = [lo for lo, _ in box]
    intercept = budget.fraction(affine.get((0, 0), zero) - sum(a * b for a, b in zip(slopes, origin, strict=True)))
    transfer, mesh = _verify_fem_transfer(decode(transfer_raw, budget.limits), budget=budget)
    require(transfer["dimension"] == 2 and len(mesh.parents) == 1 and point_index < len(mesh.child_points),
            "SPATIAL_SUPPORT_MESH")
    points = mesh.child_points
    require(len(points) == len(set(points)) and set(mesh.parent_points) <= set(points), "SPATIAL_SUPPORT_MESH")
    require(all(all(lo <= value <= hi for value, (lo, hi) in zip(point, box, strict=True)) for point in points),
            "SPATIAL_SUPPORT_FIELD_DOMAIN")
    point_ids = {point: index for index, point in enumerate(points)}
    parent, = mesh.document["parent"]["elements"]
    parent_ids = [point_ids[mesh.parent_points[index]] for index in parent]
    child_elements = mesh.document["child"]["elements"]
    provenance = {"axes": _AXES, "spatial_unit": "m", "temporal_axis": None,
                  "vertices": [[format_q(x) for x in point] for point in points],
                  "parent": parent_ids, "children": child_elements, "point_vertex": point_index,
                  "field": {"constant": format_q(intercept), "gradient": [format_q(x) for x in slopes]},
                  "flux": [format_q(x) for x in flux]}
    require(canonical(provenance, budget.limits) == canonical(decode(geometry_raw, budget.limits), budget.limits),
            "SPATIAL_SUPPORT_REFERENCE_BINDING")

    nodal = [row["interpolated_value"] for row in transfer["transfer_rows"]]
    require(all(value == budget.fraction(intercept + sum(a*b for a, b in zip(slopes, point, strict=True)))
                for value, point in zip(nodal, points, strict=True)), "SPATIAL_SUPPORT_NODAL_FIELD")
    parent_row, parent_integral, parent_faces = _readings(parent_ids, mesh.parents[0], points, nodal, flux, budget)
    children, child_faces = [], defaultdict(list)
    child_integral_sum = zero
    for element, geometry in zip(child_elements, mesh.children, strict=True):
        row, integral, faces = _readings(element, geometry, points, nodal, flux, budget)
        children.append(row)
        child_integral_sum = budget.fraction(child_integral_sum + integral)
        for face in faces:
            child_faces[tuple(sorted(face[0]))].append(face)
    interior, boundary, outer = _conservation(mesh, child_faces, parent_faces, budget)
    require(child_integral_sum == parent_integral, "SPATIAL_SUPPORT_INTEGRAL")
    readings = {"point": format_q(nodal[point_index]), "nodal_values": [format_q(x) for x in nodal],
                "parent": parent_row, "children": children, "child_integral_sum": format_q(child_integral_sum),
                "outer_flux_parent": format_q(budget.fraction(sum(face[2] for face in parent_faces))),
                "outer_flux_children": format_q(outer), "internal_face_flux_sums": interior, "temporal_axis": None}
    require(canonical(readings, budget.limits) == canonical(decode(expected_raw, budget.limits), budget.limits),
            "SPATIAL_SUPPORT_REFERENCE_VALUES")
    return {"format": RESULT_FORMAT, "status": "LOCAL_DECISION_VERIFIED", "checker_build": build_identity(),
            "selection_sha256": approved_selection_sha256, "original_roles": pins,
            "readings": readings, "parent_face_conservation": boundary,
            "field": field, "nodal_transfer_status": transfer["status"], "native_proof_established": False,
            "empirical_qualification_established": False, "physical_qualification_established": False}
