"""Reassemble the coefficient solves of an original resolved FEM root."""

from dataclasses import replace
from fractions import Fraction
from math import factorial

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.measures import q
from ..core.scientific_context import _prepare_resolved_fem_request
from ..numerics.fem_certificates import _determinant, verify_geometry_and_assembly
from ..numerics.rational import format_q, rational
from .geolean_handoff_common import fields, original_reader
from .solver_witness_intake import prepare_solver_witness


SELECTION = "scicert-resolved-fem-solver-selection/1"
PROOF_INPUT = "scicert-resolved-fem-solver-proof-input/1"
_PREFIX = "RESOLVED_FEM_SOLVER"


def _mesh_operator(mesh, model, state_dimension, budget):
    limits = budget.limits
    require(type(mesh) is dict and mesh.get("dimension") == model["dimension"]
            and mesh.get("vertices") == model["points"]
            and canonical(mesh.get("elements"), limits) == canonical(model["cells"], limits)
            and mesh.get("diffusion") == [model["diffusion"]] * len(model["cells"]),
            _PREFIX + "_MESH_SCOPE")

    dimension = model["dimension"]
    points = [tuple(q(value, budget) for value in row) for row in model["points"]]
    require(all(len(row) == dimension for row in points), _PREFIX + "_GEOMETRY")
    oriented, volumes = [], []
    for cell in model["cells"]:
        require(len(cell) == dimension + 1 and all(0 <= vertex < len(points) for vertex in cell),
                _PREFIX + "_GEOMETRY")
        base, *corners = [points[index] for index in cell]
        edges = [[budget.fraction(corner[axis] - base[axis]) for corner in corners]
                 for axis in range(dimension)]
        determinant = budget.fraction(_determinant(edges))
        require(determinant != 0, _PREFIX + "_GEOMETRY")
        # Stiffness uses the same global basis after orienting each simplex.
        oriented.append(cell if determinant > 0 else [*cell[:-2], cell[-1], cell[-2]])
        volumes.append(budget.fraction(abs(determinant) / factorial(dimension)))
    geometry = verify_geometry_and_assembly({**mesh, "elements": oriented}, budget=budget)
    require(all(face["kind"] == "dirichlet/v1"
                and [format_q(Fraction(value)) for value in face["unit"]] == state_dimension
                for face in mesh["boundaries"]), _PREFIX + "_BOUNDARY")
    fixed = {node for face in mesh["boundaries"] for node in face["vertices"]}
    free = [node for node in range(len(points)) if node not in fixed]
    require(free, _PREFIX + "_FREE_COORDINATES")
    index = {node: key for key, node in enumerate(free)}
    stiffness = geometry.stiffness
    rows, columns, values = [0], [], []
    for node in free:
        for k in range(stiffness.rows[node], stiffness.rows[node + 1]):
            budget.tick()
            column = stiffness.columns[k]
            if column in index:
                columns.append(index[column])
                values.append(format_q(stiffness.values[k]))
        rows.append(len(columns))
    return {"kind": "csr/v1", "n": len(free), "rows": rows, "columns": columns, "values": values}, free, volumes


def _hat_loads(cells, volumes, inputs, free, dimension, budget):
    require(len(cells) == len(inputs), _PREFIX + "_CELL_COEFFICIENTS")
    values = {node: Fraction(0) for node in free}
    for cell, volume, raw in zip(cells, volumes, inputs, strict=True):
        moment = budget.fraction(q(raw, budget) * volume / (dimension + 1))
        for node in cell:
            if node in values:
                values[node] = budget.fraction(values[node] + moment)
    return [format_q(value) for value in values.values()]


def _coefficient_witness(row, read, budget):
    fields(row, ("index", "selection_sha256", "residual_norm", "arithmetic_profile",
                 "preconditioner_sha256"), _PREFIX + "_COEFFICIENT")
    pin = row["selection_sha256"]
    limits = budget.limits
    raw = read(pin, limits.bytes)
    solver_selection = fields(decode(raw, limits), ("format", "packet_sha256", "request_sha256"),
                              _PREFIX + "_COEFFICIENT")
    packet = read(solver_selection["packet_sha256"], limits.bytes)
    request = read(solver_selection["request_sha256"], limits.bytes)
    preconditioner = row["preconditioner_sha256"]
    preconditioner_raw = None if preconditioner is None else read(preconditioner, limits.bytes)

    # The packet's measured arithmetic width applies to this solver check.
    # Each coefficient still uses the enclosing time and work limits.
    remaining = limits.steps - budget.steps
    require(remaining > 0, "RESOURCE_LIMIT")
    local = Budget(replace(limits, steps=remaining))
    local.started = budget.started
    checked = prepare_solver_witness(
        raw, packet, request, adopted_digest=pin, preconditioner_raw=preconditioner_raw, budget=local,
    )
    budget.tick(local.steps)
    budget.arithmetic_peak_bits = max(budget.arithmetic_peak_bits, local.arithmetic_peak_bits)
    require(checked["residual"]["norm"] == row["residual_norm"]
            and checked["arithmetic"]["outward_rounding"] == row["arithmetic_profile"], _PREFIX + "_PROFILE")
    checked["original_error_channels"] = decode(packet, limits)["error_channels"]
    return checked


def prepare_resolved_fem_solver_inputs(
        selection_raw, source, request, attachments, context, original, *, adopted_digest, budget=None):
    """Prepare the original Galerkin solves consumed by the selected W38 root."""
    budget = budget or Budget()
    require(callable(original), _PREFIX + "_ORIGINAL")
    selection = _solver_selection(selection_raw, adopted_digest, budget)
    correspondence, numerical = _prepare_resolved_fem_request(
        source, request, attachments, context, selection["qoi"],
        expected_request=selection["proof_request_sha256"], expected_ingress=selection["ingress_sha256"],
        expected_target=selection["model_target_sha256"], budget=budget,
    )
    return _check_resolved_fem_solves(selection, correspondence, numerical, original, budget, adopted_digest)


def _solver_selection(selection_raw, adopted_digest, budget):
    limits = budget.limits
    require(type(selection_raw) is bytes, _PREFIX + "_ORIGINAL")
    require(len(selection_raw) <= limits.bytes, "BYTE_LIMIT")
    require(raw_digest(selection_raw) == adopted_digest, _PREFIX + "_SELECTION")
    selection = fields(decode(selection_raw, limits), (
        "format", "qoi", "ingress_sha256", "model_target_sha256", "proof_request_sha256",
        "reference_scope_sha256", "mesh_sha256", "coefficients",
    ), _PREFIX + "_SELECTION")
    require(selection["format"] == SELECTION and type(selection["qoi"]) is str, _PREFIX + "_SELECTION")
    return selection


def _check_resolved_fem_solves(selection, correspondence, numerical, original, budget, adopted_digest):
    limits = budget.limits
    scope = correspondence["scope"]
    require((selection["reference_scope_sha256"], selection["ingress_sha256"],
             selection["model_target_sha256"], selection["proof_request_sha256"])
            == (correspondence["scope_identity"], scope["ingress"], scope["model_target"], scope["request"]),
            _PREFIX + "_ROOT")
    family = numerical["base"]["family"]
    model = family["model"]
    read = original_reader(original, (), prefix=_PREFIX)
    mesh = decode(read(selection["mesh_sha256"], limits.bytes), limits)
    operator, free, volumes = _mesh_operator(mesh, model, numerical["context"]["signature"]["state"], budget)
    cells, dimension = model["cells"], model["dimension"]
    quantity = {"offset": "0/1", "weights": _hat_loads(cells, volumes, numerical["base"]["density"],
                                                      free, dimension, budget)}
    roster = selection["coefficients"]
    require(type(roster) is list and len(roster) == model["parameter_count"] + 1, _PREFIX + "_COEFFICIENTS")
    envelopes = [Fraction(1)]
    for bound in model["parameter_box"]:
        lower, upper = q(bound["lower"], budget), q(bound["upper"], budget)
        require(lower <= upper, _PREFIX + "_PARAMETER_BOX")
        envelopes.append(max(abs(lower), abs(upper)))

    results = []
    uniform_radius = Fraction(0)
    fixed = set(range(len(model["points"]))).difference(free)
    for index, row in enumerate(roster):
        require(type(row) is dict and type(row.get("index")) is int and row["index"] == index,
                _PREFIX + "_COEFFICIENTS")
        candidate = family["candidate_coefficients"][index]
        require(len(candidate) == len(model["points"]) and all(q(candidate[node], budget) == 0 for node in fixed),
                _PREFIX + "_BOUNDARY_CANDIDATE")
        expected = {
            "operator": operator,
            "rhs": _hat_loads(cells, volumes, model["load_coefficients"][index], free, dimension, budget),
            "candidate": [candidate[node] for node in free],
            "qoi": quantity,
        }
        witness = _coefficient_witness(row, read, budget)
        for key, value in expected.items():
            require(canonical(witness["original_claim"][key], limits) == canonical(value, limits),
                    _PREFIX + "_FOREIGN_SOLVE", f"{index}:{key}")
        enclosure = witness["requested_quantity"]
        lower, upper = (rational(enclosure[key], limits.arithmetic_bits) for key in ("lower", "upper"))
        radius = budget.fraction((upper - lower) / 2)
        uniform_radius = budget.fraction(uniform_radius + envelopes[index] * radius)
        results.append({"index": index, "parameter_envelope": format_q(envelopes[index]),
                        "requested_quantity_radius": format_q(radius), "witness": witness})
    return {
        "format": PROOF_INPUT,
        "selection_sha256": adopted_digest,
        "reference": correspondence,
        "mesh_sha256": selection["mesh_sha256"],
        "free_vertices": free,
        "quantity": quantity,
        "coefficient_solves": results,
        "uniform_algebraic_quantity_radius": format_q(uniform_radius),
        "formal_intakes": ["GEOLEAN-IN-W41-A04", "GEOLEAN-IN-W42-A04"],
        "formal_assembly_established": False,
        "physical_error_established": False,
        "statistical_coverage_established": False,
    }
