"""Bind the original two-coordinate scientific assembly to its exact solver."""

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.measures import q, unit
from ..numerics.rational import format_q
from .geolean_handoff_common import fields, original_reader
from .solver_error_budget import _compose_solver_error_budget
from .solver_error_budget_intake import REQUEST as ERROR_BUDGET_REQUEST
from .solver_intake import _selected_certificate


SELECTION = "scicert-scientific-solver-assembly-selection/1"
MODEL = "scicert-two-coordinate-assembly-model/1"
MESH = "scicert-two-coordinate-assembly-mesh/1"
MATERIAL = "scicert-two-coordinate-assembly-material/1"
LOAD = "scicert-two-coordinate-assembly-load/1"
QUANTITY = "scicert-two-coordinate-assembly-quantity/1"
PROOF_INPUT = "scicert-scientific-solver-assembly-proof-input/1"
_METHOD = "symmetric-two-coordinate-coupling/v1"
_ROLES = ("mesh", "material", "load", "quantity")
_PINS = tuple(role + "_sha256" for role in _ROLES)
_PREFIX = "SCIENTIFIC_SOLVER_ASSEMBLY"
_GEOLEAN = "GeoLean.General.ScientificSolverAssembly."


def _ordered_vector(record, cells, budget):
    fields(record, cells, _PREFIX + "_COORDINATES")
    return [format_q(q(record[cell], budget)) for cell in cells]


def _assemble(model, read, budget):
    limits = budget.limits
    mesh = fields(decode(read(model["mesh_sha256"], limits.bytes), limits),
                  ("format", "cells", "edges"), _PREFIX + "_MESH")
    cells = mesh["cells"]
    require(mesh["format"] == MESH and type(cells) is list and len(cells) == 2
            and all(type(cell) is str and bool(cell.strip()) for cell in cells)
            and cells[0] != cells[1] and mesh["edges"] == [cells], _PREFIX + "_MESH")

    sources = {}
    for role, source_format, names in (
        ("material", MATERIAL, ("diagonal_terms", "coupling")),
        ("load", LOAD, ("values",)),
        ("quantity", QUANTITY, ("weights", "offset", "unit")),
    ):
        raw = read(model[role + "_sha256"], limits.bytes)
        source = fields(decode(raw, limits), ("format", "mesh_sha256", *names), _PREFIX + "_ROLE")
        require(source["format"] == source_format and source["mesh_sha256"] == model["mesh_sha256"],
                _PREFIX + "_ROLE_SCOPE", role)
        sources[role] = source

    material = sources["material"]
    diagonal = fields(material["diagonal_terms"], cells, _PREFIX + "_MATERIAL")
    left, right = (q(diagonal[cell], budget) for cell in cells)
    coupling = q(material["coupling"], budget)
    require(left > 0 and right > 0 and coupling > 0, _PREFIX + "_MATERIAL")
    quantity = sources["quantity"]
    unit(quantity["unit"], budget)
    operator = {
        "kind": "csr/v1", "n": 2, "rows": [0, 2, 4], "columns": [0, 1, 0, 1],
        "values": [format_q(budget.fraction(left + coupling)), format_q(coupling),
                   format_q(coupling), format_q(budget.fraction(right + coupling))],
    }
    return {
        "operator": operator,
        "rhs": _ordered_vector(sources["load"]["values"], cells, budget),
        "candidate": _ordered_vector(model["candidate"], cells, budget),
        "qoi": {"offset": format_q(q(quantity["offset"], budget)),
                "weights": _ordered_vector(quantity["weights"], cells, budget)},
    }, quantity["unit"]


def prepare_scientific_solver_assembly(selection_raw, original, *, adopted_digest, budget=None):
    """Require the same independently assembled model, solver problem and target."""
    budget = budget or Budget()
    limits = budget.limits
    require(callable(original) and type(selection_raw) is bytes, _PREFIX + "_ORIGINAL")
    require(len(selection_raw) <= limits.bytes, "BYTE_LIMIT")
    require(raw_digest(selection_raw) == adopted_digest, _PREFIX + "_SELECTION")
    selection = fields(decode(selection_raw, limits), (
        "format", "model_sha256", "solver_selection_sha256", "error_budget_request_sha256",
    ), _PREFIX + "_SELECTION")
    require(selection["format"] == SELECTION, _PREFIX + "_SELECTION")
    read = original_reader(original, (), prefix=_PREFIX)
    model_pin = selection["model_sha256"]
    solver_pin = selection["solver_selection_sha256"]
    model = fields(decode(read(model_pin, limits.bytes), limits),
                   ("format", "method", "candidate", *_PINS), _PREFIX + "_MODEL")
    require(model["format"] == MODEL and model["method"] == _METHOD, _PREFIX + "_MODEL")
    solver_raw = read(solver_pin, limits.bytes)
    solver_selection = fields(decode(solver_raw, limits), ("format", "packet_sha256", "request_sha256"),
                              _PREFIX + "_SOLVER_SELECTION")
    packet_raw = read(solver_selection["packet_sha256"], limits.bytes)
    request_raw = read(solver_selection["request_sha256"], limits.bytes)
    _, checked = _selected_certificate(solver_raw, packet_raw, request_raw, solver_pin, budget)

    expected, quantity_unit = _assemble(model, read, budget)
    claim = checked.claim()
    for role, value in expected.items():
        require(canonical(claim[role], limits) == canonical(value, limits),
                _PREFIX + "_FOREIGN_SOLVE", role)
    numerical = checked.outcome()
    original_packet = decode(packet_raw, limits)
    retained_budget = None
    budget_pin = selection["error_budget_request_sha256"]
    if budget_pin is not None:
        raw = read(budget_pin, limits.bytes)
        request = decode(raw, limits)
        require(type(request) is dict and request.get("format") == ERROR_BUDGET_REQUEST
                and request.get("model_sha256") == model_pin and request.get("solver_selection_sha256") == solver_pin,
                _PREFIX + "_BUDGET_SCOPE")
        target = decode(read(request.get("target_sha256"), limits.bytes), limits)
        require(type(target) is dict and target.get("selector") == {"kind": "affine/v1"}
                and canonical(target.get("unit"), limits) == canonical(quantity_unit, limits),
                _PREFIX + "_BUDGET_TARGET")
        retained_budget = _compose_solver_error_budget(raw, original, budget_pin, budget, checked)

    return {
        "format": PROOF_INPUT,
        "selection_sha256": adopted_digest,
        "model_sha256": model_pin,
        "model_roles": {role: model[role] for role in _PINS},
        "solver_selection_sha256": solver_pin,
        "solver_originals": {key: solver_selection[key] for key in ("packet_sha256", "request_sha256")},
        "assembled_claim": claim,
        "quantity_unit": quantity_unit,
        "solver_result": numerical,
        "arithmetic": original_packet["arithmetic"],
        "original_error_channels": original_packet["error_channels"],
        "error_budget": retained_budget,
        "formal_intake": "GEOLEAN-IN-W41-A04",
        "required_theorems": [_GEOLEAN + name for name in (
            "Checked.scientific_request", "Checked.affineAlgebraicError_radius", "AffineErrorModel.total_enclosure",
        )],
        "formal_intake_complete": False,
        "physical_model_correspondence_established": False,
    }
