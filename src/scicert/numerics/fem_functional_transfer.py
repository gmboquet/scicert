"""Exact transfer of submitted P1 element and boundary linear functionals."""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from ..core.budget import Budget
from ..core.errors import require
from .fem_operator_transfer import (
    FEM_OPERATOR_TRANSFER_FORMAT,
    _boundary_correspondence,
    _check_operator_identity,
    _prolongation,
)
from .fem_refinement import _verify_refinement
from .rational import format_q, rational


FEM_FUNCTIONAL_TRANSFER_FORMAT = "scicert-fem-functional-transfer/0.1"
FEM_FUNCTIONAL_TRANSFER_PROFILE = "fem-functional-transfer/v1"


@dataclass(frozen=True)
class VerifiedFunctionalTransfer:
    """Checked functional transfer plus internal data for dependent contracts."""
    outcome: dict[str, Any]
    checked: Any
    prolongation: list[dict[int, Fraction] | None]
    parent: dict[str, list[Fraction]]
    child: dict[str, list[Fraction]]


def _fields(value: Any, names: set[str], code: str = "FUNCTIONAL_TRANSFER_FIELDS") -> dict[str, Any]:
    require(type(value) is dict and set(value) == names, code)
    return value


def _local_functional(value: Any, size: int, code: str, budget: Budget) -> list[Fraction]:
    require(type(value) is list and len(value) == size, code)
    return [budget.fraction(rational(entry, budget.limits.input_integer_bits)) for entry in value]


def _assemble_functionals(document: dict[str, Any], element_loads: Any, boundary_loads: Any,
                          vertices: int, budget: Budget) -> dict[str, list[Fraction]]:
    """Assemble submitted local values in the mesh's declared vertex order."""
    dimension = document["dimension"]
    require(type(element_loads) is list and len(element_loads) == len(document["elements"]),
            "FUNCTIONAL_ELEMENT_COUNT")
    require(type(boundary_loads) is list and len(boundary_loads) == len(document["boundaries"]),
            "FUNCTIONAL_BOUNDARY_COUNT")
    volume = [Fraction(0) for _ in range(vertices)]
    boundary = [Fraction(0) for _ in range(vertices)]
    for indices, raw in zip(document["elements"], element_loads):
        budget.tick()
        values = _local_functional(raw, dimension + 1, "FUNCTIONAL_ELEMENT_SHAPE", budget)
        for vertex, value in zip(indices, values):
            volume[vertex] = budget.fraction(volume[vertex] + value)
    for record, raw in zip(document["boundaries"], boundary_loads):
        budget.tick()
        values = _local_functional(raw, dimension, "FUNCTIONAL_BOUNDARY_SHAPE", budget)
        for vertex, value in zip(record["vertices"], values):
            boundary[vertex] = budget.fraction(boundary[vertex] + value)
    total = [budget.fraction(volume[index] + boundary[index]) for index in range(vertices)]
    return {"volume": volume, "boundary": boundary, "total": total}


def _check_transpose_identity(parent: list[Fraction], child: list[Fraction],
                              prolongation: list[dict[int, Fraction] | None], name: str,
                              code: str, budget: Budget) -> dict[str, Any]:
    require(len(child) == len(prolongation), "FUNCTIONAL_CHILD_DIMENSION")
    transferred = [Fraction(0) for _ in parent]
    for value, row in zip(child, prolongation):
        require(row is not None, "FUNCTIONAL_CHILD_DIMENSION")
        budget.tick()
        for parent_vertex, weight in row.items():
            transferred[parent_vertex] = budget.fraction(transferred[parent_vertex] + weight * value)
    maximum_residual = Fraction(0)
    for expected, actual in zip(parent, transferred):
        residual = budget.fraction(abs(expected - actual))
        maximum_residual = max(maximum_residual, residual)
    require(len(parent) == len(transferred) and maximum_residual == 0, code,
            f"The exact identity {name} must hold for every global parent basis function")
    return {
        "identity": name,
        "maximum_entry_residual": format_q(maximum_residual),
        "parent_vector": [format_q(entry) for entry in parent],
        "transposed_child_vector": [format_q(entry) for entry in transferred],
    }


def _verify_functional_transfer(value: Any, *, budget: Budget | None = None,
                                require_nested: bool = True) -> VerifiedFunctionalTransfer:
    """Verify local functionals, with optional internal independent-level mode.

    The public functional-transfer route always requires nested P1 identities.
    ``require_nested=False`` is reserved for the explicit independent-target
    refinement-error contract, which still checks geometry, operator identity,
    local assembly and each level's Galerkin problem independently.
    """
    budget = budget or Budget()
    value = _fields(value, {
        "format", "operator_transfer", "parent_element_loads", "child_element_loads",
        "parent_boundary_loads", "child_boundary_loads",
    })
    require(value["format"] == FEM_FUNCTIONAL_TRANSFER_FORMAT, "FUNCTIONAL_TRANSFER_FORMAT")
    operator_document = _fields(value["operator_transfer"], {"format", "refinement"},
                                "FUNCTIONAL_OPERATOR_FIELDS")
    require(operator_document["format"] == FEM_OPERATOR_TRANSFER_FORMAT, "FUNCTIONAL_OPERATOR_FORMAT")

    checked = _verify_refinement(operator_document["refinement"], budget=budget)
    prolongation = _prolongation(checked, budget)
    boundaries = _boundary_correspondence(checked, budget)
    operator = _check_operator_identity(checked, prolongation, budget)

    parent = _assemble_functionals(
        checked.document["parent"], value["parent_element_loads"], value["parent_boundary_loads"],
        len(checked.parent_points), budget,
    )
    child = _assemble_functionals(
        checked.document["child"], value["child_element_loads"], value["child_boundary_loads"],
        len(checked.child_points), budget,
    )
    if require_nested:
        volume = _check_transpose_identity(
            parent["volume"], child["volume"], prolongation,
            "f_parent_volume = P^T f_child_volume", "FUNCTIONAL_VOLUME_IDENTITY", budget,
        )
        boundary = _check_transpose_identity(
            parent["boundary"], child["boundary"], prolongation,
            "f_parent_boundary = P^T f_child_boundary", "FUNCTIONAL_BOUNDARY_IDENTITY", budget,
        )
        total = _check_transpose_identity(
            parent["total"], child["total"], prolongation,
            "f_parent_total = P^T f_child_total", "FUNCTIONAL_TOTAL_IDENTITY", budget,
        )
    else:
        volume = {"identity": "independent-level-volume-functionals", "nested_identity_checked": False}
        boundary = {"identity": "independent-level-boundary-functionals", "nested_identity_checked": False}
        total = {"identity": "independent-level-total-functionals", "nested_identity_checked": False}
    outcome = {
        "status": "P1_FUNCTIONAL_TRANSFER_VERIFIED",
        "profile": FEM_FUNCTIONAL_TRANSFER_PROFILE,
        "dimension": checked.parent_geometry.dimension,
        "parent_vertices": len(checked.parent_points),
        "child_vertices": len(checked.child_points),
        "parent_elements": len(checked.parents),
        "child_elements": len(checked.children),
        "parent_boundary_facets": len(checked.document["parent"]["boundaries"]),
        "child_boundary_facets": len(checked.document["child"]["boundaries"]),
        "operator": operator,
        "boundary_mappings": boundaries,
        "volume_functional": volume,
        "boundary_functional": boundary,
        "total_functional": total,
        "nested_transfer_identity_checked": require_nested,
        "local_functional_semantics": "Element loads align with each element's declared vertex order; boundary loads align with each boundary record's declared vertex order. Both meshes' local values are independently assembled before exact comparison.",
        "native_replay_scope": "Existing nodal-P1, facet-trace and mesh-partition results support the mathematics. No public original-byte per-input functional-transfer replay adapter is claimed.",
        "not_established": [
            "physical source-field quadrature or acquisition derivation of the submitted functionals",
            "a solved Galerkin problem or best-approximation inequality",
            "approximation accuracy convergence rate or asymptotic refinement family",
            "physical domain adequacy or empirical validation",
            "public original-byte native functional-transfer replay",
            "independent review production admission or measured capacity",
        ],
        "qualification_status": "NOT_QUALIFIED",
    }
    return VerifiedFunctionalTransfer(outcome, checked, prolongation, parent, child)


def verify_fem_functional_transfer(value: Any, *, budget: Budget | None = None) -> dict[str, Any]:
    return _verify_functional_transfer(value, budget=budget).outcome
