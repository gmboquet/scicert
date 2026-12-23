"""Exact P1 nodal prolongation and transferred-vector energy checks.

The nested refinement checker supplies the only geometry, containment and
assembly engine. This layer verifies a submitted child vector against the
parent's affine interpolation on every child cell and recomputes both energies.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Any

from ..core.budget import Budget
from ..core.errors import require
from .fem_refinement import _barycentric, _verify_refinement
from .rational import format_q, rational


FEM_TRANSFER_FORMAT = "scicert-fem-transfer/0.1"
FEM_TRANSFER_PROFILE = "fem-transfer/v1"


def _fields(value: Any, names: set[str], code: str = "TRANSFER_FIELDS") -> dict[str, Any]:
    require(type(value) is dict and set(value) == names, code)
    return value


def _nodal_values(value: Any, vertices: int, code: str, budget: Budget) -> list[Fraction]:
    require(type(value) is list and len(value) == vertices, code)
    return [budget.fraction(rational(entry, budget.limits.input_integer_bits)) for entry in value]


def _energy(stiffness: Any, values: list[Fraction], budget: Budget) -> Fraction:
    require(stiffness.n == len(values), "TRANSFER_OPERATOR_DIMENSION")
    total = Fraction(0)
    for row in range(stiffness.n):
        budget.tick()
        for position in range(stiffness.rows[row], stiffness.rows[row + 1]):
            column, coefficient = stiffness.columns[position], stiffness.values[position]
            total = budget.fraction(total + values[row] * coefficient * values[column])
    return total


def verify_fem_transfer(value: Any, *, budget: Budget | None = None) -> dict[str, Any]:
    """Verify exact P1 transfer and energy for one submitted nodal vector.

    Equality of the two quadratic forms applies to this vector only. It is not
    presented as a full matrix identity, a solved Galerkin problem, or an
    asymptotic convergence result.
    """
    outcome, _ = _verify_fem_transfer(value, budget=budget or Budget())
    return outcome


def _verify_fem_transfer(value: Any, *, budget: Budget):
    """Return the P1 result and the same checked geometry for typed consumers."""
    value = _fields(value, {"format", "refinement", "parent_nodal_values", "child_nodal_values"})
    require(value["format"] == FEM_TRANSFER_FORMAT, "TRANSFER_FORMAT")
    checked = _verify_refinement(value["refinement"], budget=budget)
    parent_document = checked.document["parent"]
    child_document = checked.document["child"]
    parent_values = _nodal_values(value["parent_nodal_values"], len(checked.parent_points),
                                  "TRANSFER_PARENT_NODAL_IDENTITY", budget)
    child_values = _nodal_values(value["child_nodal_values"], len(checked.child_points),
                                 "TRANSFER_CHILD_NODAL_IDENTITY", budget)
    dimension = checked.parent_geometry.dimension

    rows: list[dict[str, Any] | None] = [None] * len(child_values)
    maximum_residual = Fraction(0)
    representations = 0
    for assignment in checked.assignments:
        child_index, parent_index = assignment["child_element"], assignment["parent_element"]
        budget.tick()
        require(checked.child_geometry.materials[child_index].tensor ==
                checked.parent_geometry.materials[parent_index].tensor,
                "TRANSFER_MATERIAL_MISMATCH",
                "Prolonged energy requires identical cellwise diffusion tensors")
        parent_indices = parent_document["elements"][parent_index]
        for child_vertex in child_document["elements"][child_index]:
            weights = _barycentric(checked.child_points[child_vertex], checked.parents[parent_index],
                                   dimension, budget)
            expected = budget.fraction(sum((weight * parent_values[parent_indices[local]]
                                            for local, weight in enumerate(weights)), Fraction(0)))
            residual = budget.fraction(abs(child_values[child_vertex] - expected))
            maximum_residual = max(maximum_residual, residual)
            require(residual == 0, "TRANSFER_NODAL_VALUE",
                    "Every child nodal value must equal exact parent P1 interpolation")
            representations += 1
            if rows[child_vertex] is None:
                rows[child_vertex] = {
                    "child_vertex": child_vertex,
                    "parent_element": parent_index,
                    "parent_vertices": list(parent_indices),
                    "barycentric_weights": list(weights),
                    "interpolated_value": expected,
                    "submitted_value": child_values[child_vertex],
                }

    require(all(row is not None for row in rows), "TRANSFER_VERTEX_COVERAGE")
    parent_energy = _energy(checked.parent_geometry.stiffness, parent_values, budget)
    child_energy = _energy(checked.child_geometry.stiffness, child_values, budget)
    energy_residual = budget.fraction(abs(child_energy - parent_energy))
    require(energy_residual == 0, "TRANSFER_ENERGY_MISMATCH",
            "Exact P1 prolongation must preserve the transferred vector's assembled energy")

    return {
        "status": "P1_TRANSFER_VERIFIED",
        "profile": FEM_TRANSFER_PROFILE,
        "dimension": dimension,
        "parent_vertices": len(parent_values),
        "child_vertices": len(child_values),
        "parent_elements": len(checked.parents),
        "child_elements": len(checked.children),
        "transfer_rows": rows,
        "cell_material_pairs_checked": len(checked.assignments),
        "local_representations_checked": representations,
        "maximum_nodal_residual": format_q(maximum_residual),
        "parent_energy": format_q(parent_energy),
        "child_energy": format_q(child_energy),
        "energy_residual": format_q(energy_residual),
        "material_correspondence": "exact-cellwise-diffusion-tensor-equality",
        "energy_semantics": "The submitted child vector is the exact parent P1 prolongation and its assembled stiffness quadratic form equals the parent's; no full matrix identity is inferred from one vector.",
        "native_replay_scope": "The existing affine-cell and mesh-partition library supports the geometric argument. No public original-byte per-input transfer or energy replay adapter is claimed.",
        "not_established": [
            "physical boundary or Dirichlet trace correspondence",
            "a full prolongation matrix or global operator identity beyond the checked vector",
            "a solved Galerkin problem or best-approximation inequality",
            "approximation accuracy convergence rate or asymptotic refinement family",
            "physical domain adequacy or empirical validation",
            "public original-byte native transfer replay",
            "independent review production admission or measured capacity",
        ],
        "qualification_status": "NOT_QUALIFIED",
    }, checked
