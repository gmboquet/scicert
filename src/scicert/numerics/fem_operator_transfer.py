"""Full P1 prolongation-operator and physical-boundary correspondence checks."""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
from itertools import combinations
from typing import Any

from ..core.budget import Budget
from ..core.errors import require
from .fem_refinement import _barycentric, _verify_refinement
from .rational import format_q


FEM_OPERATOR_TRANSFER_FORMAT = "scicert-fem-operator-transfer/0.1"
FEM_OPERATOR_TRANSFER_PROFILE = "fem-operator-transfer/v1"


def _fields(value: Any, names: set[str], code: str = "OPERATOR_TRANSFER_FIELDS") -> dict[str, Any]:
    require(type(value) is dict and set(value) == names, code)
    return value


def _prolongation(checked: Any, budget: Budget) -> list[dict[int, Fraction] | None]:
    """Construct one unique global sparse P row per child vertex.

    Different parent-cell representations at a shared child vertex must induce
    the same global parent-basis coefficients. This is the conformity property
    needed by the global operator identity, not merely one local interpolation.
    """
    parent_document = checked.document["parent"]
    child_document = checked.document["child"]
    dimension = checked.parent_geometry.dimension
    rows: list[dict[int, Fraction] | None] = [None] * len(checked.child_points)
    for assignment in checked.assignments:
        child_index, parent_index = assignment["child_element"], assignment["parent_element"]
        budget.tick()
        require(checked.child_geometry.materials[child_index].tensor ==
                checked.parent_geometry.materials[parent_index].tensor,
                "OPERATOR_TRANSFER_MATERIAL_MISMATCH")
        parent_indices = parent_document["elements"][parent_index]
        for child_vertex in child_document["elements"][child_index]:
            weights = _barycentric(checked.child_points[child_vertex], checked.parents[parent_index],
                                   dimension, budget)
            sparse = {parent_indices[local]: weight for local, weight in enumerate(weights) if weight}
            if rows[child_vertex] is None:
                rows[child_vertex] = sparse
            else:
                require(rows[child_vertex] == sparse, "OPERATOR_TRANSFER_REPRESENTATION_MISMATCH")
    require(all(row is not None for row in rows), "OPERATOR_TRANSFER_VERTEX_COVERAGE")
    return rows


def _boundary_correspondence(checked: Any, budget: Budget) -> list[dict[str, Any]]:
    """Match external facets geometrically and compare their physical labels."""
    parent_document = checked.document["parent"]
    child_document = checked.document["child"]
    dimension = checked.parent_geometry.dimension
    facet_cells: dict[tuple[int, ...], list[int]] = {}
    for cell_index, indices in enumerate(child_document["elements"]):
        for facet in combinations(sorted(indices), dimension):
            facet_cells.setdefault(facet, []).append(cell_index)
    child_external = {facet: cells[0] for facet, cells in facet_cells.items() if len(cells) == 1}
    parent_external = {tuple(sorted(record["vertices"])): record
                       for record in parent_document["boundaries"]}
    assignments = {entry["child_element"]: entry["parent_element"] for entry in checked.assignments}
    mappings = []
    covered_parent_facets = set()

    for child_record in child_document["boundaries"]:
        budget.tick()
        child_facet = tuple(sorted(child_record["vertices"]))
        child_cell = child_external[child_facet]
        parent_index = assignments[child_cell]
        parent_indices = parent_document["elements"][parent_index]
        candidates = []
        for parent_facet, parent_record in parent_external.items():
            if not set(parent_facet).issubset(parent_indices):
                continue
            opposite = next(vertex for vertex in parent_indices if vertex not in parent_facet)
            opposite_local = parent_indices.index(opposite)
            on_facet = True
            for child_vertex in child_facet:
                weights = _barycentric(checked.child_points[child_vertex], checked.parents[parent_index],
                                       dimension, budget)
                if weights[opposite_local] != 0:
                    on_facet = False
                    break
            if on_facet:
                candidates.append((parent_facet, parent_record))
        require(len(candidates) == 1, "OPERATOR_TRANSFER_BOUNDARY_IDENTITY")
        parent_facet, parent_record = candidates[0]
        require(child_record["kind"] == parent_record["kind"] and
                child_record["unit"] == parent_record["unit"],
                "OPERATOR_TRANSFER_BOUNDARY_CONDITION")
        covered_parent_facets.add(parent_facet)
        mappings.append({
            "child_facet": list(child_facet), "parent_facet": list(parent_facet),
            "child_element": child_external[child_facet], "parent_element": parent_index,
            "kind": child_record["kind"], "unit": child_record["unit"],
        })
    require(covered_parent_facets == set(parent_external), "OPERATOR_TRANSFER_BOUNDARY_COVERAGE")
    return mappings


def _dense_stiffness(stiffness: Any) -> dict[tuple[int, int], Fraction]:
    return {(row, stiffness.columns[position]): stiffness.values[position]
            for row in range(stiffness.n)
            for position in range(stiffness.rows[row], stiffness.rows[row + 1])}


def _check_operator_identity(checked: Any, prolongation: list[dict[int, Fraction] | None],
                             budget: Budget) -> dict[str, Any]:
    parent = _dense_stiffness(checked.parent_geometry.stiffness)
    child = checked.child_geometry.stiffness
    composed: dict[tuple[int, int], Fraction] = {}
    for child_row, left in enumerate(prolongation):
        require(left is not None, "OPERATOR_TRANSFER_VERTEX_COVERAGE")
        for position in range(child.rows[child_row], child.rows[child_row + 1]):
            child_column, coefficient = child.columns[position], child.values[position]
            right = prolongation[child_column]
            require(right is not None, "OPERATOR_TRANSFER_VERTEX_COVERAGE")
            for parent_row, left_weight in left.items():
                for parent_column, right_weight in right.items():
                    budget.tick()
                    entry = budget.fraction(left_weight * coefficient * right_weight)
                    key = (parent_row, parent_column)
                    composed[key] = budget.fraction(composed.get(key, Fraction(0)) + entry)
    maximum_residual = Fraction(0)
    for key in set(parent).union(composed):
        residual = budget.fraction(abs(composed.get(key, Fraction(0)) - parent.get(key, Fraction(0))))
        maximum_residual = max(maximum_residual, residual)
    require(maximum_residual == 0, "OPERATOR_TRANSFER_IDENTITY",
            "The exact identity K_parent = P^T K_child P must hold entrywise")
    return {
        "identity": "K_parent = P^T K_child P",
        "entries_checked": len(set(parent).union(composed)),
        "parent_nonzeros": sum(value != 0 for value in parent.values()),
        "composed_nonzeros": sum(value != 0 for value in composed.values()),
        "maximum_entry_residual": format_q(maximum_residual),
    }


def verify_fem_operator_transfer(value: Any, *, budget: Budget | None = None) -> dict[str, Any]:
    """Verify full P1 operator transfer and external physical-boundary labels."""
    budget = budget or Budget()
    value = _fields(value, {"format", "refinement"})
    require(value["format"] == FEM_OPERATOR_TRANSFER_FORMAT, "OPERATOR_TRANSFER_FORMAT")
    checked = _verify_refinement(value["refinement"], budget=budget)
    prolongation = _prolongation(checked, budget)
    boundaries = _boundary_correspondence(checked, budget)
    operator = _check_operator_identity(checked, prolongation, budget)
    rows = [{
        "child_vertex": child_vertex,
        "coefficients": [{"parent_vertex": parent_vertex, "weight": weight}
                         for parent_vertex, weight in sorted(weights.items())],
    } for child_vertex, weights in enumerate(prolongation) if weights is not None]
    return {
        "status": "P1_OPERATOR_TRANSFER_VERIFIED",
        "profile": FEM_OPERATOR_TRANSFER_PROFILE,
        "dimension": checked.parent_geometry.dimension,
        "parent_vertices": len(checked.parent_points),
        "child_vertices": len(checked.child_points),
        "parent_elements": len(checked.parents),
        "child_elements": len(checked.children),
        "prolongation_rows": rows,
        "cell_material_pairs_checked": len(checked.assignments),
        "boundary_mappings": boundaries,
        "operator": operator,
        "material_correspondence": "exact-cellwise-diffusion-tensor-equality",
        "boundary_correspondence": "Every child external facet lies in exactly one parent external facet with identical kind and unit; every parent external facet is covered.",
        "energy_semantics": "The full entrywise operator identity implies stiffness-energy preservation for every parent nodal vector under exact P1 prolongation.",
        "lean_theorems_reused": [
            "SciCert.FEM.SimplexIntegration.p1Reference_barycentric",
            "SciCert.FEM.SimplexIntegration.FacetMatch.p1_trace",
            "SciCert.FEM.SimplexIntegration.SeparatedMesh.volume_sum",
        ],
        "native_replay_scope": "Existing nodal-P1, facet-trace and mesh-partition results support the mathematics. No public original-byte per-input operator-transfer replay adapter is claimed.",
        "not_established": [
            "load and source-functional correspondence",
            "a solved Galerkin problem or best-approximation inequality",
            "approximation accuracy convergence rate or asymptotic refinement family",
            "physical domain adequacy or empirical validation",
            "public original-byte native operator-transfer replay",
            "independent review production admission or measured capacity",
        ],
        "qualification_status": "NOT_QUALIFIED",
    }
