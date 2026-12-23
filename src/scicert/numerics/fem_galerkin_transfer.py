"""Exact constrained Galerkin transfer and submitted-target best approximation."""
from __future__ import annotations

from fractions import Fraction
from typing import Any

from ..core.budget import Budget
from ..core.errors import require
from .fem_functional_transfer import _verify_functional_transfer
from .fem_transfer import _energy
from .rational import format_q, rational


FEM_GALERKIN_TRANSFER_FORMAT = "scicert-fem-galerkin-transfer/0.1"
FEM_GALERKIN_TRANSFER_PROFILE = "fem-galerkin-transfer/v1"


def _fields(value: Any, names: set[str], code: str = "GALERKIN_FIELDS") -> dict[str, Any]:
    require(type(value) is dict and set(value) == names, code)
    return value


def _vector(value: Any, size: int, code: str, budget: Budget) -> list[Fraction]:
    require(type(value) is list and len(value) == size, code)
    return [budget.fraction(rational(entry, budget.limits.input_integer_bits)) for entry in value]


def _free_mask(value: Any, size: int, code: str) -> list[bool]:
    require(type(value) is list and all(type(entry) is int and 0 <= entry < size for entry in value), code)
    require(len(set(value)) == len(value), code)
    selected = set(value)
    return [index in selected for index in range(size)]


def _check_dirichlet(document: dict[str, Any], free: list[bool], code: str) -> None:
    for record in document["boundaries"]:
        if record["kind"] == "dirichlet/v1":
            require(all(not free[vertex] for vertex in record["vertices"]), code,
                    "Every vertex on a Dirichlet facet must be constrained")


def _check_homogeneous(values: list[Fraction], free: list[bool], code: str) -> None:
    require(all(value == 0 for value, is_free in zip(values, free) if not is_free), code,
            "Trial functions must vanish at every constrained vertex")


def _matvec(stiffness: Any, values: list[Fraction], budget: Budget) -> list[Fraction]:
    result = []
    for row in range(stiffness.n):
        budget.tick()
        result.append(budget.fraction(sum(
            (stiffness.values[position] * values[stiffness.columns[position]]
             for position in range(stiffness.rows[row], stiffness.rows[row + 1])),
            Fraction(0),
        )))
    return result


def _check_normal(stiffness: Any, values: list[Fraction], load: list[Fraction], free: list[bool],
                  code: str, budget: Budget) -> dict[str, Any]:
    image = _matvec(stiffness, values, budget)
    maximum = Fraction(0)
    equations = 0
    for index, is_free in enumerate(free):
        if not is_free:
            continue
        residual = budget.fraction(abs(image[index] - load[index]))
        maximum = max(maximum, residual)
        equations += 1
    require(maximum == 0, code, "The Galerkin/normal equation must hold at every free vertex")
    return {"equations_checked": equations, "maximum_free_residual": format_q(maximum)}


def _prolong(values: list[Fraction], prolongation: list[dict[int, Fraction] | None],
             budget: Budget) -> list[Fraction]:
    result = []
    for row in prolongation:
        require(row is not None, "GALERKIN_PROLONGATION_COVERAGE")
        result.append(budget.fraction(sum(
            (weight * values[parent] for parent, weight in row.items()), Fraction(0),
        )))
    return result


def _check_correspondence(child: list[Fraction], expected: list[Fraction], code: str,
                          budget: Budget) -> dict[str, Any]:
    maximum = Fraction(0)
    for actual, target in zip(child, expected):
        residual = budget.fraction(abs(actual - target))
        maximum = max(maximum, residual)
    require(len(child) == len(expected) and maximum == 0, code)
    return {"maximum_nodal_residual": format_q(maximum)}


def _best_approximation(stiffness: Any, target: list[Fraction], solution: list[Fraction],
                        competitor: list[Fraction], code: str, budget: Budget) -> dict[str, Any]:
    error = [budget.fraction(target[index] - solution[index]) for index in range(len(target))]
    competitor_error = [budget.fraction(target[index] - competitor[index]) for index in range(len(target))]
    increment = [budget.fraction(solution[index] - competitor[index]) for index in range(len(target))]
    error_energy = _energy(stiffness, error, budget)
    competitor_energy = _energy(stiffness, competitor_error, budget)
    increment_energy = _energy(stiffness, increment, budget)
    residual = budget.fraction(competitor_energy - error_energy - increment_energy)
    require(error_energy >= 0 and increment_energy >= 0, "GALERKIN_ENERGY_SEMINORM")
    require(residual == 0, code,
            "The exact energy Pythagorean identity must hold for the submitted competitor")
    require(error_energy <= competitor_energy, code)
    return {
        "target_error_energy": format_q(error_energy),
        "competitor_error_energy": format_q(competitor_energy),
        "solution_competitor_energy": format_q(increment_energy),
        "pythagorean_residual": format_q(residual),
        "inequality": "||target-solution||_A <= ||target-competitor||_A",
    }


def verify_fem_galerkin_transfer(value: Any, *, budget: Budget | None = None) -> dict[str, Any]:
    """Verify homogeneous constrained discrete solutions and energy projection.

    The best-approximation statement concerns the two submitted target vectors
    and their homogeneous P1 trial spaces. It is not a claim about an unavailable
    continuum solution, physical adequacy, or an asymptotic convergence family.
    """
    budget = budget or Budget()
    value = _fields(value, {
        "format", "functional_transfer", "parent_free_vertices", "child_free_vertices",
        "parent_solution", "child_solution", "parent_target", "child_target",
        "parent_competitor", "child_competitor",
    })
    require(value["format"] == FEM_GALERKIN_TRANSFER_FORMAT, "GALERKIN_FORMAT")
    functional = _verify_functional_transfer(value["functional_transfer"], budget=budget)
    checked = functional.checked
    prolongation = functional.prolongation
    parent_document = checked.document["parent"]
    child_document = checked.document["child"]

    parent_free = _free_mask(value["parent_free_vertices"], len(checked.parent_points),
                             "GALERKIN_PARENT_FREE_VERTICES")
    child_free = _free_mask(value["child_free_vertices"], len(checked.child_points),
                            "GALERKIN_CHILD_FREE_VERTICES")
    require(any(parent_free) and any(child_free), "GALERKIN_EMPTY_TRIAL_SPACE")
    _check_dirichlet(parent_document, parent_free, "GALERKIN_PARENT_DIRICHLET_FREE")
    _check_dirichlet(child_document, child_free, "GALERKIN_CHILD_DIRICHLET_FREE")
    expected_child_free = []
    for row in prolongation:
        require(row is not None, "GALERKIN_PROLONGATION_COVERAGE")
        expected_child_free.append(any(parent_free[parent] for parent in row))
    require(child_free == expected_child_free, "GALERKIN_TRIAL_SPACE_CORRESPONDENCE",
            "A child vertex is free exactly when at least one nonzero parent coefficient is free")

    parent_solution = _vector(value["parent_solution"], len(checked.parent_points),
                              "GALERKIN_PARENT_SOLUTION", budget)
    child_solution = _vector(value["child_solution"], len(checked.child_points),
                             "GALERKIN_CHILD_SOLUTION", budget)
    parent_target = _vector(value["parent_target"], len(checked.parent_points),
                            "GALERKIN_PARENT_TARGET", budget)
    child_target = _vector(value["child_target"], len(checked.child_points),
                           "GALERKIN_CHILD_TARGET", budget)
    parent_competitor = _vector(value["parent_competitor"], len(checked.parent_points),
                                "GALERKIN_PARENT_COMPETITOR", budget)
    child_competitor = _vector(value["child_competitor"], len(checked.child_points),
                               "GALERKIN_CHILD_COMPETITOR", budget)
    _check_homogeneous(parent_solution, parent_free, "GALERKIN_PARENT_SOLUTION_CONSTRAINT")
    _check_homogeneous(child_solution, child_free, "GALERKIN_CHILD_SOLUTION_CONSTRAINT")
    _check_homogeneous(parent_competitor, parent_free, "GALERKIN_PARENT_COMPETITOR_CONSTRAINT")
    _check_homogeneous(child_competitor, child_free, "GALERKIN_CHILD_COMPETITOR_CONSTRAINT")

    parent_normal = _check_normal(
        checked.parent_geometry.stiffness, parent_solution, functional.parent["total"], parent_free,
        "GALERKIN_PARENT_SOLUTION_RESIDUAL", budget,
    )
    child_normal = _check_normal(
        checked.child_geometry.stiffness, child_solution, functional.child["total"], child_free,
        "GALERKIN_CHILD_SOLUTION_RESIDUAL", budget,
    )
    solution_correspondence = _check_correspondence(
        child_solution, _prolong(parent_solution, prolongation, budget),
        "GALERKIN_SOLUTION_CORRESPONDENCE", budget,
    )
    # Parent and child targets/competitors are independent. Prolonging a parent
    # target would not generally satisfy the richer child space's normal equations.

    # A(target-u)_i=0 on every free row is the discrete energy-projection
    # certificate. Since Ku=f on those rows, compare A target directly with f.
    parent_orthogonality = _check_normal(
        checked.parent_geometry.stiffness, parent_target, functional.parent["total"], parent_free,
        "GALERKIN_PARENT_TARGET_ORTHOGONALITY", budget,
    )
    child_orthogonality = _check_normal(
        checked.child_geometry.stiffness, child_target, functional.child["total"], child_free,
        "GALERKIN_CHILD_TARGET_ORTHOGONALITY", budget,
    )
    parent_best = _best_approximation(
        checked.parent_geometry.stiffness, parent_target, parent_solution, parent_competitor,
        "GALERKIN_PARENT_PYTHAGOREAN_IDENTITY", budget,
    )
    child_best = _best_approximation(
        checked.child_geometry.stiffness, child_target, child_solution, child_competitor,
        "GALERKIN_CHILD_PYTHAGOREAN_IDENTITY", budget,
    )
    return {
        "status": "P1_GALERKIN_TRANSFER_VERIFIED",
        "profile": FEM_GALERKIN_TRANSFER_PROFILE,
        "dimension": checked.parent_geometry.dimension,
        "parent_free_vertices": [index for index, free in enumerate(parent_free) if free],
        "child_free_vertices": [index for index, free in enumerate(child_free) if free],
        "parent_solution": parent_normal,
        "child_solution": child_normal,
        "solution_correspondence": solution_correspondence,
        "parent_target_orthogonality": parent_orthogonality,
        "child_target_orthogonality": child_orthogonality,
        "parent_best_approximation": parent_best,
        "child_best_approximation": child_best,
        "best_approximation_semantics": "For each mesh, the checked free-row normal equations prove that the submitted solution is the energy-seminorm best approximation to the submitted target from the homogeneous P1 trial space. The submitted competitor additionally checks the exact Pythagorean identity; no continuum-target or asymptotic claim is made.",
        "native_replay_scope": "Existing P1, facet-trace, mesh-partition and variational mathematics support the construction. No public original-byte per-input Galerkin-transfer replay adapter is claimed.",
        "not_established": [
            "physical source-field quadrature or acquisition derivation of the submitted functionals",
            "best approximation to an unavailable continuum PDE solution",
            "approximation accuracy convergence rate or asymptotic refinement family",
            "physical domain adequacy or empirical validation",
            "public original-byte native Galerkin-transfer replay",
            "independent review production admission or measured capacity",
        ],
        "qualification_status": "NOT_QUALIFIED",
    }
