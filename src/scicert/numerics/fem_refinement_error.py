"""Exact two-level P1 refinement error and diameter-reduction certificates."""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations
from typing import Any

from ..core.budget import Budget
from ..core.errors import require
from .fem_functional_transfer import _verify_functional_transfer
from .fem_galerkin_transfer import (
    _best_approximation,
    _check_correspondence,
    _check_dirichlet,
    _check_homogeneous,
    _check_normal,
    _free_mask,
    _prolong,
    _vector,
)
from .fem_transfer import _energy
from .rational import format_q, rational


FEM_REFINEMENT_ERROR_FORMAT = "scicert-fem-refinement-error/0.1"
FEM_REFINEMENT_ERROR_PROFILE = "fem-refinement-error/v1"


def _fields(value: Any, names: set[str], code: str = "REFINEMENT_ERROR_FIELDS") -> dict[str, Any]:
    require(type(value) is dict and set(value) == names, code)
    return value


def _maximum_diameter_squared(document: dict[str, Any], points: tuple[tuple[Fraction, ...], ...],
                              budget: Budget) -> Fraction:
    maximum = Fraction(0)
    for indices in document["elements"]:
        for left, right in combinations(indices, 2):
            budget.tick()
            squared = budget.fraction(sum(
                (budget.fraction(points[left][axis] - points[right][axis]) ** 2
                 for axis in range(document["dimension"])),
                Fraction(0),
            ))
            maximum = max(maximum, squared)
    require(maximum > 0, "REFINEMENT_ERROR_DIAMETER")
    return maximum


def _error_energy(stiffness: Any, target: list[Fraction], solution: list[Fraction],
                  budget: Budget) -> Fraction:
    error = [budget.fraction(target[index] - solution[index]) for index in range(len(target))]
    value = _energy(stiffness, error, budget)
    require(value >= 0, "REFINEMENT_ERROR_ENERGY_SEMINORM")
    return value


def verify_fem_refinement_error(value: Any, *, budget: Budget | None = None) -> dict[str, Any]:
    """Verify two-level errors for nested or explicitly independent targets.

    A two-level error ratio and diameter ratio are exact observations, not an
    asymptotic convergence rate or a uniform refinement-family constant.
    """
    budget = budget or Budget()
    names = {
        "format", "functional_transfer", "parent_free_vertices", "child_free_vertices",
        "parent_solution", "child_solution", "parent_target", "child_target",
        "parent_competitor", "child_competitor", "maximum_child_error", "maximum_error_ratio",
    }
    if type(value) is dict and "target_relation" in value:
        names.add("target_relation")
    value = _fields(value, names)
    require(value["format"] == FEM_REFINEMENT_ERROR_FORMAT, "REFINEMENT_ERROR_FORMAT")
    target_relation = value.get("target_relation", "nested-p1-target/v1")
    require(target_relation in {"nested-p1-target/v1", "independent-level-targets/v1"},
            "REFINEMENT_ERROR_TARGET_RELATION")
    nested_target = target_relation == "nested-p1-target/v1"
    functional = _verify_functional_transfer(
        value["functional_transfer"], budget=budget, require_nested=nested_target,
    )
    checked = functional.checked
    prolongation = functional.prolongation
    parent_document = checked.document["parent"]
    child_document = checked.document["child"]

    parent_free = _free_mask(value["parent_free_vertices"], len(checked.parent_points),
                             "REFINEMENT_ERROR_PARENT_FREE")
    child_free = _free_mask(value["child_free_vertices"], len(checked.child_points),
                            "REFINEMENT_ERROR_CHILD_FREE")
    require(any(parent_free) and any(child_free), "REFINEMENT_ERROR_EMPTY_TRIAL_SPACE")
    _check_dirichlet(parent_document, parent_free, "REFINEMENT_ERROR_PARENT_DIRICHLET")
    _check_dirichlet(child_document, child_free, "REFINEMENT_ERROR_CHILD_DIRICHLET")
    expected_child_free = []
    for row in prolongation:
        require(row is not None, "REFINEMENT_ERROR_PROLONGATION")
        expected_child_free.append(any(parent_free[parent] for parent in row))
    require(child_free == expected_child_free, "REFINEMENT_ERROR_TRIAL_SPACE")

    parent_solution = _vector(value["parent_solution"], len(checked.parent_points),
                              "REFINEMENT_ERROR_PARENT_SOLUTION", budget)
    child_solution = _vector(value["child_solution"], len(checked.child_points),
                             "REFINEMENT_ERROR_CHILD_SOLUTION", budget)
    parent_target = _vector(value["parent_target"], len(checked.parent_points),
                            "REFINEMENT_ERROR_PARENT_TARGET", budget)
    child_target = _vector(value["child_target"], len(checked.child_points),
                           "REFINEMENT_ERROR_CHILD_TARGET", budget)
    parent_competitor = _vector(value["parent_competitor"], len(checked.parent_points),
                                "REFINEMENT_ERROR_PARENT_COMPETITOR", budget)
    child_competitor = _vector(value["child_competitor"], len(checked.child_points),
                               "REFINEMENT_ERROR_CHILD_COMPETITOR", budget)
    for solution, free, code in (
        (parent_solution, parent_free, "REFINEMENT_ERROR_PARENT_SOLUTION_CONSTRAINT"),
        (child_solution, child_free, "REFINEMENT_ERROR_CHILD_SOLUTION_CONSTRAINT"),
        (parent_competitor, parent_free, "REFINEMENT_ERROR_PARENT_COMPETITOR_CONSTRAINT"),
        (child_competitor, child_free, "REFINEMENT_ERROR_CHILD_COMPETITOR_CONSTRAINT"),
    ):
        _check_homogeneous(solution, free, code)

    parent_normal = _check_normal(
        checked.parent_geometry.stiffness, parent_solution, functional.parent["total"], parent_free,
        "REFINEMENT_ERROR_PARENT_SOLUTION_RESIDUAL", budget,
    )
    child_normal = _check_normal(
        checked.child_geometry.stiffness, child_solution, functional.child["total"], child_free,
        "REFINEMENT_ERROR_CHILD_SOLUTION_RESIDUAL", budget,
    )
    if nested_target:
        target_correspondence = _check_correspondence(
            child_target, _prolong(parent_target, prolongation, budget),
            "REFINEMENT_ERROR_TARGET_CORRESPONDENCE", budget,
        )
        target_correspondence["kind"] = target_relation
        target_correspondence["nested_identity_checked"] = True
    else:
        target_correspondence = {
            "kind": target_relation,
            "nested_identity_checked": False,
            "maximum_nodal_residual": None,
        }
    parent_orthogonality = _check_normal(
        checked.parent_geometry.stiffness, parent_target, functional.parent["total"], parent_free,
        "REFINEMENT_ERROR_PARENT_TARGET_ORTHOGONALITY", budget,
    )
    child_orthogonality = _check_normal(
        checked.child_geometry.stiffness, child_target, functional.child["total"], child_free,
        "REFINEMENT_ERROR_CHILD_TARGET_ORTHOGONALITY", budget,
    )
    parent_best = _best_approximation(
        checked.parent_geometry.stiffness, parent_target, parent_solution, parent_competitor,
        "REFINEMENT_ERROR_PARENT_PYTHAGOREAN", budget,
    )
    child_best = _best_approximation(
        checked.child_geometry.stiffness, child_target, child_solution, child_competitor,
        "REFINEMENT_ERROR_CHILD_PYTHAGOREAN", budget,
    )
    parent_error = _error_energy(checked.parent_geometry.stiffness, parent_target, parent_solution, budget)
    child_error = _error_energy(checked.child_geometry.stiffness, child_target, child_solution, budget)
    require(child_error <= parent_error, "REFINEMENT_ERROR_NOT_MONOTONE",
            "Nested best-approximation energy errors must not increase")

    upper = budget.fraction(rational(value["maximum_child_error"], budget.limits.input_integer_bits))
    require(upper >= 0 and child_error <= upper, "REFINEMENT_ERROR_CHILD_BOUND")
    raw_ratio = value["maximum_error_ratio"]
    require(raw_ratio is None or type(raw_ratio) is str, "REFINEMENT_ERROR_RATIO_TYPE")
    ratio_bound = None if raw_ratio is None else budget.fraction(rational(raw_ratio, budget.limits.input_integer_bits))
    require(ratio_bound is None or 0 <= ratio_bound <= 1, "REFINEMENT_ERROR_RATIO_RANGE")
    if parent_error == 0:
        require(child_error == 0 and ratio_bound is None, "REFINEMENT_ERROR_ZERO_PARENT")
        ratio = None
    else:
        ratio = budget.fraction(child_error / parent_error)
        require(ratio_bound is not None and ratio <= ratio_bound, "REFINEMENT_ERROR_RATIO_BOUND")

    parent_diameter = _maximum_diameter_squared(parent_document, checked.parent_points, budget)
    child_diameter = _maximum_diameter_squared(child_document, checked.child_points, budget)
    require(child_diameter <= parent_diameter, "REFINEMENT_ERROR_DIAMETER_INCREASE")
    diameter_ratio = budget.fraction(child_diameter / parent_diameter)
    return {
        "status": "P1_REFINEMENT_ERROR_VERIFIED",
        "profile": FEM_REFINEMENT_ERROR_PROFILE,
        "dimension": checked.parent_geometry.dimension,
        "parent_free_vertices": [index for index, free in enumerate(parent_free) if free],
        "child_free_vertices": [index for index, free in enumerate(child_free) if free],
        "parent_solution": parent_normal,
        "child_solution": child_normal,
        "target_correspondence": target_correspondence,
        "target_relation": target_relation,
        "nested_functional_transfer_checked": nested_target,
        "parent_target_orthogonality": parent_orthogonality,
        "child_target_orthogonality": child_orthogonality,
        "parent_best_approximation": parent_best,
        "child_best_approximation": child_best,
        "error": {
            "metric": "squared stiffness energy seminorm",
            "parent": format_q(parent_error),
            "child": format_q(child_error),
            "decrease": format_q(budget.fraction(parent_error - child_error)),
            "ratio": None if ratio is None else format_q(ratio),
            "maximum_child_error": format_q(upper),
            "maximum_error_ratio": None if ratio_bound is None else format_q(ratio_bound),
            "monotone": True,
        },
        "diameter": {
            "metric": "maximum element diameter squared",
            "parent": format_q(parent_diameter),
            "child": format_q(child_diameter),
            "ratio": format_q(diameter_ratio),
        },
        "scope": ("Exact two-level error and diameter observations for one common nested discrete target and its Galerkin projections. Solutions are independent and need not coincide under prolongation." if nested_target else
                  "Exact two-level error and diameter observations for explicitly independent level targets and their per-level Galerkin projections. Cross-level target and functional identities are not checked or inferred; a common continuum identity requires a separate certificate."),
        "not_established": [
            "an asymptotic convergence rate or uniform refinement-family constant",
            "physical interpretation of the submitted target as a continuum PDE solution",
            "physical source-field quadrature or acquisition derivation of the submitted functionals",
            "physical domain adequacy or empirical validation",
            "public original-byte native refinement-error replay",
            "independent review production admission or measured capacity",
        ],
        "qualification_status": "NOT_QUALIFIED",
    }
