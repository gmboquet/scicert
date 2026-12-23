"""Finite chained P1 refinement-family uniform error and diameter bounds."""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations
from math import factorial
from typing import Any

from ..core.budget import Budget
from ..core.errors import require
from .fem_certificates import _determinant, _inverse, _material
from .fem_refinement_error import verify_fem_refinement_error
from .rational import format_q, rational


FEM_REFINEMENT_FAMILY_FORMAT = "scicert-fem-refinement-family/0.1"
FEM_REFINEMENT_FAMILY_PROFILE = "fem-refinement-family/v1"
_MAX_STEPS = 16
_MAX_POLYNOMIAL_DEGREE = 8


def _fields(value: Any, names: set[str], code: str = "REFINEMENT_FAMILY_FIELDS") -> dict[str, Any]:
    require(type(value) is dict and set(value) == names, code)
    return value


def _ratio(value: Any, code: str, budget: Budget, *, contraction: bool = False) -> Fraction:
    require(type(value) is str, code)
    result = budget.fraction(rational(value, budget.limits.input_integer_bits))
    require(0 <= result <= 1 and (not contraction or 0 < result < 1), code)
    return result


def _level_state(step: dict[str, Any], side: str) -> dict[str, Any]:
    functional = step["functional_transfer"]
    return {
        "mesh": functional["operator_transfer"]["refinement"][side],
        "element_loads": functional[f"{side}_element_loads"],
        "boundary_loads": functional[f"{side}_boundary_loads"],
        "free_vertices": step[f"{side}_free_vertices"],
        "solution": step[f"{side}_solution"],
        "target": step[f"{side}_target"],
        "competitor": step[f"{side}_competitor"],
    }


def _shape_maximum(mesh: dict[str, Any], points: list[tuple[Fraction, ...]],
                   budget: Budget) -> Fraction:
    """Compute exact max (h_K^d / |det J_K|)^2 over one mesh."""
    dimension = mesh["dimension"]
    maximum = Fraction(0)
    for indices in mesh["elements"]:
        budget.tick()
        vertices = [points[index] for index in indices]
        jacobian = [[budget.fraction(vertices[column + 1][row] - vertices[0][row])
                     for column in range(dimension)] for row in range(dimension)]
        determinant = budget.fraction(_determinant(jacobian))
        require(determinant > 0, "REFINEMENT_FAMILY_SHAPE_GEOMETRY")
        diameter_squared = max(
            budget.fraction(sum(
                (budget.fraction(vertices[left][axis] - vertices[right][axis]) ** 2
                 for axis in range(dimension)), Fraction(0),
            ))
            for left, right in combinations(range(dimension + 1), 2)
        )
        shape_squared = budget.fraction(
            budget.fraction(diameter_squared ** dimension) / budget.fraction(determinant ** 2),
        )
        maximum = max(maximum, shape_squared)
    return maximum


def _continuum_points(record: Any, states: list[dict[str, Any]], budget: Budget,
                      fields: set[str]) -> tuple[int, Fraction, list[Fraction], Fraction]:
    record = _fields(record, fields, "REFINEMENT_FAMILY_CONTINUUM_FIELDS")
    dimension = states[0]["mesh"]["dimension"]
    require(type(record["gradient"]) is list and len(record["gradient"]) == dimension,
            "REFINEMENT_FAMILY_CONTINUUM_GRADIENT")
    offset = budget.fraction(rational(record["offset"], budget.limits.input_integer_bits))
    gradient = [budget.fraction(rational(entry, budget.limits.input_integer_bits))
                for entry in record["gradient"]]
    shape_bound = budget.fraction(rational(
        record["maximum_shape_ratio"], budget.limits.input_integer_bits,
    ))
    require(shape_bound > 0, "REFINEMENT_FAMILY_SHAPE_RATIO")
    return dimension, offset, gradient, shape_bound


def _check_shape_bound(shape_bound: Fraction, level_maximum: Fraction, budget: Budget) -> None:
    require(level_maximum <= budget.fraction(shape_bound ** 2),
            "REFINEMENT_FAMILY_SHAPE_REGULARITY")


def _verify_affine_continuum(record: Any, states: list[dict[str, Any]],
                             budget: Budget) -> tuple[dict[str, Any], list[Fraction]]:
    """Check one global affine target and exact squared simplex shape ratios."""
    require(type(record) is dict and record.get("kind") == "global-affine/v1",
            "REFINEMENT_FAMILY_CONTINUUM_KIND")
    dimension, offset, gradient, shape_bound = _continuum_points(
        record, states, budget, {"kind", "offset", "gradient", "maximum_shape_ratio"},
    )
    maximum_squared = Fraction(0)
    level_maxima = []
    for state in states:
        mesh = state["mesh"]
        require(mesh["dimension"] == dimension, "REFINEMENT_FAMILY_CONTINUUM_DIMENSION")
        points = [tuple(budget.fraction(rational(entry, budget.limits.input_integer_bits))
                        for entry in vertex) for vertex in mesh["vertices"]]
        require(type(state["target"]) is list and len(state["target"]) == len(points),
                "REFINEMENT_FAMILY_CONTINUUM_TARGET")
        for point, raw_target in zip(points, state["target"]):
            budget.tick()
            expected = budget.fraction(offset + sum(
                (budget.fraction(gradient[axis] * point[axis]) for axis in range(dimension)),
                Fraction(0),
            ))
            actual = budget.fraction(rational(raw_target, budget.limits.input_integer_bits))
            require(actual == expected, "REFINEMENT_FAMILY_CONTINUUM_TARGET")
        level_maximum = _shape_maximum(mesh, points, budget)
        _check_shape_bound(shape_bound, level_maximum, budget)
        maximum_squared = max(maximum_squared, level_maximum)
        level_maxima.append(level_maximum)

    return {
        "kind": "global-affine/v1",
        "offset": format_q(offset),
        "gradient": [format_q(entry) for entry in gradient],
        "target_identity_checked_every_vertex": True,
        "continuum_energy_metric": "cellwise-constant-diffusion-weighted H1 seminorm squared",
        "discrete_energy_equals_continuum_energy": True,
        "energy_equivalence_basis": "The target, P1 solution and their difference are affine on every simplex, so assembled exact stiffness energy equals the continuum integral without quadrature error.",
        "continuum_error_envelope_uses_discrete_identity": True,
        "shape_measure": "h_K^d / |det J_K|; squared ratios are reported, and |det J_K| = d! |K|",
        "maximum_shape_ratio": format_q(shape_bound),
        "maximum_shape_ratio_squared": format_q(maximum_squared),
        "every_element_shape_checked": True,
        "general_nonaffine_target_established": False,
        "continuum_pde_solution_or_physical_adequacy_established": False,
    }, level_maxima


def _constant_material(value: Any, dimension: int, budget: Budget):
    """Exclude affine materials from nonaffine-error continuum integration.

    P1 assembly may exactly use an affine coefficient's cell average because
    both basis gradients are constant. The quadratic/cubic/polynomial error
    gradients below are not constant, so that average is not their energy
    integrand. No variable-coefficient moment theorem is claimed here.
    """
    material = _material(value, dimension, budget)
    require(not material.is_affine, "REFINEMENT_FAMILY_AFFINE_MATERIAL_UNSUPPORTED",
            "Nonaffine continuum errors require cellwise constant diffusion")
    return material


def _reference_affine_energy(coefficients: list[list[Fraction]],
                             tensor: tuple[tuple[Fraction, ...], ...],
                             budget: Budget) -> Fraction:
    """Integrate sum A_ij e_i e_j exactly for affine e on a reference simplex."""
    dimension = len(coefficients)
    total = Fraction(0)
    for i in range(dimension):
        for j in range(dimension):
            for left_index, left in enumerate(coefficients[i]):
                for right_index, right in enumerate(coefficients[j]):
                    if left_index == 0 and right_index == 0:
                        moment = Fraction(1, factorial(dimension))
                    elif left_index == 0 or right_index == 0:
                        moment = Fraction(1, factorial(dimension + 1))
                    else:
                        moment = Fraction(
                            2 if left_index == right_index else 1, factorial(dimension + 2),
                        )
                    product = budget.fraction(tensor[i][j] * left)
                    product = budget.fraction(product * right)
                    total = budget.fraction(total + budget.fraction(product * moment))
    require(total >= 0, "REFINEMENT_FAMILY_CONTINUUM_ENERGY_NEGATIVE")
    return total


def _reference_quadratic_energy(affine: list[list[Fraction]],
                                quadratic: list[list[list[Fraction]]],
                                tensor: tuple[tuple[Fraction, ...], ...],
                                budget: Budget) -> Fraction:
    """Integrate a diffusion-weighted quadratic-vector energy exactly."""
    dimension = len(affine)
    component_terms = []
    for i in range(dimension):
        terms = [(affine[i][0], ())]
        terms.extend((affine[i][axis + 1], (axis,)) for axis in range(dimension))
        terms.extend(
            (quadratic[i][left][right], (left, right))
            for left in range(dimension) for right in range(dimension)
        )
        component_terms.append(terms)

    total = Fraction(0)
    for i in range(dimension):
        for j in range(dimension):
            for left, left_indices in component_terms[i]:
                for right, right_indices in component_terms[j]:
                    indices = left_indices + right_indices
                    numerator = 1
                    for axis in range(dimension):
                        numerator *= factorial(indices.count(axis))
                    moment = Fraction(numerator, factorial(dimension + len(indices)))
                    product = budget.fraction(tensor[i][j] * left)
                    product = budget.fraction(product * right)
                    total = budget.fraction(total + budget.fraction(product * moment))
    require(total >= 0, "REFINEMENT_FAMILY_CONTINUUM_ENERGY_NEGATIVE")
    return total


def _verify_low_degree_continuum(
    record: Any, states: list[dict[str, Any]], budget: Budget,
) -> tuple[
    dict[str, Any], list[Fraction], list[Fraction], Fraction | None,
    list[Fraction], list[Fraction | None],
]:
    """Exactly integrate quadratic or cubic errors and independent envelopes."""
    kind = record.get("kind") if type(record) is dict else None
    require(kind in {"global-quadratic/v1", "global-cubic/v1"},
            "REFINEMENT_FAMILY_CONTINUUM_KIND")
    is_cubic = kind == "global-cubic/v1"
    fields = {"kind", "offset", "gradient", "hessian", "maximum_shape_ratio"}
    if is_cubic:
        fields.add("cubic_tensor")
    if "maximum_continuum_error_ratio" in record:
        fields.add("maximum_continuum_error_ratio")
    dimension, offset, gradient, shape_bound = _continuum_points(
        record, states, budget, fields,
    )
    continuum_error_bound = None
    if "maximum_continuum_error_ratio" in record:
        continuum_error_bound = _ratio(
            record["maximum_continuum_error_ratio"],
            "REFINEMENT_FAMILY_CONTINUUM_ERROR_RATIO", budget,
        )
    raw_hessian = record["hessian"]
    require(type(raw_hessian) is list and len(raw_hessian) == dimension and
            all(type(row) is list and len(row) == dimension for row in raw_hessian),
            "REFINEMENT_FAMILY_CONTINUUM_HESSIAN")
    hessian = [[budget.fraction(rational(entry, budget.limits.input_integer_bits))
                for entry in row] for row in raw_hessian]
    require(all(hessian[i][j] == hessian[j][i]
                for i in range(dimension) for j in range(dimension)),
            "REFINEMENT_FAMILY_CONTINUUM_HESSIAN_SYMMETRY")
    cubic_tensor = None
    if is_cubic:
        raw_cubic = record["cubic_tensor"]
        require(type(raw_cubic) is list and len(raw_cubic) == dimension and
                all(type(matrix) is list and len(matrix) == dimension and
                    all(type(row) is list and len(row) == dimension for row in matrix)
                    for matrix in raw_cubic),
                "REFINEMENT_FAMILY_CONTINUUM_CUBIC_TENSOR")
        cubic_tensor = [
            [[budget.fraction(rational(entry, budget.limits.input_integer_bits))
              for entry in row] for row in matrix] for matrix in raw_cubic
        ]
        require(all(
            cubic_tensor[i][j][k] == cubic_tensor[i][k][j] == cubic_tensor[j][i][k]
            == cubic_tensor[j][k][i] == cubic_tensor[k][i][j] == cubic_tensor[k][j][i]
            for i in range(dimension) for j in range(dimension) for k in range(dimension)
        ), "REFINEMENT_FAMILY_CONTINUUM_CUBIC_SYMMETRY")

    maximum_squared = Fraction(0)
    level_maxima = []
    level_errors = []
    for state in states:
        mesh = state["mesh"]
        require(mesh["dimension"] == dimension, "REFINEMENT_FAMILY_CONTINUUM_DIMENSION")
        points = [tuple(budget.fraction(rational(entry, budget.limits.input_integer_bits))
                        for entry in vertex) for vertex in mesh["vertices"]]
        solution = [budget.fraction(rational(entry, budget.limits.input_integer_bits))
                    for entry in state["solution"]]
        require(type(state["target"]) is list and len(state["target"]) == len(points) and
                len(solution) == len(points), "REFINEMENT_FAMILY_CONTINUUM_TARGET")
        for point, raw_target in zip(points, state["target"]):
            budget.tick()
            quadratic_value = sum(
                (budget.fraction(hessian[i][j] * point[i]) * point[j]
                 for i in range(dimension) for j in range(dimension)), Fraction(0),
            )
            expected = budget.fraction(offset + sum(
                (budget.fraction(gradient[axis] * point[axis]) for axis in range(dimension)),
                budget.fraction(quadratic_value / 2),
            ))
            if is_cubic:
                cubic_value = sum(
                    (budget.fraction(
                        budget.fraction(cubic_tensor[i][j][k] * point[i]) * point[j],
                    ) * point[k]
                     for i in range(dimension) for j in range(dimension)
                     for k in range(dimension)), Fraction(0),
                )
                expected = budget.fraction(expected + budget.fraction(cubic_value / 6))
            actual = budget.fraction(rational(raw_target, budget.limits.input_integer_bits))
            require(actual == expected, "REFINEMENT_FAMILY_CONTINUUM_TARGET")

        level_error = Fraction(0)
        for element_index, indices in enumerate(mesh["elements"]):
            budget.tick()
            vertices = [points[index] for index in indices]
            jacobian = [[budget.fraction(vertices[column + 1][row] - vertices[0][row])
                         for column in range(dimension)] for row in range(dimension)]
            determinant = budget.fraction(_determinant(jacobian))
            require(determinant > 0, "REFINEMENT_FAMILY_CONTINUUM_GEOMETRY")
            inverse = _inverse(jacobian)
            reference_solution = [budget.fraction(solution[indices[k + 1]] - solution[indices[0]])
                                  for k in range(dimension)]
            solution_gradient = [
                sum((budget.fraction(inverse[k][i] * reference_solution[k])
                     for k in range(dimension)), Fraction(0))
                for i in range(dimension)
            ]
            error_coefficients = []
            quadratic_coefficients = []
            for i in range(dimension):
                constant = budget.fraction(gradient[i] + sum(
                    (budget.fraction(hessian[i][k] * vertices[0][k])
                     for k in range(dimension)), Fraction(0),
                ))
                if is_cubic:
                    cubic_constant = sum(
                        (budget.fraction(
                            budget.fraction(cubic_tensor[i][j][k] * vertices[0][j]),
                        ) * vertices[0][k]
                         for j in range(dimension) for k in range(dimension)), Fraction(0),
                    )
                    constant = budget.fraction(constant + budget.fraction(cubic_constant / 2))
                constant = budget.fraction(constant - solution_gradient[i])
                linear = [sum(
                    (budget.fraction(hessian[i][j] * jacobian[j][k])
                     for j in range(dimension)), Fraction(0),
                ) for k in range(dimension)]
                if is_cubic:
                    linear = [budget.fraction(linear[axis] + sum(
                        (budget.fraction(
                            budget.fraction(cubic_tensor[i][j][k] * vertices[0][j]),
                        ) * jacobian[k][axis]
                         for j in range(dimension) for k in range(dimension)), Fraction(0),
                    )) for axis in range(dimension)]
                    quadratic_coefficients.append([
                        [budget.fraction(sum(
                            (budget.fraction(
                                budget.fraction(cubic_tensor[i][j][k] * jacobian[j][left]),
                            ) * jacobian[k][right]
                             for j in range(dimension) for k in range(dimension)), Fraction(0),
                        ) / 2) for right in range(dimension)]
                        for left in range(dimension)
                    ])
                error_coefficients.append([constant, *linear])
            material = _constant_material(mesh["diffusion"][element_index], dimension, budget)
            if is_cubic:
                reference_energy = _reference_quadratic_energy(
                    error_coefficients, quadratic_coefficients, material.tensor, budget,
                )
            else:
                reference_energy = _reference_affine_energy(
                    error_coefficients, material.tensor, budget,
                )
            level_error = budget.fraction(
                level_error + budget.fraction(determinant * reference_energy),
            )
        level_errors.append(level_error)
        level_maximum = _shape_maximum(mesh, points, budget)
        _check_shape_bound(shape_bound, level_maximum, budget)
        maximum_squared = max(maximum_squared, level_maximum)
        level_maxima.append(level_maximum)

    continuum_envelopes = []
    continuum_ratios = []
    if continuum_error_bound is not None:
        continuum_envelope = level_errors[0]
        for index, level_error in enumerate(level_errors):
            budget.tick()
            if index:
                parent_error = level_errors[index - 1]
                if parent_error > 0:
                    continuum_ratio = budget.fraction(level_error / parent_error)
                    require(continuum_ratio <= continuum_error_bound,
                            "REFINEMENT_FAMILY_CONTINUUM_ERROR_BOUND")
                else:
                    require(level_error == 0, "REFINEMENT_FAMILY_CONTINUUM_ERROR_BOUND")
                    continuum_ratio = None
                continuum_ratios.append(continuum_ratio)
                continuum_envelope = budget.fraction(continuum_envelope * continuum_error_bound)
            require(level_error <= continuum_envelope,
                    "REFINEMENT_FAMILY_CONTINUUM_ERROR_ENVELOPE")
            continuum_envelopes.append(continuum_envelope)

    report = {
        "kind": kind,
        "offset": format_q(offset),
        "gradient": [format_q(entry) for entry in gradient],
        "hessian": [[format_q(entry) for entry in row] for row in hessian],
        "target_identity_checked_every_vertex": True,
        "continuum_energy_metric": "cellwise-constant-diffusion-weighted H1 seminorm squared",
        "energy_evaluation_basis": (
            "The cubic target gradient and P1 solution gradient are quadratic and constant respectively on each simplex. Their difference is integrated exactly using reference-simplex moments through degree four and the checked cellwise diffusion tensor."
            if is_cubic else
            "The quadratic target gradient and P1 solution gradient are affine and constant respectively on each simplex. Their difference is integrated exactly using reference-simplex degree-two moments and the checked cellwise diffusion tensor."
        ),
        "reference_integrand_maximum_degree": 4 if is_cubic else 2,
        "exact_simplex_integration_every_element": True,
        "continuum_error_envelope_uses_discrete_identity": False,
        "maximum_continuum_error_ratio": (
            format_q(continuum_error_bound) if continuum_error_bound is not None else None
        ),
        "every_continuum_error_ratio_checked": continuum_error_bound is not None,
        "independent_continuum_error_envelope_checked": continuum_error_bound is not None,
        "shape_measure": "h_K^d / |det J_K|; squared ratios are reported, and |det J_K| = d! |K|",
        "maximum_shape_ratio": format_q(shape_bound),
        "maximum_shape_ratio_squared": format_q(maximum_squared),
        "every_element_shape_checked": True,
        "general_nonaffine_target_established": False,
        "continuum_pde_solution_or_physical_adequacy_established": False,
    }
    if is_cubic:
        report["cubic_tensor"] = [
            [[format_q(entry) for entry in row] for row in matrix] for matrix in cubic_tensor
        ]
        report["nonaffine_cubic_target_checked"] = any(
            entry != 0 for matrix in cubic_tensor for row in matrix for entry in row
        )
    else:
        report["nonaffine_quadratic_target_checked"] = any(
            entry != 0 for row in hessian for entry in row
        )
    return report, level_maxima, level_errors, continuum_error_bound, continuum_envelopes, continuum_ratios


def _polynomial_multiply(left: dict[tuple[int, ...], Fraction],
                         right: dict[tuple[int, ...], Fraction],
                         budget: Budget) -> dict[tuple[int, ...], Fraction]:
    if not left or not right:
        return {}
    dimension = len(next(iter(left)))
    result = {}
    for left_exponents, left_coefficient in left.items():
        for right_exponents, right_coefficient in right.items():
            exponents = tuple(
                left_exponents[axis] + right_exponents[axis] for axis in range(dimension)
            )
            product = budget.fraction(left_coefficient * right_coefficient)
            result[exponents] = budget.fraction(result.get(exponents, Fraction(0)) + product)
    return result


def _compose_polynomial(polynomial: dict[tuple[int, ...], Fraction],
                        coordinates: list[dict[tuple[int, ...], Fraction]],
                        budget: Budget) -> dict[tuple[int, ...], Fraction]:
    """Compose a sparse polynomial with affine reference-to-physical coordinates."""
    dimension = len(coordinates)
    zero = (0,) * dimension
    maximum_degree = max((sum(exponents) for exponents in polynomial), default=0)
    coordinate_powers = []
    for coordinate in coordinates:
        powers = [{zero: Fraction(1)}, coordinate]
        for _ in range(1, maximum_degree):
            powers.append(_polynomial_multiply(powers[-1], coordinate, budget))
        coordinate_powers.append(powers)

    result = {}
    for exponents, coefficient in polynomial.items():
        term = {zero: coefficient}
        for axis, degree in enumerate(exponents):
            if degree:
                term = _polynomial_multiply(term, coordinate_powers[axis][degree], budget)
        for term_exponents, term_coefficient in term.items():
            result[term_exponents] = budget.fraction(
                result.get(term_exponents, Fraction(0)) + term_coefficient,
            )
    return result


def _reference_polynomial_energy(polynomials: list[dict[tuple[int, ...], Fraction]],
                                 tensor: tuple[tuple[Fraction, ...], ...],
                                 budget: Budget) -> Fraction:
    """Integrate a diffusion-weighted sparse-polynomial vector energy exactly."""
    dimension = len(polynomials)
    total = Fraction(0)
    for i in range(dimension):
        for j in range(dimension):
            product = _polynomial_multiply(polynomials[i], polynomials[j], budget)
            for exponents, coefficient in product.items():
                numerator = 1
                for exponent in exponents:
                    numerator *= factorial(exponent)
                moment = Fraction(numerator, factorial(dimension + sum(exponents)))
                weighted = budget.fraction(tensor[i][j] * coefficient)
                total = budget.fraction(total + budget.fraction(weighted * moment))
    require(total >= 0, "REFINEMENT_FAMILY_CONTINUUM_ENERGY_NEGATIVE")
    return total


def _verify_polynomial_continuum(
    record: Any, states: list[dict[str, Any]], budget: Budget,
) -> tuple[
    dict[str, Any], list[Fraction], list[Fraction], Fraction | None,
    list[Fraction], list[Fraction | None],
]:
    """Verify a bounded sparse global polynomial and its exact continuum errors."""
    require(type(record) is dict and record.get("kind") == "global-polynomial/v1",
            "REFINEMENT_FAMILY_CONTINUUM_KIND")
    fields = {"kind", "coefficients", "maximum_shape_ratio"}
    if "maximum_continuum_error_ratio" in record:
        fields.add("maximum_continuum_error_ratio")
    record = _fields(record, fields, "REFINEMENT_FAMILY_CONTINUUM_FIELDS")
    dimension = states[0]["mesh"]["dimension"]
    shape_bound = budget.fraction(rational(
        record["maximum_shape_ratio"], budget.limits.input_integer_bits,
    ))
    require(shape_bound > 0, "REFINEMENT_FAMILY_SHAPE_RATIO")
    continuum_error_bound = None
    if "maximum_continuum_error_ratio" in record:
        continuum_error_bound = _ratio(
            record["maximum_continuum_error_ratio"],
            "REFINEMENT_FAMILY_CONTINUUM_ERROR_RATIO", budget,
        )

    raw_coefficients = record["coefficients"]
    require(type(raw_coefficients) is list and raw_coefficients,
            "REFINEMENT_FAMILY_POLYNOMIAL_TERMS")
    coefficients = {}
    for entry in raw_coefficients:
        budget.tick()
        require(type(entry) is dict and set(entry) == {"exponents", "coefficient"},
                "REFINEMENT_FAMILY_POLYNOMIAL_TERM_FIELDS")
        raw_exponents = entry["exponents"]
        require(type(raw_exponents) is list and len(raw_exponents) == dimension and
                all(type(exponent) is int and exponent >= 0 for exponent in raw_exponents),
                "REFINEMENT_FAMILY_POLYNOMIAL_EXPONENTS")
        exponents = tuple(raw_exponents)
        require(sum(exponents) <= _MAX_POLYNOMIAL_DEGREE,
                "REFINEMENT_FAMILY_POLYNOMIAL_DEGREE")
        require(exponents not in coefficients, "REFINEMENT_FAMILY_POLYNOMIAL_DUPLICATE")
        coefficient = budget.fraction(rational(
            entry["coefficient"], budget.limits.input_integer_bits,
        ))
        require(coefficient != 0, "REFINEMENT_FAMILY_POLYNOMIAL_COEFFICIENT")
        coefficients[exponents] = coefficient
    degree = max(sum(exponents) for exponents in coefficients)
    zero = (0,) * dimension
    gradient = [{} for _ in range(dimension)]
    for exponents, coefficient in coefficients.items():
        for axis in range(dimension):
            if exponents[axis]:
                derivative_exponents = list(exponents)
                derivative_exponents[axis] -= 1
                derivative_exponents = tuple(derivative_exponents)
                derivative_coefficient = budget.fraction(coefficient * exponents[axis])
                gradient[axis][derivative_exponents] = budget.fraction(
                    gradient[axis].get(derivative_exponents, Fraction(0)) + derivative_coefficient,
                )

    maximum_squared = Fraction(0)
    level_maxima = []
    level_errors = []
    for state in states:
        mesh = state["mesh"]
        require(mesh["dimension"] == dimension, "REFINEMENT_FAMILY_CONTINUUM_DIMENSION")
        points = [tuple(budget.fraction(rational(entry, budget.limits.input_integer_bits))
                        for entry in vertex) for vertex in mesh["vertices"]]
        solution = [budget.fraction(rational(entry, budget.limits.input_integer_bits))
                    for entry in state["solution"]]
        require(type(state["target"]) is list and len(state["target"]) == len(points) and
                len(solution) == len(points), "REFINEMENT_FAMILY_CONTINUUM_TARGET")
        for point, raw_target in zip(points, state["target"]):
            budget.tick()
            expected = Fraction(0)
            for exponents, coefficient in coefficients.items():
                term = coefficient
                for axis, exponent in enumerate(exponents):
                    term = budget.fraction(term * budget.fraction(point[axis] ** exponent))
                expected = budget.fraction(expected + term)
            actual = budget.fraction(rational(raw_target, budget.limits.input_integer_bits))
            require(actual == expected, "REFINEMENT_FAMILY_CONTINUUM_TARGET")

        level_error = Fraction(0)
        for element_index, indices in enumerate(mesh["elements"]):
            budget.tick()
            vertices = [points[index] for index in indices]
            jacobian = [[budget.fraction(vertices[column + 1][row] - vertices[0][row])
                         for column in range(dimension)] for row in range(dimension)]
            determinant = budget.fraction(_determinant(jacobian))
            require(determinant > 0, "REFINEMENT_FAMILY_CONTINUUM_GEOMETRY")
            inverse = _inverse(jacobian)
            reference_solution = [budget.fraction(solution[indices[k + 1]] - solution[indices[0]])
                                  for k in range(dimension)]
            solution_gradient = [
                sum((budget.fraction(inverse[k][i] * reference_solution[k])
                     for k in range(dimension)), Fraction(0))
                for i in range(dimension)
            ]
            coordinates = []
            for axis in range(dimension):
                coordinate = {zero: vertices[0][axis]}
                for reference_axis in range(dimension):
                    unit = [0] * dimension
                    unit[reference_axis] = 1
                    coordinate[tuple(unit)] = jacobian[axis][reference_axis]
                coordinates.append(coordinate)
            error_polynomials = []
            for axis in range(dimension):
                physical_error = dict(gradient[axis])
                physical_error[zero] = budget.fraction(
                    physical_error.get(zero, Fraction(0)) - solution_gradient[axis],
                )
                error_polynomials.append(_compose_polynomial(physical_error, coordinates, budget))
            material = _constant_material(mesh["diffusion"][element_index], dimension, budget)
            reference_energy = _reference_polynomial_energy(
                error_polynomials, material.tensor, budget,
            )
            level_error = budget.fraction(
                level_error + budget.fraction(determinant * reference_energy),
            )
        level_errors.append(level_error)
        level_maximum = _shape_maximum(mesh, points, budget)
        _check_shape_bound(shape_bound, level_maximum, budget)
        maximum_squared = max(maximum_squared, level_maximum)
        level_maxima.append(level_maximum)

    continuum_envelopes = []
    continuum_ratios = []
    if continuum_error_bound is not None:
        continuum_envelope = level_errors[0]
        for index, level_error in enumerate(level_errors):
            budget.tick()
            if index:
                parent_error = level_errors[index - 1]
                if parent_error > 0:
                    continuum_ratio = budget.fraction(level_error / parent_error)
                    require(continuum_ratio <= continuum_error_bound,
                            "REFINEMENT_FAMILY_CONTINUUM_ERROR_BOUND")
                else:
                    require(level_error == 0, "REFINEMENT_FAMILY_CONTINUUM_ERROR_BOUND")
                    continuum_ratio = None
                continuum_ratios.append(continuum_ratio)
                continuum_envelope = budget.fraction(continuum_envelope * continuum_error_bound)
            require(level_error <= continuum_envelope,
                    "REFINEMENT_FAMILY_CONTINUUM_ERROR_ENVELOPE")
            continuum_envelopes.append(continuum_envelope)

    return {
        "kind": "global-polynomial/v1",
        "coefficients": [
            {"exponents": list(exponents), "coefficient": format_q(coefficients[exponents])}
            for exponents in sorted(coefficients)
        ],
        "polynomial_degree": degree,
        "polynomial_term_count": len(coefficients),
        "nonaffine_polynomial_target_checked": degree > 1,
        "target_identity_checked_every_vertex": True,
        "continuum_energy_metric": "cellwise-constant-diffusion-weighted H1 seminorm squared",
        "energy_evaluation_basis": "The sparse polynomial is differentiated analytically. Each gradient component is composed exactly with every affine simplex map, the P1 solution gradient is subtracted, and the diffusion-weighted energy is integrated using exact multinomial reference-simplex moments.",
        "reference_integrand_maximum_degree": 2 * max(degree - 1, 0),
        "exact_simplex_integration_every_element": True,
        "continuum_error_envelope_uses_discrete_identity": False,
        "maximum_continuum_error_ratio": (
            format_q(continuum_error_bound) if continuum_error_bound is not None else None
        ),
        "every_continuum_error_ratio_checked": continuum_error_bound is not None,
        "independent_continuum_error_envelope_checked": continuum_error_bound is not None,
        "shape_measure": "h_K^d / |det J_K|; squared ratios are reported, and |det J_K| = d! |K|",
        "maximum_shape_ratio": format_q(shape_bound),
        "maximum_shape_ratio_squared": format_q(maximum_squared),
        "every_element_shape_checked": True,
        "general_nonaffine_target_established": False,
        "continuum_pde_solution_or_physical_adequacy_established": False,
    }, level_maxima, level_errors, continuum_error_bound, continuum_envelopes, continuum_ratios


def _verify_continuum(record: Any, states: list[dict[str, Any]],
                      discrete_errors: list[Fraction], budget: Budget,
                      ) -> tuple[
                          dict[str, Any], list[Fraction], list[Fraction], bool,
                          Fraction | None, list[Fraction], list[Fraction | None],
                      ]:
    if type(record) is dict and record.get("kind") in {
        "global-quadratic/v1", "global-cubic/v1", "global-polynomial/v1",
    }:
        if record["kind"] == "global-polynomial/v1":
            report, shape_maxima, errors, bound, envelopes, ratios = _verify_polynomial_continuum(
                record, states, budget,
            )
        else:
            report, shape_maxima, errors, bound, envelopes, ratios = _verify_low_degree_continuum(
                record, states, budget,
            )
        report["discrete_energy_equals_continuum_energy"] = errors == discrete_errors
        return report, shape_maxima, errors, False, bound, envelopes, ratios
    report, shape_maxima = _verify_affine_continuum(record, states, budget)
    return report, shape_maxima, discrete_errors, True, None, [], []


def verify_fem_refinement_family(value: Any, *, budget: Budget | None = None) -> dict[str, Any]:
    """Verify finite P1 refinement bounds and optional exact continuum errors."""
    budget = budget or Budget()
    names = {"format", "steps", "maximum_error_ratio", "maximum_diameter_ratio"}
    if type(value) is dict and "continuum_target" in value:
        names.add("continuum_target")
    value = _fields(value, names)
    require(value["format"] == FEM_REFINEMENT_FAMILY_FORMAT, "REFINEMENT_FAMILY_FORMAT")
    require(type(value["steps"]) is list and 2 <= len(value["steps"]) <= _MAX_STEPS,
            "REFINEMENT_FAMILY_STEPS")
    error_bound = _ratio(value["maximum_error_ratio"], "REFINEMENT_FAMILY_ERROR_RATIO", budget)
    diameter_bound = _ratio(
        value["maximum_diameter_ratio"], "REFINEMENT_FAMILY_DIAMETER_RATIO", budget, contraction=True,
    )

    outcomes = []
    for step in value["steps"]:
        budget.tick()
        require(type(step) is dict and step.get("format") == "scicert-fem-refinement-error/0.1",
                "REFINEMENT_FAMILY_STEP_FORMAT")
        outcome = verify_fem_refinement_error(step, budget=budget)
        require(outcome["error"]["ratio"] is not None, "REFINEMENT_FAMILY_ZERO_ERROR")
        error_ratio = budget.fraction(rational(outcome["error"]["ratio"], budget.limits.input_integer_bits))
        diameter_ratio = budget.fraction(rational(outcome["diameter"]["ratio"], budget.limits.input_integer_bits))
        require(error_ratio <= error_bound, "REFINEMENT_FAMILY_ERROR_BOUND")
        require(diameter_ratio <= diameter_bound, "REFINEMENT_FAMILY_DIAMETER_BOUND")
        outcomes.append(outcome)

    for index, (left, right) in enumerate(zip(value["steps"], value["steps"][1:])):
        budget.tick()
        require(_level_state(left, "child") == _level_state(right, "parent"),
                "REFINEMENT_FAMILY_CHAIN",
                f"Level state mismatch between steps {index} and {index + 1}")

    levels = [{
        "level": 0,
        "squared_energy_error": outcomes[0]["error"]["parent"],
        "maximum_diameter_squared": outcomes[0]["diameter"]["parent"],
    }]
    steps = []
    for index, outcome in enumerate(outcomes):
        levels.append({
            "level": index + 1,
            "squared_energy_error": outcome["error"]["child"],
            "maximum_diameter_squared": outcome["diameter"]["child"],
        })
        steps.append({
            "step": index,
            "error_ratio": outcome["error"]["ratio"],
            "diameter_squared_ratio": outcome["diameter"]["ratio"],
            "error_decrease": outcome["error"]["decrease"],
            "target_correspondence_residual": outcome["target_correspondence"]["maximum_nodal_residual"],
        })

    continuum = None
    continuum_uses_discrete_identity = False
    continuum_error_bound = None
    continuum_envelopes = []
    continuum_ratios = []
    if "continuum_target" in value:
        states = [_level_state(value["steps"][0], "parent")] + [
            _level_state(step, "child") for step in value["steps"]
        ]
        discrete_errors = [budget.fraction(rational(
            level["squared_energy_error"], budget.limits.input_integer_bits,
        )) for level in levels]
        (
            continuum, shape_maxima, continuum_errors, continuum_uses_discrete_identity,
            continuum_error_bound, continuum_envelopes, continuum_ratios,
        ) = _verify_continuum(value["continuum_target"], states, discrete_errors, budget)
        for level, shape_maximum, continuum_error in zip(
            levels, shape_maxima, continuum_errors, strict=True,
        ):
            level["simplex_shape_ratio_squared"] = format_q(shape_maximum)
            level["continuum_squared_energy_error"] = format_q(continuum_error)
        if continuum_error_bound is not None:
            for level, continuum_envelope in zip(levels, continuum_envelopes, strict=True):
                level["geometric_continuum_error_upper"] = format_q(continuum_envelope)
            for step, continuum_ratio in zip(steps, continuum_ratios, strict=True):
                step["continuum_error_ratio"] = (
                    format_q(continuum_ratio) if continuum_ratio is not None else None
                )

    error_envelope = budget.fraction(rational(
        levels[0]["squared_energy_error"], budget.limits.input_integer_bits,
    ))
    diameter_envelope = budget.fraction(rational(
        levels[0]["maximum_diameter_squared"], budget.limits.input_integer_bits,
    ))
    for index, level in enumerate(levels):
        budget.tick()
        if index:
            error_envelope = budget.fraction(error_envelope * error_bound)
            diameter_envelope = budget.fraction(diameter_envelope * diameter_bound)
        actual_error = budget.fraction(rational(
            level["squared_energy_error"], budget.limits.input_integer_bits,
        ))
        actual_diameter = budget.fraction(rational(
            level["maximum_diameter_squared"], budget.limits.input_integer_bits,
        ))
        require(actual_error <= error_envelope, "REFINEMENT_FAMILY_ERROR_ENVELOPE")
        require(actual_diameter <= diameter_envelope, "REFINEMENT_FAMILY_DIAMETER_ENVELOPE")
        level["geometric_error_upper"] = format_q(error_envelope)
        level["geometric_diameter_squared_upper"] = format_q(diameter_envelope)

    strict_error_contraction = error_bound < 1
    continuum_envelope_basis = None
    strict_continuum_error_contraction = False
    if continuum_uses_discrete_identity:
        continuum_envelope_basis = "discrete-affine-energy-identity"
        strict_continuum_error_contraction = strict_error_contraction
    elif continuum_error_bound is not None:
        continuum_envelope_basis = "independent-exact-continuum-ratios"
        strict_continuum_error_contraction = continuum_error_bound < 1
    return {
        "status": "P1_FINITE_REFINEMENT_FAMILY_VERIFIED",
        "profile": FEM_REFINEMENT_FAMILY_PROFILE,
        "level_count": len(outcomes) + 1,
        "step_count": len(outcomes),
        "levels": levels,
        "steps": steps,
        "continuum_target": continuum,
        "uniform_bounds": {
            "maximum_error_ratio": format_q(error_bound),
            "maximum_diameter_squared_ratio": format_q(diameter_bound),
            "every_error_ratio_checked": True,
            "every_diameter_ratio_checked": True,
            "strict_diameter_contraction_every_step": True,
            "adjacent_level_state_identity_checked": True,
        },
        "conditional_asymptotic": {
            "theorem": "SciCert.FEM.RefinementConvergence.geometric_envelope_tendsto_zero",
            "strict_error_contraction": strict_error_contraction,
            "error_envelope_limit": "0/1" if strict_error_contraction else None,
            "strict_continuum_error_contraction": strict_continuum_error_contraction,
            "continuum_envelope_basis": continuum_envelope_basis,
            "continuum_error_envelope_limit": (
                "0/1" if strict_continuum_error_contraction else None
            ),
            "diameter_envelope_limit": "0/1",
            "hypothesis": "Every step of an infinite extension obeys the submitted uniform error, diameter and, when present, independent continuum-error ratios.",
            "submitted_levels_checked_against_geometric_envelopes": True,
            "future_steps_verified": False,
            "actual_infinite_family_verified": False,
        },
        "scope": "Uniform exact bounds and geometric envelopes for this finite chain. Optional global affine, quadratic, cubic and sparse polynomial targets through degree eight have exact continuum H1 energy errors on the checked levels, and every simplex shape ratio is checked. An affine target's continuum error shares the discrete stiffness envelope. A nonaffine target may instead supply an independent continuum-error ratio, which is checked against exact adjacent-level errors and generates its own geometric envelope; it never inherits the discrete envelope. Every zero envelope limit remains conditional on every future refinement satisfying its stated contraction bounds; no infinite mesh family is observed or verified.",
        "resource_profile": {
            "maximum_steps": _MAX_STEPS,
            "maximum_sparse_polynomial_degree": _MAX_POLYNOMIAL_DEGREE,
            "capacity_qualification": "NOT_ESTABLISHED",
        },
        "not_established": [
            "an infinite asymptotic family convergence rate or uniform constant beyond the submitted finite chain",
            "continuum energy errors for targets beyond the submitted global affine, global quadratic, global cubic or bounded sparse global polynomial representation",
            "a nonaffine continuum-error geometric envelope or asymptotic rate inferred from discrete interpolation-error ratios",
            "physical interpretation of the submitted target as a continuum PDE solution",
            "physical source-field quadrature or acquisition derivation of the submitted functionals",
            "physical domain adequacy or empirical validation",
            "public original-byte native refinement-family replay",
            "independent review production admission or measured capacity",
        ],
        "qualification_status": "NOT_QUALIFIED",
    }
