"""Constant-free elastic continuum bounds from an external equilibrated stress."""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from ..core.budget import Budget
from ..core.errors import require
from .fem_certificates import _facet_conormal, _inverse, verify_geometry_and_assembly
from .rational import format_q, rational
from .thermoelastic_elasticity_certificates import _vector_dirichlet
from .thermoelastic_fem_certificates import _determinant, _fields


FORMAT = "scicert-equilibrated-stress-certificate/0.1"


def _affine_square(points, measure, constant, gradient, budget: Budget) -> Fraction:
    dimension = len(points[0])
    sums = [sum((point[a] for point in points), Fraction(0)) for a in range(dimension)]
    cross = 2 * constant * sum(gradient[a] * sums[a] for a in range(dimension)) / (dimension + 1)
    quadratic = Fraction(0)
    for a in range(dimension):
        for b in range(dimension):
            products = sum((point[a] * point[b] for point in points), Fraction(0))
            moment = products + sums[a] * sums[b]
            quadratic = budget.fraction(quadratic + gradient[a] * gradient[b] * moment)
    quadratic = budget.fraction(quadratic / ((dimension + 1) * (dimension + 2)))
    return budget.fraction(measure * (constant ** 2 + cross + quadratic))


@dataclass(frozen=True)
class EquilibratedStressResult:
    energy_error_squared: Fraction
    energy_error: Fraction
    elements: int
    interior_facets: int
    neumann_facets: int
    dirichlet_facets: int

    def as_dict(self) -> dict[str, Any]:
        return {
            "status": "CONTINUUM_BOUND_VERIFIED",
            "model": "equilibrated-stress-p1-elasticity/v1",
            "mechanical_continuum_energy_error_squared": format_q(self.energy_error_squared),
            "mechanical_continuum_energy_error": format_q(self.energy_error),
            "elements": self.elements,
            "interior_facets": self.interior_facets,
            "neumann_facets": self.neumann_facets,
            "dirichlet_facets": self.dirichlet_facets,
            "stress_equilibrium_verified": True,
            "traction_continuity_verified": True,
            "boundary_conditions_verified": True,
            "error_norm": "sqrt(integral 2*mu*sym(grad(error)):sym(grad(error))+lambda*div(error)^2)",
            "candidate_corrected": False,
            "algebraic_system_solved": False,
            "scope": "Elastic energy error with frozen cellwise constant body load, supplied P1 Dirichlet trace and homogeneous Neumann traction. Not a coupled-continuum bound.",
        }


def verify_equilibrated_stress(value: Any, *, budget: Budget | None = None) -> EquilibratedStressResult:
    """Verify symmetric affine stress and its compliance residual energy bound."""
    budget = budget or Budget()
    value = _fields(value, {"format", "mesh", "elasticity", "body_load", "candidate_nodal_displacement",
                            "dirichlet_values", "stress", "energy_error_bound"}, "EQUILIBRATED_STRESS_FIELDS")
    require(value["format"] == FORMAT, "EQUILIBRATED_STRESS_FORMAT")
    mesh = value["mesh"]
    geometry = verify_geometry_and_assembly(mesh, budget=budget)
    dimension, vertices = geometry.dimension, len(mesh["vertices"])
    elements = mesh["elements"]
    require(type(value["body_load"]) is list and len(value["body_load"]) == len(elements), "BODY_LOAD_IDENTITY")
    require(type(value["stress"]) is list and len(value["stress"]) == len(elements), "STRESS_IDENTITY")
    require(type(value["candidate_nodal_displacement"]) is list and
            len(value["candidate_nodal_displacement"]) == vertices, "CANDIDATE_IDENTITY")
    tagged = {vertex for record in mesh["boundaries"] if record["kind"] == "dirichlet/v1"
              for vertex in record["vertices"]}
    fixed = _vector_dirichlet(value["dirichlet_values"], tagged, vertices, dimension)
    candidate = []
    for record in value["candidate_nodal_displacement"]:
        require(type(record) is list and len(record) == dimension, "CANDIDATE_DIMENSION")
        candidate.append([rational(entry) for entry in record])
    require(all(candidate[vertex] == displacement for vertex, displacement in fixed.items()),
            "DIRICHLET_CANDIDATE")
    elasticity = _fields(value["elasticity"], {"lambda", "mu"}, "ELASTICITY_FIELDS")
    require(len(elasticity["lambda"]) == len(elements) and len(elasticity["mu"]) == len(elements),
            "ELASTICITY_MATERIAL_IDENTITY")
    lame_lambda = [rational(entry) for entry in elasticity["lambda"]]
    mu = [rational(entry) for entry in elasticity["mu"]]
    require(all(lam >= 0 for lam in lame_lambda) and all(shear > 0 for shear in mu), "ELASTICITY_COERCIVITY")

    coordinates = [[rational(entry) for entry in point] for point in mesh["vertices"]]
    boundary_kind = {tuple(sorted(record["vertices"])): record["kind"] for record in mesh["boundaries"]}
    facets: dict[tuple[int, ...], list[tuple[int, dict[int, tuple[Fraction, ...]]]]] = {}
    energy_squared = Fraction(0)
    for element_index, indices in enumerate(elements):
        budget.tick()
        body = value["body_load"][element_index]
        require(type(body) is list and len(body) == dimension, "BODY_LOAD_DIMENSION")
        body = [rational(entry) for entry in body]
        lam, shear = lame_lambda[element_index], mu[element_index]
        points = [coordinates[index] for index in indices]
        jacobian = [[points[column + 1][row] - points[0][row] for column in range(dimension)]
                    for row in range(dimension)]
        determinant = budget.fraction(_determinant(jacobian))
        measure = determinant / (2 if dimension == 2 else 6)
        inverse = _inverse(jacobian)
        gradients = [[-sum(inverse[row][column] for row in range(dimension)) for column in range(dimension)]]
        gradients += [list(row) for row in inverse]
        stress = _fields(value["stress"][element_index], {"offset", "gradient"}, "STRESS_FIELDS")
        offset, derivative = stress["offset"], stress["gradient"]
        require(type(offset) is list and len(offset) == dimension and
                all(type(row) is list and len(row) == dimension for row in offset), "STRESS_DIMENSION")
        require(type(derivative) is list and len(derivative) == dimension and
                all(type(row) is list and len(row) == dimension and
                    all(type(component) is list and len(component) == dimension for component in row)
                    for row in derivative), "STRESS_GRADIENT_DIMENSION")
        offset = [[rational(entry) for entry in row] for row in offset]
        derivative = [[[rational(entry) for entry in component] for component in row] for row in derivative]
        for i in range(dimension):
            for j in range(dimension):
                require(offset[i][j] == offset[j][i] and
                        all(derivative[i][j][k] == derivative[j][i][k] for k in range(dimension)),
                        "STRESS_SYMMETRY")
            require(sum(derivative[i][j][j] for j in range(dimension)) == -body[i], "STRESS_EQUILIBRIUM")

        displacement_gradient = [[sum(candidate[indices[local]][i] * gradients[local][a]
                                      for local in range(dimension + 1)) for a in range(dimension)]
                                 for i in range(dimension)]
        divergence = sum(displacement_gradient[a][a] for a in range(dimension))
        residual = [[offset[i][j] - (shear * (displacement_gradient[i][j] + displacement_gradient[j][i]) +
                                    lam * Fraction(int(i == j)) * divergence)
                     for j in range(dimension)] for i in range(dimension)]
        trace = sum(residual[i][i] for i in range(dimension))
        trace_gradient = [sum(derivative[i][i][k] for i in range(dimension)) for k in range(dimension)]
        energy_squared = budget.fraction(energy_squared + _affine_square(
            points, measure, trace, trace_gradient, budget) / (dimension * lam + 2 * shear))
        for i in range(dimension):
            for j in range(dimension):
                deviatoric = residual[i][j] - Fraction(int(i == j)) * trace / dimension
                deviatoric_gradient = [derivative[i][j][k] - Fraction(int(i == j)) * trace_gradient[k] / dimension
                                       for k in range(dimension)]
                energy_squared = budget.fraction(energy_squared + _affine_square(
                    points, measure, deviatoric, deviatoric_gradient, budget) / (2 * shear))

        def traction(vertex, outward):
            point = coordinates[vertex]
            return tuple(sum((offset[i][j] + sum(derivative[i][j][k] * point[k] for k in range(dimension))) *
                             outward[j] for j in range(dimension)) for i in range(dimension))

        for opposite in range(dimension + 1):
            facet_vertices = [indices[local] for local in range(dimension + 1) if local != opposite]
            facet = tuple(sorted(facet_vertices))
            outward = _facet_conormal(points, opposite, budget)
            traces = {vertex: traction(vertex, outward) for vertex in facet_vertices}
            facets.setdefault(facet, []).append((element_index, traces))

    parents = list(range(len(elements)))

    def root(index):
        while parents[index] != index:
            parents[index] = parents[parents[index]]
            index = parents[index]
        return index

    neumann = 0
    for facet, records in facets.items():
        if len(records) == 2:
            left_element, left = records[0]
            right_element, right = records[1]
            require(all(all(left[vertex][i] + right[vertex][i] == 0 for i in range(dimension))
                        for vertex in facet), "STRESS_TRACTION_CONTINUITY")
            left_root, right_root = root(left_element), root(right_element)
            if left_root != right_root:
                parents[right_root] = left_root
        elif boundary_kind[facet] == "neumann/v1":
            require(all(all(entry == 0 for entry in trace) for trace in records[0][1].values()),
                    "STRESS_NEUMANN_TRACE")
            neumann += 1
    component_dirichlet = {root(facets[facet][0][0]) for facet, kind in boundary_kind.items()
                           if kind == "dirichlet/v1"}
    require(component_dirichlet == {root(index) for index in range(len(elements))},
            "DIRICHLET_COMPONENT_COVERAGE")
    energy_error = rational(value["energy_error_bound"])
    require(energy_error >= 0 and energy_squared <= energy_error ** 2, "CONTINUUM_ERROR_WITNESS")
    return EquilibratedStressResult(energy_squared, energy_error, len(elements), geometry.interior_facets,
                                    neumann, len(mesh["boundaries"]) - neumann)
