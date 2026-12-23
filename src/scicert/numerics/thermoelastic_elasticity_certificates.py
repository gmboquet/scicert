"""External-candidate verification for P1 thermoelasticity with vector elasticity."""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from ..core.budget import Budget
from ..core.errors import require
from .fem_certificates import _inverse, verify_geometry_and_assembly
from .rational import format_q, rational
from .thermoelastic_certificates import TWO_WAY_FORMAT, TwoWayThermoelasticResult, verify_twoway_thermoelastic
from .thermoelastic_fem_certificates import (
    _consistent_mass, _csr, _dense, _determinant, _dirichlet, _fields, _full_stiffness,
)


FORMAT = "scicert-thermoelastic-elasticity-certificate/0.1"


def _vector_dirichlet(value: Any, expected: set[int], vertices: int, dimension: int) -> dict[int, list[Fraction]]:
    require(type(value) is list, "DIRICHLET_RECORDS")
    result = {}
    for record in value:
        record = _fields(record, {"vertex", "value"}, "DIRICHLET_FIELDS")
        vertex, displacement = record["vertex"], record["value"]
        require(type(vertex) is int and 0 <= vertex < vertices and vertex not in result,
                "DIRICHLET_IDENTITY")
        require(type(displacement) is list and len(displacement) == dimension, "DIRICHLET_DIMENSION")
        result[vertex] = [rational(entry) for entry in displacement]
    require(set(result) == expected, "DIRICHLET_COVERAGE")
    return result


def _vector_load(value: Any, vertices: int, dimension: int) -> list[list[Fraction]]:
    require(type(value) is list and len(value) == vertices, "NODAL_LOAD_IDENTITY")
    require(all(type(load) is list and len(load) == dimension for load in value), "NODAL_LOAD_DIMENSION")
    return [[rational(entry) for entry in load] for load in value]


def _elasticity_stiffness(mesh: dict[str, Any], elasticity: dict[str, Any], budget: Budget,
                          dimension: int) -> dict[tuple[int, int], Fraction]:
    elasticity = _fields(elasticity, {"lambda", "mu"}, "ELASTICITY_FIELDS")
    elements = mesh["elements"]
    require(type(elasticity["lambda"]) is list and type(elasticity["mu"]) is list and
            len(elasticity["lambda"]) == len(elements) and len(elasticity["mu"]) == len(elements),
            "ELASTICITY_MATERIAL_IDENTITY")
    lame_lambda = [rational(entry) for entry in elasticity["lambda"]]
    mu = [rational(entry) for entry in elasticity["mu"]]
    require(all(lam >= 0 for lam in lame_lambda) and all(shear > 0 for shear in mu),
            "ELASTICITY_COERCIVITY")
    coordinates = [[rational(entry) for entry in point] for point in mesh["vertices"]]
    factorial = 2 if dimension == 2 else 6
    assembled: dict[tuple[int, int], Fraction] = {}
    for indices, lam, shear in zip(elements, lame_lambda, mu):
        budget.tick()
        points = [coordinates[index] for index in indices]
        jacobian = [[points[column + 1][row] - points[0][row] for column in range(dimension)]
                    for row in range(dimension)]
        determinant = budget.fraction(_determinant(jacobian))
        measure = determinant / factorial
        inverse = _inverse(jacobian)
        gradients = [[-sum(inverse[row][column] for row in range(dimension)) for column in range(dimension)]]
        gradients += [list(row) for row in inverse]
        for local_i, global_i in enumerate(indices):
            for local_j, global_j in enumerate(indices):
                g, h = gradients[local_i], gradients[local_j]
                dot = sum(g[axis] * h[axis] for axis in range(dimension))
                for a in range(dimension):
                    for b in range(dimension):
                        # 2*mu*eps(u):eps(v) + lambda*div(u)*div(v)
                        # for u=phi_i*e_a and v=phi_j*e_b.
                        density = shear * ((Fraction(int(a == b)) * dot) + g[b] * h[a]) + lam * g[a] * h[b]
                        entry = budget.fraction(measure * density)
                        key = global_i * dimension + a, global_j * dimension + b
                        assembled[key] = budget.fraction(assembled.get(key, Fraction(0)) + entry)
    return assembled


@dataclass(frozen=True)
class ElasticityThermoelasticResult:
    result: TwoWayThermoelasticResult
    assembled_certificate: dict[str, Any]
    free_vertices: tuple[int, ...]
    interface_vertices: tuple[int, ...]
    displacement_components: int

    def as_dict(self) -> dict[str, Any]:
        output = self.result.as_dict()
        output["model"] = "two-way-p1-thermoelasticity/v1"
        output.update({
            "mesh_geometry_verified": True,
            "assembly_verified": True,
            "mechanical_operator": "isotropic-small-strain-vector-P1",
            "displacement_components": self.displacement_components,
            "free_vertices": list(self.free_vertices),
            "interface_vertices": list(self.interface_vertices),
            "assembled_certificate": self.assembled_certificate,
            "coupling_interpretation": "Exact consistent-P1-mass coupling with declared component directions; no continuum error estimate or physical coupling validation.",
        })
        return output


def verify_thermoelastic_elasticity(value: Any, *, budget: Budget | None = None) -> ElasticityThermoelasticResult:
    """Verify an external thermal/vector-displacement candidate on one P1 mesh."""
    budget = budget or Budget()
    value = _fields(value, {
        "format", "mesh", "elasticity", "thermal_dirichlet", "mechanical_dirichlet",
        "thermal_nodal_load", "mechanical_nodal_load", "interface_vertices", "coupling",
        "candidate", "stability", "norm_bounds", "residual_bounds",
    }, "THERMOELASTIC_ELASTICITY_FIELDS")
    require(value["format"] == FORMAT, "THERMOELASTIC_ELASTICITY_FORMAT")
    mesh = value["mesh"]
    geometry = verify_geometry_and_assembly(mesh, budget=budget)
    dimension = geometry.dimension
    vertices = len(mesh["vertices"])
    tagged = {vertex for record in mesh["boundaries"] if record["kind"] == "dirichlet/v1"
              for vertex in record["vertices"]}
    thermal_fixed = _dirichlet(value["thermal_dirichlet"], tagged, vertices)
    mechanical_fixed = _vector_dirichlet(value["mechanical_dirichlet"], tagged, vertices, dimension)
    free = tuple(vertex for vertex in range(vertices) if vertex not in tagged)
    require(bool(free), "NO_FREE_DEGREES_OF_FREEDOM")
    free_index = {vertex: index for index, vertex in enumerate(free)}
    interface = value["interface_vertices"]
    require(type(interface) is list and interface and
            all(type(vertex) is int and vertex in free_index for vertex in interface) and
            len(set(interface)) == len(interface), "INTERFACE_VERTEX_IDENTITY")

    require(type(value["thermal_nodal_load"]) is list and len(value["thermal_nodal_load"]) == vertices,
            "NODAL_LOAD_IDENTITY")
    thermal_load = [rational(entry) for entry in value["thermal_nodal_load"]]
    mechanical_load = _vector_load(value["mechanical_nodal_load"], vertices, dimension)
    coupling = _fields(value["coupling"], {"thermal_feedback", "thermal_load", "feedback_direction",
                                           "load_direction"}, "COUPLING_FIELDS")
    gamma, beta = rational(coupling["thermal_feedback"]), rational(coupling["thermal_load"])
    require(type(coupling["feedback_direction"]) is list and len(coupling["feedback_direction"]) == dimension and
            type(coupling["load_direction"]) is list and len(coupling["load_direction"]) == dimension,
            "COUPLING_DIRECTION")
    feedback_direction = [rational(entry) for entry in coupling["feedback_direction"]]
    load_direction = [rational(entry) for entry in coupling["load_direction"]]

    thermal_full = _full_stiffness(geometry)
    mechanical_full = _elasticity_stiffness(mesh, value["elasticity"], budget, dimension)
    mass = _consistent_mass(mesh, budget=budget)
    n = len(free)
    displacement_n = n * dimension
    thermal_operator = _csr(n, {(free_index[i], free_index[j]): entry
                                for (i, j), entry in thermal_full.items() if i in free_index and j in free_index}, budget)
    mechanical_operator = _csr(displacement_n, {
        (free_index[i] * dimension + a, free_index[j] * dimension + b): entry
        for (row, column), entry in mechanical_full.items()
        for i, a in [divmod(row, dimension)] for j, b in [divmod(column, dimension)]
        if i in free_index and j in free_index
    }, budget)

    thermal_rhs, mechanical_rhs = [], []
    for i in free:
        thermal_base = thermal_load[i] - sum(thermal_full.get((i, j), Fraction(0)) * fixed
                                              for j, fixed in thermal_fixed.items())
        fixed_feedback = sum(
            gamma * feedback_direction[a] * mass.get((i, j), Fraction(0)) * fixed[a]
            for j, fixed in mechanical_fixed.items() for a in range(dimension)
        )
        thermal_rhs.append(format_q(budget.fraction(thermal_base + fixed_feedback)))
        for a in range(dimension):
            row = i * dimension + a
            base = mechanical_load[i][a] - sum(
                mechanical_full.get((row, j * dimension + b), Fraction(0)) * fixed[b]
                for j, fixed in mechanical_fixed.items() for b in range(dimension)
            )
            mechanical_rhs.append(format_q(budget.fraction(base)))

    transfer_entries = {(row, free_index[vertex]): Fraction(1) for row, vertex in enumerate(interface)}
    load_entries = {
        (free_index[i] * dimension + a, row):
            budget.fraction(beta * load_direction[a] * mass.get((i, vertex), Fraction(0)))
        for i in free for a in range(dimension) for row, vertex in enumerate(interface)
    }
    feedback_entries = {
        (free_index[i], free_index[j] * dimension + a):
            budget.fraction(gamma * feedback_direction[a] * mass.get((i, j), Fraction(0)))
        for i in free for j in free for a in range(dimension)
    }
    assembled = {
        "format": TWO_WAY_FORMAT,
        "thermal": {"operator": thermal_operator, "rhs": thermal_rhs},
        "mechanical": {"operator": mechanical_operator, "rhs": mechanical_rhs},
        "transfer": _dense(len(interface), n, transfer_entries),
        "thermal_load": _dense(displacement_n, len(interface), load_entries),
        "thermal_feedback": _dense(n, displacement_n, feedback_entries),
        "candidate": value["candidate"],
        "stability": value["stability"],
        "norm_bounds": value["norm_bounds"],
        "residual_bounds": value["residual_bounds"],
    }
    result = verify_twoway_thermoelastic(assembled, budget=budget)
    return ElasticityThermoelasticResult(result, assembled, free, tuple(interface), dimension)
