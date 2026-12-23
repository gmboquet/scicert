"""Compatible full-field algebraic and total coupled-continuum certificates."""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from ..core.budget import Budget
from ..core.errors import require
from .fem_certificates import verify_geometry_and_assembly
from .rational import format_q, rational
from .thermoelastic_certificates import TWO_WAY_FORMAT, TwoWayThermoelasticResult, verify_twoway_thermoelastic
from .thermoelastic_coupled_continuum_certificates import (
    FORMAT as CONTINUUM_FORMAT, CoupledContinuumResult, verify_coupled_continuum,
)
from .thermoelastic_elasticity_certificates import (
    _elasticity_stiffness, _vector_dirichlet, _vector_load,
)
from .thermoelastic_fem_certificates import (
    _consistent_mass, _csr, _dense, _determinant, _dirichlet, _fields, _full_stiffness,
)


DISCRETE_FORMAT = "scicert-thermoelastic-full-field-certificate/0.1"
JOINT_FORMAT = "scicert-thermoelastic-full-field-joint-certificate/0.1"


@dataclass(frozen=True)
class FullFieldThermoelasticResult:
    result: TwoWayThermoelasticResult
    assembled_certificate: dict[str, Any]
    free_vertices: tuple[int, ...]
    displacement_components: int

    def as_dict(self) -> dict[str, Any]:
        output = self.result.as_dict()
        output["model"] = "two-way-full-field-p1-thermoelasticity/v1"
        output.update({
            "mesh_geometry_verified": True,
            "assembly_verified": True,
            "mechanical_operator": "isotropic-small-strain-vector-P1",
            "displacement_components": self.displacement_components,
            "free_vertices": list(self.free_vertices),
            "assembled_certificate": self.assembled_certificate,
            "coupling_interpretation": "Identity transfer on every free temperature degree of freedom and exact consistent-P1-mass coupling. Fixed-temperature mechanical coupling is included in the right-hand side.",
        })
        return output


def verify_full_field_thermoelastic(value: Any, *, budget: Budget | None = None) -> FullFieldThermoelasticResult:
    """Assemble the discrete restriction of the full-field coupled weak system."""
    budget = budget or Budget()
    value = _fields(value, {
        "format", "mesh", "elasticity", "thermal_dirichlet", "mechanical_dirichlet",
        "thermal_nodal_load", "mechanical_nodal_load", "coupling", "candidate",
        "stability", "norm_bounds", "residual_bounds",
    }, "FULL_FIELD_THERMOELASTIC_FIELDS")
    require(value["format"] == DISCRETE_FORMAT, "FULL_FIELD_THERMOELASTIC_FORMAT")
    mesh = value["mesh"]
    geometry = verify_geometry_and_assembly(mesh, budget=budget)
    dimension, vertices = geometry.dimension, len(mesh["vertices"])
    tagged = {vertex for record in mesh["boundaries"] if record["kind"] == "dirichlet/v1"
              for vertex in record["vertices"]}
    thermal_fixed = _dirichlet(value["thermal_dirichlet"], tagged, vertices)
    mechanical_fixed = _vector_dirichlet(value["mechanical_dirichlet"], tagged, vertices, dimension)
    free = tuple(vertex for vertex in range(vertices) if vertex not in tagged)
    require(bool(free), "NO_FREE_DEGREES_OF_FREEDOM")
    free_index = {vertex: index for index, vertex in enumerate(free)}
    candidate = _fields(value["candidate"], {"temperature", "displacement"}, "FULL_FIELD_CANDIDATE_FIELDS")
    require(type(value["thermal_nodal_load"]) is list and len(value["thermal_nodal_load"]) == vertices,
            "NODAL_LOAD_IDENTITY")
    thermal_load = [rational(entry) for entry in value["thermal_nodal_load"]]
    mechanical_load = _vector_load(value["mechanical_nodal_load"], vertices, dimension)
    coupling = _fields(value["coupling"], {
        "thermal_feedback", "thermal_load", "feedback_direction", "load_direction",
    }, "COUPLING_FIELDS")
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
    thermal_operator = _csr(n, {
        (free_index[i], free_index[j]): entry
        for (i, j), entry in thermal_full.items() if i in free_index and j in free_index
    }, budget)
    mechanical_operator = _csr(displacement_n, {
        (free_index[i] * dimension + a, free_index[j] * dimension + b): entry
        for (row, column), entry in mechanical_full.items()
        for i, a in [divmod(row, dimension)] for j, b in [divmod(column, dimension)]
        if i in free_index and j in free_index
    }, budget)

    thermal_rhs, mechanical_rhs = [], []
    for i in free:
        thermal_base = thermal_load[i] - sum(
            thermal_full.get((i, j), Fraction(0)) * fixed for j, fixed in thermal_fixed.items()
        )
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
            fixed_thermal_load = sum(
                beta * load_direction[a] * mass.get((i, j), Fraction(0)) * fixed
                for j, fixed in thermal_fixed.items()
            )
            mechanical_rhs.append(format_q(budget.fraction(base + fixed_thermal_load)))

    transfer = _dense(n, n, {(index, index): Fraction(1) for index in range(n)})
    load_entries = {
        (free_index[i] * dimension + a, free_index[j]):
            budget.fraction(beta * load_direction[a] * mass.get((i, j), Fraction(0)))
        for i in free for a in range(dimension) for j in free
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
        "transfer": transfer,
        "thermal_load": _dense(displacement_n, n, load_entries),
        "thermal_feedback": _dense(n, displacement_n, feedback_entries),
        "candidate": {
            "temperature": candidate["temperature"],
            "interface_temperature": candidate["temperature"],
            "displacement": candidate["displacement"],
        },
        "stability": value["stability"],
        "norm_bounds": value["norm_bounds"],
        "residual_bounds": value["residual_bounds"],
    }
    result = verify_twoway_thermoelastic(assembled, budget=budget)
    return FullFieldThermoelasticResult(result, assembled, free, dimension)


@dataclass(frozen=True)
class FullFieldJointResult:
    algebraic: FullFieldThermoelasticResult
    continuum: CoupledContinuumResult

    def as_dict(self) -> dict[str, Any]:
        algebraic = self.algebraic.as_dict()
        continuum = self.continuum.as_dict()
        return {
            "status": "ALGEBRAIC_AND_COUPLED_CONTINUUM_BOUND_VERIFIED",
            "model": "two-way-full-field-p1-algebraic-and-continuum/v1",
            "temperature_error": algebraic["temperature_error"],
            "interface_error": algebraic["interface_error"],
            "displacement_error": algebraic["displacement_error"],
            "coupled_thermal_continuum_energy_error": continuum["coupled_thermal_continuum_energy_error"],
            "coupled_mechanical_continuum_energy_error": continuum["coupled_mechanical_continuum_energy_error"],
            "combined_coupled_continuum_error": continuum["combined_coupled_continuum_error"],
            "algebraic": algebraic,
            "continuum": continuum,
            "compatibility": "The same full-field mass coupling, mesh, candidate, materials and integrated base loads are used in the algebraic and continuum checks.",
            "candidate_corrected": False,
            "algebraic_system_solved": False,
            "continuous_system_solved": False,
            "physical_validation": "NOT_ESTABLISHED",
        }


def verify_full_field_joint(value: Any, *, budget: Budget | None = None) -> FullFieldJointResult:
    """Verify one external candidate against matching discrete and continuous systems."""
    budget = budget or Budget()
    value = _fields(value, {
        "format", "discrete", "thermal_base_load", "mechanical_base_load",
        "thermal_flux", "mechanical_stress", "thermal_energy_error_bound",
        "mechanical_energy_error_bound", "temperature_oscillation_l2_bound", "coupling_gain_bounds",
    }, "FULL_FIELD_JOINT_FIELDS")
    require(value["format"] == JOINT_FORMAT, "FULL_FIELD_JOINT_FORMAT")
    discrete = value["discrete"]
    algebraic = verify_full_field_thermoelastic(discrete, budget=budget)
    mesh = discrete["mesh"]
    dimension, vertices = algebraic.displacement_components, len(mesh["vertices"])
    elements = mesh["elements"]
    require(type(value["thermal_base_load"]) is list and len(value["thermal_base_load"]) == len(elements),
            "COUPLED_THERMAL_LOAD_IDENTITY")
    require(type(value["mechanical_base_load"]) is list and len(value["mechanical_base_load"]) == len(elements) and
            all(type(body) is list and len(body) == dimension for body in value["mechanical_base_load"]),
            "COUPLED_MECHANICAL_LOAD_IDENTITY")
    thermal_base = [rational(entry) for entry in value["thermal_base_load"]]
    mechanical_base = [[rational(entry) for entry in body] for body in value["mechanical_base_load"]]
    coordinates = [[rational(entry) for entry in point] for point in mesh["vertices"]]
    expected_thermal = [Fraction(0) for _ in range(vertices)]
    expected_mechanical = [[Fraction(0) for _ in range(dimension)] for _ in range(vertices)]
    for indices, thermal_cell, mechanical_cell in zip(elements, thermal_base, mechanical_base):
        points = [coordinates[vertex] for vertex in indices]
        jacobian = [[points[column + 1][row] - points[0][row] for column in range(dimension)]
                    for row in range(dimension)]
        measure = _determinant(jacobian) / (2 if dimension == 2 else 6)
        for vertex in indices:
            expected_thermal[vertex] = budget.fraction(
                expected_thermal[vertex] + thermal_cell * measure / (dimension + 1)
            )
            for a in range(dimension):
                expected_mechanical[vertex][a] = budget.fraction(
                    expected_mechanical[vertex][a] + mechanical_cell[a] * measure / (dimension + 1)
                )
    supplied_thermal = [rational(entry) for entry in discrete["thermal_nodal_load"]]
    supplied_mechanical = _vector_load(discrete["mechanical_nodal_load"], vertices, dimension)
    require(supplied_thermal == expected_thermal, "THERMAL_LOAD_COMPATIBILITY")
    require(supplied_mechanical == expected_mechanical, "MECHANICAL_LOAD_COMPATIBILITY")

    tagged = {vertex for record in mesh["boundaries"] if record["kind"] == "dirichlet/v1"
              for vertex in record["vertices"]}
    thermal_fixed = _dirichlet(discrete["thermal_dirichlet"], tagged, vertices)
    mechanical_fixed = _vector_dirichlet(discrete["mechanical_dirichlet"], tagged, vertices, dimension)
    free_index = {vertex: index for index, vertex in enumerate(algebraic.free_vertices)}
    candidate = discrete["candidate"]
    temperature = [
        thermal_fixed[vertex] if vertex in thermal_fixed else rational(candidate["temperature"][free_index[vertex]])
        for vertex in range(vertices)
    ]
    displacement = [
        mechanical_fixed[vertex] if vertex in mechanical_fixed else [
            rational(entry) for entry in candidate["displacement"][
                free_index[vertex] * dimension:(free_index[vertex] + 1) * dimension
            ]
        ] for vertex in range(vertices)
    ]
    continuum = verify_coupled_continuum({
        "format": CONTINUUM_FORMAT,
        "mesh": mesh,
        "elasticity": discrete["elasticity"],
        "thermal_dirichlet": discrete["thermal_dirichlet"],
        "mechanical_dirichlet": discrete["mechanical_dirichlet"],
        "candidate_nodal_temperature": [format_q(entry) for entry in temperature],
        "candidate_nodal_displacement": [[format_q(entry) for entry in field] for field in displacement],
        "thermal_base_load": value["thermal_base_load"],
        "mechanical_base_load": value["mechanical_base_load"],
        "coupling": discrete["coupling"],
        "thermal_flux": value["thermal_flux"],
        "mechanical_stress": value["mechanical_stress"],
        "thermal_energy_error_bound": value["thermal_energy_error_bound"],
        "mechanical_energy_error_bound": value["mechanical_energy_error_bound"],
        "temperature_oscillation_l2_bound": value["temperature_oscillation_l2_bound"],
        "coupling_gain_bounds": value["coupling_gain_bounds"],
    }, budget=budget)
    return FullFieldJointResult(algebraic, continuum)
