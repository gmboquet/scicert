"""Compatible algebraic and thermal-continuum certificates on one P1 mesh."""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from ..core.budget import Budget
from ..core.errors import require
from .equilibrated_flux_certificates import EquilibratedFluxResult, verify_equilibrated_flux
from .equilibrated_stress_certificates import EquilibratedStressResult, verify_equilibrated_stress
from .rational import format_q, rational
from .thermoelastic_elasticity_certificates import (
    ElasticityThermoelasticResult, _vector_dirichlet, verify_thermoelastic_elasticity,
)
from .thermoelastic_fem_certificates import _determinant, _dirichlet, _fields


FORMAT = "scicert-thermoelastic-thermal-continuum-certificate/0.1"
DUAL_FORMAT = "scicert-thermoelastic-thermal-continuum-certificate/0.2"


@dataclass(frozen=True)
class ThermoelasticContinuumResult:
    algebraic: ElasticityThermoelasticResult
    thermal_continuum: EquilibratedFluxResult
    mechanical_continuum: EquilibratedStressResult | None = None

    def as_dict(self) -> dict[str, Any]:
        algebraic = self.algebraic.as_dict()
        continuum = self.thermal_continuum.as_dict()
        output = {
            "status": "ALGEBRAIC_AND_THERMAL_CONTINUUM_BOUND_VERIFIED",
            "model": "two-way-p1-with-thermal-continuum/v1",
            "temperature_error": algebraic["temperature_error"],
            "interface_error": algebraic["interface_error"],
            "displacement_error": algebraic["displacement_error"],
            "thermal_continuum_energy_error": continuum["continuum_energy_error"],
            "thermal_continuum_energy_error_squared": continuum["continuum_energy_error_squared"],
            "algebraic": algebraic,
            "thermal_continuum": continuum,
            "thermal_continuum_scope": "Scalar thermal weak solution with the candidate displacement frozen as its source; projected displacement must be constant on each cell.",
            "combined_coupled_continuum_error": "NOT_ESTABLISHED",
            "mechanical_continuum_error": "NOT_ESTABLISHED",
            "candidate_corrected": False,
            "algebraic_system_solved": False,
        }
        if self.mechanical_continuum is not None:
            mechanical = self.mechanical_continuum.as_dict()
            output.update({
                "status": "ALGEBRAIC_AND_DUAL_CONTINUUM_BOUND_VERIFIED",
                "model": "two-way-p1-with-dual-continuum/v1",
                "mechanical_continuum_error": mechanical["mechanical_continuum_energy_error"],
                "mechanical_continuum_energy_error": mechanical["mechanical_continuum_energy_error"],
                "mechanical_continuum_energy_error_squared": mechanical["mechanical_continuum_energy_error_squared"],
                "mechanical_continuum": mechanical,
            })
        return output


def verify_thermoelastic_continuum(value: Any, *, budget: Budget | None = None) -> ThermoelasticContinuumResult:
    """Verify compatible discrete coupling and frozen-source thermal continuum error."""
    budget = budget or Budget()
    require(type(value) is dict and value.get("format") in {FORMAT, DUAL_FORMAT}, "THERMOELASTIC_CONTINUUM_FORMAT")
    dual = value["format"] == DUAL_FORMAT
    fields = {"format", "discrete", "thermal_load", "thermal_flux", "thermal_energy_error_bound"}
    if dual:
        fields |= {"mechanical_load", "mechanical_stress", "mechanical_energy_error_bound"}
    value = _fields(value, fields, "THERMOELASTIC_CONTINUUM_FIELDS")
    discrete = value["discrete"]
    algebraic = verify_thermoelastic_elasticity(discrete, budget=budget)
    mesh = discrete["mesh"]
    elements = mesh["elements"]
    dimension = algebraic.displacement_components
    vertices = len(mesh["vertices"])
    free = algebraic.free_vertices
    free_index = {vertex: index for index, vertex in enumerate(free)}
    tagged = {vertex for record in mesh["boundaries"] if record["kind"] == "dirichlet/v1"
              for vertex in record["vertices"]}
    thermal_fixed = _dirichlet(discrete["thermal_dirichlet"], tagged, vertices)
    mechanical_fixed = _vector_dirichlet(discrete["mechanical_dirichlet"], tagged, vertices, dimension)
    candidate = discrete["candidate"]
    thermal = [thermal_fixed[vertex] if vertex in thermal_fixed else
               rational(candidate["temperature"][free_index[vertex]]) for vertex in range(vertices)]
    displacement = [mechanical_fixed[vertex] if vertex in mechanical_fixed else
                    [rational(entry) for entry in candidate["displacement"][
                        free_index[vertex] * dimension:(free_index[vertex] + 1) * dimension]]
                    for vertex in range(vertices)]
    coupling = discrete["coupling"]
    gamma = rational(coupling["thermal_feedback"])
    direction = [rational(entry) for entry in coupling["feedback_direction"]]
    require(type(value["thermal_load"]) is list and len(value["thermal_load"]) == len(elements),
            "THERMAL_LOAD_IDENTITY")
    base_load = [rational(entry) for entry in value["thermal_load"]]

    coordinates = [[rational(entry) for entry in point] for point in mesh["vertices"]]
    expected_nodal_load = [Fraction(0) for _ in range(vertices)]
    sources = []
    for indices, base in zip(elements, base_load):
        projected = [sum(direction[a] * displacement[vertex][a] for a in range(dimension)) for vertex in indices]
        require(all(entry == projected[0] for entry in projected), "THERMAL_SOURCE_CONSTANT_REQUIRED")
        sources.append(budget.fraction(base + gamma * projected[0]))
        points = [coordinates[vertex] for vertex in indices]
        jacobian = [[points[column + 1][row] - points[0][row] for column in range(dimension)]
                    for row in range(dimension)]
        measure = _determinant(jacobian) / (2 if dimension == 2 else 6)
        for vertex in indices:
            expected_nodal_load[vertex] = budget.fraction(expected_nodal_load[vertex] +
                                                          base * measure / (dimension + 1))
    supplied_nodal_load = [rational(entry) for entry in discrete["thermal_nodal_load"]]
    require(supplied_nodal_load == expected_nodal_load, "THERMAL_LOAD_COMPATIBILITY")

    continuum_certificate = {
        "format": "scicert-equilibrated-flux-certificate/0.1",
        "mesh": mesh,
        "load": [format_q(source) for source in sources],
        "candidate_nodal_values": [format_q(entry) for entry in thermal],
        "dirichlet_values": discrete["thermal_dirichlet"],
        "flux": value["thermal_flux"],
        "energy_error_bound": value["thermal_energy_error_bound"],
    }
    continuum = verify_equilibrated_flux(continuum_certificate, budget=budget)

    mechanical_continuum = None
    if dual:
        mechanical_base = value["mechanical_load"]
        require(type(mechanical_base) is list and len(mechanical_base) == len(elements) and
                all(type(body) is list and len(body) == dimension for body in mechanical_base),
                "MECHANICAL_LOAD_IDENTITY")
        mechanical_base = [[rational(entry) for entry in body] for body in mechanical_base]
        interface_extension = [Fraction(0) for _ in range(vertices)]
        for row, vertex in enumerate(discrete["interface_vertices"]):
            interface_extension[vertex] = rational(candidate["interface_temperature"][row])
        load_direction = [rational(entry) for entry in coupling["load_direction"]]
        beta = rational(coupling["thermal_load"])
        expected_mechanical_load = [[Fraction(0) for _ in range(dimension)] for _ in range(vertices)]
        body_loads = []
        for indices, base in zip(elements, mechanical_base):
            interface_values = [interface_extension[vertex] for vertex in indices]
            if any(load_direction):
                require(all(entry == interface_values[0] for entry in interface_values),
                        "MECHANICAL_SOURCE_CONSTANT_REQUIRED")
            interface_value = interface_values[0]
            body_loads.append([format_q(budget.fraction(base[a] + beta * load_direction[a] * interface_value))
                               for a in range(dimension)])
            points = [coordinates[vertex] for vertex in indices]
            jacobian = [[points[column + 1][row] - points[0][row] for column in range(dimension)]
                        for row in range(dimension)]
            measure = _determinant(jacobian) / (2 if dimension == 2 else 6)
            for vertex in indices:
                for a in range(dimension):
                    expected_mechanical_load[vertex][a] = budget.fraction(
                        expected_mechanical_load[vertex][a] + base[a] * measure / (dimension + 1))
        supplied_mechanical_load = [[rational(entry) for entry in body]
                                    for body in discrete["mechanical_nodal_load"]]
        require(supplied_mechanical_load == expected_mechanical_load, "MECHANICAL_LOAD_COMPATIBILITY")
        mechanical_certificate = {
            "format": "scicert-equilibrated-stress-certificate/0.1",
            "mesh": mesh,
            "elasticity": discrete["elasticity"],
            "body_load": body_loads,
            "candidate_nodal_displacement": [[format_q(entry) for entry in field] for field in displacement],
            "dirichlet_values": discrete["mechanical_dirichlet"],
            "stress": value["mechanical_stress"],
            "energy_error_bound": value["mechanical_energy_error_bound"],
        }
        mechanical_continuum = verify_equilibrated_stress(mechanical_certificate, budget=budget)
    return ThermoelasticContinuumResult(algebraic, continuum, mechanical_continuum)
