"""Total energy bounds for a two-way full-field continuum system on P1 meshes."""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import isqrt
from typing import Any

from ..core.budget import Budget
from ..core.errors import require
from .equilibrated_flux_certificates import EquilibratedFluxResult, verify_equilibrated_flux
from .equilibrated_stress_certificates import EquilibratedStressResult, verify_equilibrated_stress
from .fem_certificates import verify_geometry_and_assembly
from .rational import format_q, rational
from .thermoelastic_fem_certificates import _determinant, _fields


FORMAT = "scicert-thermoelastic-coupled-continuum-certificate/0.1"


@dataclass(frozen=True)
class PoincareBound:
    constant: Fraction
    method: str
    details: dict[str, Any]

    def as_dict(self) -> dict[str, Any]:
        return {"method": self.method, "constant": format_q(self.constant), **self.details}


def _sqrt_upper(value: Fraction) -> Fraction:
    """Return an exact rational upper bound for sqrt(value), scaled by 10^-3."""
    require(value >= 0, "SQUARE_ROOT_DOMAIN")
    if not value:
        return Fraction(0)
    scale = 1000
    # sqrt(p/q) = sqrt(p*q*scale^2)/(q*scale); taking the integer
    # ceiling of the numerator preserves the inequality in the right direction.
    scaled = value.numerator * value.denominator * scale ** 2
    return Fraction(isqrt(scaled - 1) + 1, value.denominator * scale)


def _full_dirichlet_poincare(mesh: dict[str, Any]) -> PoincareBound | None:
    """Use a coordinate-width bound when every exterior facet is Dirichlet.

    Zero extension to the bounding box is admissible. On almost every coordinate
    line, the two-ended 1D Poincare inequality gives constant width/pi; replacing
    pi by 3 makes the rational bound conservative. No convexity is required.
    """
    dimension = mesh["dimension"]
    facets: dict[tuple[int, ...], int] = {}
    for indices in mesh["elements"]:
        for opposite in range(dimension + 1):
            facet = tuple(sorted(indices[local] for local in range(dimension + 1) if local != opposite))
            facets[facet] = facets.get(facet, 0) + 1
    boundary_kind = {tuple(sorted(record["vertices"])): record["kind"] for record in mesh["boundaries"]}
    if any(count == 1 and boundary_kind.get(facet) != "dirichlet/v1" for facet, count in facets.items()):
        return None
    coordinates = [[rational(entry) for entry in point] for point in mesh["vertices"]]
    widths = [max(point[a] for point in coordinates) - min(point[a] for point in coordinates)
              for a in range(dimension)]
    axis = min(range(dimension), key=lambda a: widths[a])
    width = widths[axis]
    require(width > 0, "COUPLED_POINCARE_DOMAIN_WIDTH")
    return PoincareBound(width / 3, "full-dirichlet-coordinate-width/v1", {
        "axis": axis,
        "domain_width": format_q(width),
        "estimate": "domain_width/pi <= domain_width/3",
        "external_boundary": "Every exterior facet is Dirichlet; zero extension to the bounding interval is admissible.",
    })


def _single_simplex_poincare(mesh: dict[str, Any]) -> PoincareBound:
    """Certify ||v||_L2 <= 2*length/3*||grad(v)||_L2.

    On a segment from a Dirichlet facet point y to the opposite vertex a,
    the one-ended Poincare inequality has constant 2*|a-y|/pi. Integration
    over all such parallel segments gives the same constant on the simplex.
    We use pi>3 and a rational upper bound for the maximum segment length.
    """
    require(len(mesh["elements"]) == 1, "COUPLED_POINCARE_SINGLE_SIMPLEX_REQUIRED")
    dimension = mesh["dimension"]
    element = mesh["elements"][0]
    coordinates = [[rational(entry) for entry in point] for point in mesh["vertices"]]
    choices = []
    for record in mesh["boundaries"]:
        facet = record["vertices"]
        if record["kind"] != "dirichlet/v1" or len(facet) != dimension or not set(facet) <= set(element):
            continue
        opposite = next(vertex for vertex in element if vertex not in facet)
        apex = coordinates[opposite]
        length_squared = max(sum((apex[a] - coordinates[vertex][a]) ** 2 for a in range(dimension))
                             for vertex in facet)
        length = _sqrt_upper(length_squared)
        choices.append((2 * length / 3, length, sorted(facet), opposite))
    require(bool(choices), "COUPLED_POINCARE_DIRICHLET_FACET_REQUIRED")
    constant, length, facet, opposite = min(choices, key=lambda choice: choice[0])
    return PoincareBound(constant, "single-simplex-dirichlet-facet/v1", {
        "segment_length": format_q(length),
        "dirichlet_facet": facet,
        "opposite_vertex": opposite,
        "estimate": "2*segment_length/pi <= 2*segment_length/3",
    })


def _cell_graph_poincare(mesh: dict[str, Any]) -> PoincareBound | None:
    """Continuous H1 Poincare bound from convex cells and a Dirichlet graph.

    For cell K, Payne-Weinberger gives ||u-u_K||^2 <= diameter(K)^2/9*|grad u|^2.
    If F is a facet with opposite apex a, the normalized segment-weight identity
    and Cauchy-Schwarz give measure(K)*(u_K-u_F)^2 <=
    max_F|a-y|^2/dimension*|grad u|_K^2. Here u_K and u_F are cell and facet
    means. These are continuous estimates, not bounds restricted to P1 functions.

    Cell means are transported along shortest interior-facet paths to zero-mean
    Dirichlet traces. Cauchy-Schwarz along each path produces a rational gradient
    coefficient for every cell; their maximum is a squared global Poincare bound.
    """
    dimension = mesh["dimension"]
    elements = mesh["elements"]
    coordinates = [[rational(entry) for entry in point] for point in mesh["vertices"]]
    measures, mean_constants = [], []
    facets: dict[tuple[int, ...], list[tuple[int, Fraction]]] = {}
    for cell, indices in enumerate(elements):
        points = [coordinates[vertex] for vertex in indices]
        jacobian = [[points[column + 1][row] - points[0][row] for column in range(dimension)]
                    for row in range(dimension)]
        measure = _determinant(jacobian) / (2 if dimension == 2 else 6)
        diameter = _sqrt_upper(max(
            sum((points[left][a] - points[right][a]) ** 2 for a in range(dimension))
            for left, right in combinations(range(dimension + 1), 2)
        ))
        mean_constant = diameter ** 2 / 9
        measures.append(measure)
        mean_constants.append(mean_constant)
        for opposite in range(dimension + 1):
            facet = tuple(sorted(indices[local] for local in range(dimension + 1) if local != opposite))
            apex = points[opposite]
            facet_points = [coordinates[vertex] for vertex in facet]
            length = _sqrt_upper(max(
                sum((apex[a] - point[a]) ** 2 for a in range(dimension)) for point in facet_points
            ))
            # measure*(cell_mean-facet_mean)^2 <= trace_constant*|grad u|^2.
            trace_constant = length ** 2 / dimension
            facets.setdefault(facet, []).append((cell, trace_constant))

    boundary_kind = {tuple(sorted(record["vertices"])): record["kind"] for record in mesh["boundaries"]}
    adjacency: list[list[tuple[int, tuple[int, ...]]]] = [[] for _ in elements]
    anchors = {}
    for facet, records in facets.items():
        if len(records) == 2:
            left, right = records[0][0], records[1][0]
            adjacency[left].append((right, facet))
            adjacency[right].append((left, facet))
        elif boundary_kind.get(facet) == "dirichlet/v1":
            cell, trace_constant = records[0]
            anchors[cell] = (facet, trace_constant)
    if not anchors:
        return None

    # Multi-source BFS supplies a shortest anchor path for every cell.
    parent = {cell: None for cell in anchors}
    parent_facet = {}
    queue = list(sorted(anchors))
    for cell in queue:
        for neighbour, facet in sorted(adjacency[cell]):
            if neighbour not in parent:
                parent[neighbour] = cell
                parent_facet[neighbour] = facet
                queue.append(neighbour)
    if len(parent) != len(elements):
        return None

    gradient_coefficients = [2 * entry for entry in mean_constants]
    maximum_path_edges = 0
    for cell in range(len(elements)):
        path = [cell]
        path_facets = []
        while parent[path[-1]] is not None:
            path_facets.append(parent_facet[path[-1]])
            path.append(parent[path[-1]])
        maximum_path_edges = max(maximum_path_edges, len(path) - 1)
        # The 2*measure factor comes from ||u||_K^2 <=
        # 2||u-u_K||_K^2 + 2*measure*u_K^2. There are len(path)
        # telescoping terms, including the final zero Dirichlet trace.
        factor = 2 * measures[cell] * len(path)
        for edge, facet in enumerate(path_facets):
            left, right = path[edge], path[edge + 1]
            records = {entry[0]: entry[1] for entry in facets[facet]}
            gradient_coefficients[left] += factor * 2 * records[left] / measures[left]
            gradient_coefficients[right] += factor * 2 * records[right] / measures[right]
        anchor = path[-1]
        anchor_facet, trace_constant = anchors[anchor]
        require(anchor_facet in facets, "COUPLED_POINCARE_ANCHOR_IDENTITY")
        gradient_coefficients[anchor] += factor * trace_constant / measures[anchor]
    squared_constant = max(gradient_coefficients)
    return PoincareBound(_sqrt_upper(squared_constant), "mixed-boundary-cell-graph/v1", {
        "cells": len(elements),
        "anchored_cells": len(anchors),
        "maximum_path_edges": maximum_path_edges,
        "squared_constant_before_sqrt_enclosure": format_q(squared_constant),
        "cell_gradient_coefficients": [format_q(entry) for entry in gradient_coefficients],
        "estimate": "Convex-cell mean and simplex trace inequalities with shortest-path Cauchy transport to Dirichlet facets.",
    })


def _certified_poincare(mesh: dict[str, Any]) -> PoincareBound:
    full = _full_dirichlet_poincare(mesh)
    if full is not None:
        return full
    if len(mesh["elements"]) > 1:
        graph = _cell_graph_poincare(mesh)
        require(graph is not None, "COUPLED_POINCARE_DIRICHLET_COMPONENT_COVERAGE")
        return graph
    return _single_simplex_poincare(mesh)


def _temperature_mean_oscillation(mesh: dict[str, Any], candidate: list[Fraction],
                                  budget: Budget) -> Fraction:
    """Integrate |theta_h-cellwise_mean(theta_h)|^2 exactly."""
    dimension = mesh["dimension"]
    coordinates = [[rational(entry) for entry in point] for point in mesh["vertices"]]
    total = Fraction(0)
    for indices in mesh["elements"]:
        points = [coordinates[vertex] for vertex in indices]
        jacobian = [[points[column + 1][row] - points[0][row] for column in range(dimension)]
                    for row in range(dimension)]
        measure = _determinant(jacobian) / (2 if dimension == 2 else 6)
        mean = sum((candidate[vertex] for vertex in indices), Fraction(0)) / (dimension + 1)
        weights = [candidate[vertex] - mean for vertex in indices]
        moment = 2 * sum((entry ** 2 for entry in weights), Fraction(0))
        moment += 2 * sum((weights[left] * weights[right]
                           for left, right in combinations(range(dimension + 1), 2)), Fraction(0))
        total = budget.fraction(total + measure * moment / ((dimension + 1) * (dimension + 2)))
    return total


@dataclass(frozen=True)
class CoupledContinuumResult:
    thermal: EquilibratedFluxResult
    mechanical: EquilibratedStressResult
    poincare: PoincareBound
    oscillation_squared: Fraction
    oscillation_bound: Fraction
    feedback_gain: Fraction
    load_gain: Fraction
    temperature_load_gain: Fraction
    mechanical_base: Fraction
    small_gain: Fraction
    thermal_radius: Fraction
    mechanical_radius: Fraction

    def as_dict(self) -> dict[str, Any]:
        return {
            "status": "COUPLED_CONTINUUM_BOUND_VERIFIED",
            "model": "two-way-full-field-p1-continuum/v1",
            "thermal_frozen_source_energy_error": format_q(self.thermal.energy_error),
            "mechanical_frozen_source_energy_error": format_q(self.mechanical.energy_error),
            "coupled_thermal_continuum_energy_error": format_q(self.thermal_radius),
            "coupled_mechanical_continuum_energy_error": format_q(self.mechanical_radius),
            "combined_coupled_continuum_error": format_q(self.thermal_radius + self.mechanical_radius),
            "combined_error_norm": "thermal energy error + mechanical elastic energy error",
            "thermal_cross_field_gain": format_q(self.feedback_gain),
            "mechanical_cross_field_gain": format_q(self.load_gain),
            "temperature_load_l2_gain": format_q(self.temperature_load_gain),
            "mechanical_base_error": format_q(self.mechanical_base),
            "coupling_gain": format_q(self.small_gain),
            "small_gain_verified": True,
            "temperature_oscillation_l2_error_squared": format_q(self.oscillation_squared),
            "temperature_oscillation_l2_error": format_q(self.oscillation_bound),
            "poincare": self.poincare.as_dict(),
            "thermal_continuum": self.thermal.as_dict(),
            "mechanical_continuum": self.mechanical.as_dict(),
            "continuum_equations": [
                "a_T(T,v)=integral(base_T+gamma*feedback_direction*U)*v",
                "a_U(U,w)=integral((base_U+beta*load_direction*T):w)",
            ],
            "candidate_corrected": False,
            "algebraic_system_solved": False,
            "continuous_system_solved": False,
            "physical_validation": "NOT_ESTABLISHED",
            "scope": "Total coupled energy error for the declared full-field L2 coupling. Geometry is one simplex with a Dirichlet facet, a fully Dirichlet conforming mesh, or a mixed-boundary conforming mesh certified by the continuous cell-graph estimate. Frozen sources use candidate displacement and cellwise mean candidate temperature. Not a pointwise bound, nonlinear-contact result or physical validation.",
        }


def verify_coupled_continuum(value: Any, *, budget: Budget | None = None) -> CoupledContinuumResult:
    """Verify and close the two continuum residual inequalities by small gain."""
    budget = budget or Budget()
    value = _fields(value, {
        "format", "mesh", "elasticity", "thermal_dirichlet", "mechanical_dirichlet",
        "candidate_nodal_temperature", "candidate_nodal_displacement",
        "thermal_base_load", "mechanical_base_load", "coupling",
        "thermal_flux", "mechanical_stress", "thermal_energy_error_bound",
        "mechanical_energy_error_bound", "temperature_oscillation_l2_bound",
        "coupling_gain_bounds",
    }, "COUPLED_CONTINUUM_FIELDS")
    require(value["format"] == FORMAT, "COUPLED_CONTINUUM_FORMAT")
    mesh = value["mesh"]
    geometry = verify_geometry_and_assembly(mesh, budget=budget)
    dimension, vertices = geometry.dimension, len(mesh["vertices"])
    elements = mesh["elements"]
    temperature = value["candidate_nodal_temperature"]
    displacement = value["candidate_nodal_displacement"]
    require(type(temperature) is list and len(temperature) == vertices, "COUPLED_TEMPERATURE_IDENTITY")
    require(type(displacement) is list and len(displacement) == vertices and
            all(type(field) is list and len(field) == dimension for field in displacement),
            "COUPLED_DISPLACEMENT_IDENTITY")
    temperature = [rational(entry) for entry in temperature]
    displacement = [[rational(entry) for entry in field] for field in displacement]
    coupling = _fields(value["coupling"], {
        "thermal_feedback", "thermal_load", "feedback_direction", "load_direction",
    }, "COUPLED_CONTINUUM_COUPLING_FIELDS")
    gamma, beta = rational(coupling["thermal_feedback"]), rational(coupling["thermal_load"])
    require(type(coupling["feedback_direction"]) is list and len(coupling["feedback_direction"]) == dimension and
            type(coupling["load_direction"]) is list and len(coupling["load_direction"]) == dimension,
            "COUPLED_CONTINUUM_DIRECTION")
    feedback_direction = [rational(entry) for entry in coupling["feedback_direction"]]
    load_direction = [rational(entry) for entry in coupling["load_direction"]]
    require(type(value["thermal_base_load"]) is list and len(value["thermal_base_load"]) == len(elements),
            "COUPLED_THERMAL_LOAD_IDENTITY")
    require(type(value["mechanical_base_load"]) is list and len(value["mechanical_base_load"]) == len(elements) and
            all(type(body) is list and len(body) == dimension for body in value["mechanical_base_load"]),
            "COUPLED_MECHANICAL_LOAD_IDENTITY")
    thermal_base = [rational(entry) for entry in value["thermal_base_load"]]
    mechanical_base_load = [[rational(entry) for entry in body] for body in value["mechanical_base_load"]]

    thermal_sources, mechanical_sources = [], []
    for indices, thermal_base_cell, mechanical_base_cell in zip(elements, thermal_base, mechanical_base_load):
        projected = [sum(feedback_direction[a] * displacement[vertex][a] for a in range(dimension))
                     for vertex in indices]
        require(all(entry == projected[0] for entry in projected), "THERMAL_SOURCE_CONSTANT_REQUIRED")
        thermal_sources.append(format_q(budget.fraction(thermal_base_cell + gamma * projected[0])))
        mean_temperature = sum((temperature[vertex] for vertex in indices), Fraction(0)) / (dimension + 1)
        mechanical_sources.append([
            format_q(budget.fraction(mechanical_base_cell[a] + beta * load_direction[a] * mean_temperature))
            for a in range(dimension)
        ])

    thermal = verify_equilibrated_flux({
        "format": "scicert-equilibrated-flux-certificate/0.1",
        "mesh": mesh,
        "load": thermal_sources,
        "candidate_nodal_values": [format_q(entry) for entry in temperature],
        "dirichlet_values": value["thermal_dirichlet"],
        "flux": value["thermal_flux"],
        "energy_error_bound": value["thermal_energy_error_bound"],
    }, budget=budget)
    mechanical = verify_equilibrated_stress({
        "format": "scicert-equilibrated-stress-certificate/0.1",
        "mesh": mesh,
        "elasticity": value["elasticity"],
        "body_load": mechanical_sources,
        "candidate_nodal_displacement": [[format_q(entry) for entry in field] for field in displacement],
        "dirichlet_values": value["mechanical_dirichlet"],
        "stress": value["mechanical_stress"],
        "energy_error_bound": value["mechanical_energy_error_bound"],
    }, budget=budget)

    poincare_bound = _certified_poincare(mesh)
    poincare = poincare_bound.constant
    oscillation_squared = _temperature_mean_oscillation(mesh, temperature, budget)
    oscillation = rational(value["temperature_oscillation_l2_bound"])
    require(oscillation >= 0 and oscillation_squared <= oscillation ** 2,
            "TEMPERATURE_OSCILLATION_WITNESS")
    elasticity = _fields(value["elasticity"], {"lambda", "mu"}, "ELASTICITY_FIELDS")
    require(len(elasticity["mu"]) == len(elements), "ELASTICITY_MATERIAL_IDENTITY")
    diffusion_minimum = min(rational(entry) for entry in mesh["diffusion"])
    shear_minimum = min(rational(entry) for entry in elasticity["mu"])
    gains = _fields(value["coupling_gain_bounds"], {
        "thermal_feedback", "thermal_load", "temperature_load",
    }, "COUPLED_GAIN_FIELDS")
    feedback_gain = rational(gains["thermal_feedback"])
    load_gain = rational(gains["thermal_load"])
    temperature_load_gain = rational(gains["temperature_load"])
    require(feedback_gain >= 0 and load_gain >= 0 and temperature_load_gain >= 0,
            "COUPLED_GAIN_NONNEGATIVE")
    feedback_norm_squared = sum((entry ** 2 for entry in feedback_direction), Fraction(0))
    load_norm_squared = sum((entry ** 2 for entry in load_direction), Fraction(0))
    material_product = diffusion_minimum * shear_minimum
    # Each cross-field gain is coefficient*|direction|*C_P^2/sqrt(k_min*mu_min).
    require(gamma ** 2 * feedback_norm_squared * poincare ** 4 <=
            feedback_gain ** 2 * material_product, "THERMAL_FEEDBACK_GAIN_WITNESS")
    require(beta ** 2 * load_norm_squared * poincare ** 4 <=
            load_gain ** 2 * material_product, "THERMAL_LOAD_GAIN_WITNESS")
    # The candidate oscillation term needs only coefficient*|direction|/sqrt(mu_min).
    require(beta ** 2 * load_norm_squared <= temperature_load_gain ** 2 * shear_minimum,
            "TEMPERATURE_LOAD_GAIN_WITNESS")
    small_gain = budget.fraction(feedback_gain * load_gain)
    require(small_gain < 1, "COUPLED_CONTINUUM_SMALL_GAIN")
    mechanical_base = budget.fraction(mechanical.energy_error + temperature_load_gain * oscillation)
    denominator = 1 - small_gain
    thermal_radius = budget.fraction((thermal.energy_error + feedback_gain * mechanical_base) / denominator)
    mechanical_radius = budget.fraction((mechanical_base + load_gain * thermal.energy_error) / denominator)
    return CoupledContinuumResult(
        thermal, mechanical, poincare_bound, oscillation_squared, oscillation,
        feedback_gain, load_gain, temperature_load_gain, mechanical_base, small_gain,
        thermal_radius, mechanical_radius,
    )
