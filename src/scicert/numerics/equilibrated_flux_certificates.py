"""Constant-free P1 continuum error and energy-dual output bounds.

The scalar 0.1 interface is preserved. The 0.2 interface admits cellwise
constant SPD tensors and, on 2D cells, vertex-identified affine positive scalar
coefficients with checked uniform lower/upper witnesses. Constant tensors use
the exact majorant ``integral (q-A grad u_h)^T A^-1 (q-A grad u_h)``. For an
affine scalar, the affine residual is integrated exactly after applying
``r^T A(x)^-1 r <= |r|^2/lower``; no rational-function quadrature is claimed.
An optional cellwise constant dual ``d`` certifies the actual output
``offset + integral d^T A grad u`` by weighted Cauchy--Schwarz. The 0.3
interface derives a zero-normal-trace quadratic lift for affine cell loads and
integrates the resulting degree-four residual majorant by exact moments.
The 0.4 interface selects rational outward conormal fluxes on the declared
Neumann facets and requires a separate original request.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations_with_replacement
from math import factorial, prod
from typing import Any

from ..core.budget import Budget
from ..core.codec import canonical, ingress, raw_digest
from ..core.errors import require
from .fem_certificates import _facet_conormal, _inverse, verify_geometry_and_assembly
from .rational import format_q, rational
from .thermoelastic_fem_certificates import _determinant, _dirichlet, _fields


FORMAT = "scicert-equilibrated-flux-certificate/0.1"
TENSOR_FORMAT = "scicert-equilibrated-flux-certificate/0.2"
AFFINE_LOAD_FORMAT = "scicert-equilibrated-flux-certificate/0.3"
AFFINE_LOAD_REQUEST = "scicert-equilibrated-affine-load-request/0.1"
AFFINE_LOAD_PROFILE = "equilibrated-flux-p1-affine-load/v1"
MIXED_BOUNDARY_FORMAT = "scicert-equilibrated-flux-certificate/0.4"
MIXED_BOUNDARY_REQUEST = "scicert-equilibrated-mixed-boundary-request/0.1"
MIXED_BOUNDARY_PROFILE = "equilibrated-flux-p1-mixed-boundary/v1"
_MIXED_BOUNDARY_FIELDS = ("mesh", "load", "candidate_nodal_values", "dirichlet_values", "neumann_flux", "qoi")
QOI_KIND = "cellwise-constant-energy-dual/v1"


def _dot(left, right) -> Fraction:
    return sum((a * b for a, b in zip(left, right)), Fraction(0))


def _residual_energy(points, measure, diffusion, candidate_gradient,
                     offset, scale, budget: Budget) -> Fraction:
    """Integrate |offset+scale*x-k*grad(u_h)|^2/k exactly on a simplex."""
    dimension = len(points[0])
    constant = [budget.fraction(offset[a] - diffusion * candidate_gradient[a]) for a in range(dimension)]
    sums = [sum((point[a] for point in points), Fraction(0)) for a in range(dimension)]
    first = _dot(constant, constant)
    cross = budget.fraction(2 * scale * sum(constant[a] * sums[a] for a in range(dimension)) / (dimension + 1))
    second_moment = Fraction(0)
    for a in range(dimension):
        products = sum((point[a] ** 2 for point in points), Fraction(0))
        second_moment = budget.fraction(second_moment + products + sums[a] ** 2)
    quadratic = budget.fraction(scale ** 2 * second_moment / ((dimension + 1) * (dimension + 2)))
    return budget.fraction(measure * (first + cross + quadratic) / diffusion)


def _tensor_residual_energy(points, measure, material, candidate_gradient,
                            offset, scale, budget: Budget) -> Fraction:
    """Exact ``r^T A^-1 r`` moment for the affine RT0 residual ``r``.

    Every ordered component pair is retained, including anisotropic cross
    terms.  This is exact simplex integration, not a quadrature-error model.
    """
    dimension = len(points[0])
    tensor = material.tensor
    constant = [
        budget.fraction(offset[i] - sum(tensor[i][j] * candidate_gradient[j] for j in range(dimension)))
        for i in range(dimension)
    ]
    sums = [sum((point[a] for point in points), Fraction(0)) for a in range(dimension)]
    total = Fraction(0)
    for i in range(dimension):
        for j in range(dimension):
            first = budget.fraction(constant[i] * constant[j])
            cross = budget.fraction(
                scale * (constant[i] * sums[j] + constant[j] * sums[i]) / (dimension + 1)
            )
            products = sum((point[i] * point[j] for point in points), Fraction(0))
            second = budget.fraction(
                scale ** 2 * (products + sums[i] * sums[j]) / ((dimension + 1) * (dimension + 2))
            )
            pair = budget.fraction(measure * (first + cross + second))
            total = budget.fraction(total + material.inverse[i][j] * pair)
    return total


def _affine_scalar_residual_energy(points, measure, material, candidate_gradient,
                                   offset, scale, budget: Budget) -> Fraction:
    """Exact polynomial majorant for an affine positive scalar material.

    The residual ``r=q-a(x)*grad(u_h)`` is affine, so its vertex values determine
    it everywhere.  The checked uniform lower witness gives
    ``r^T A(x)^-1 r <= |r|^2/lower`` on the closed cell.  The right-hand side is
    integrated exactly from its full quadratic simplex moments.  This is a
    rigorous reliability majorant, not a claim to integrate ``1/a(x)`` exactly.
    """
    dimension = len(points[0])
    residuals = []
    for point, coefficient in zip(points, material.vertex_values, strict=True):
        residuals.append([
            budget.fraction(offset[a] + scale * point[a] - coefficient * candidate_gradient[a])
            for a in range(dimension)
        ])
    sums = [sum((residual[a] for residual in residuals), Fraction(0)) for a in range(dimension)]
    vertex_squares = sum((_dot(residual, residual) for residual in residuals), Fraction(0))
    normalized_second_moment = budget.fraction(
        (vertex_squares + _dot(sums, sums)) / ((dimension + 1) * (dimension + 2)))
    return budget.fraction(measure * normalized_second_moment / material.coercivity_lower)


def _read_cell_load(raw, indices, budget):
    if type(raw) is str:
        return budget.fraction(rational(raw, budget.limits.input_integer_bits)), None
    record = _fields(raw, {"kind", "vertices"}, "AFFINE_LOAD_FIELDS")
    require(record["kind"] == "affine-vertex-load/v1", "AFFINE_LOAD_KIND")
    entries = record["vertices"]
    require(type(entries) is list and len(entries) == len(indices), "AFFINE_LOAD_VERTEX_IDENTITY")
    values = []
    for vertex, entry in zip(indices, entries, strict=True):
        entry = _fields(entry, {"vertex", "value"}, "AFFINE_LOAD_FIELDS")
        require(type(entry["vertex"]) is int and entry["vertex"] == vertex, "AFFINE_LOAD_VERTEX_IDENTITY")
        values.append(budget.fraction(rational(entry["value"], budget.limits.input_integer_bits)))
    return budget.fraction(sum(values, Fraction(0)) / len(indices)), values


def _lifted_residual_energy(points, measure, material, candidate_gradient, offset, scale, load, budget):
    """Integrate the quadratic flux residual in a homogeneous barycentric basis."""
    dimension = len(points[0])
    vertices = range(dimension + 1)
    material_flux = [_dot(row, candidate_gradient) for row in material.tensor]
    residuals = []
    for i, point in enumerate(points):
        gradient_flux = ([material.vertex_values[i] * entry for entry in candidate_gradient]
                         if material.is_affine else material_flux)
        residuals.append([
            budget.fraction(offset[axis] + scale * point[axis] - gradient_flux[axis])
            for axis in range(dimension)
        ])

    # div(lambda_i * (x-v_i)) = (d+1)*lambda_i - 1. Its normal trace is
    # zero on each facet. Pair the two ordered terms in the lift on lambda_i*lambda_j.
    terms = []
    for i, j in combinations_with_replacement(vertices, 2):
        if i == j:
            coefficient = residuals[i]
        else:
            lift = budget.fraction((load[j] - load[i]) / (dimension + 1))
            coefficient = [budget.fraction(residuals[i][axis] + residuals[j][axis]
                                           + lift * (points[j][axis] - points[i][axis]))
                           for axis in range(dimension)]
        weighted = ([budget.fraction(entry / material.coercivity_lower) for entry in coefficient]
                    if material.is_affine else
                    [budget.fraction(_dot(row, coefficient)) for row in material.inverse])
        terms.append(((i, j), coefficient, weighted))

    # The normalized simplex moment of a degree-four barycentric monomial
    # is d! times the product of the exponent factorials divided by (d+4)!.
    factor = budget.fraction(measure * Fraction(factorial(dimension), factorial(dimension + 4)))
    total = Fraction(0)
    for indices, left, _ in terms:
        for other, _, right in terms:
            powers = indices + other
            multiplicity = prod(factorial(powers.count(vertex)) for vertex in vertices)
            total = budget.fraction(total + multiplicity * _dot(left, right))
    return budget.fraction(factor * total)


@dataclass(frozen=True)
class EnergyDualQoI:
    offset: Fraction
    center: Fraction
    dual_norm_squared: Fraction
    dual_constant_bound: Fraction
    radius: Fraction

    @property
    def lower(self) -> Fraction:
        return self.center - self.radius

    @property
    def upper(self) -> Fraction:
        return self.center + self.radius

    def as_dict(self) -> dict[str, Any]:
        return {
            "kind": QOI_KIND,
            "semantics": "offset + sum_K integral_K dual_K^T A_K grad(u)",
            "offset": format_q(self.offset),
            "candidate_value": format_q(self.center),
            "dual_norm_squared": format_q(self.dual_norm_squared),
            "dual_constant_bound": format_q(self.dual_constant_bound),
            "output_radius": format_q(self.radius),
            "enclosure": {"lower": format_q(self.lower), "upper": format_q(self.upper)},
            "exact_solution_submitted": False,
            "dual_pde_solved": False,
        }


@dataclass(frozen=True)
class EquilibratedFluxResult:
    energy_error_squared: Fraction
    energy_error: Fraction
    elements: int
    interior_facets: int
    neumann_facets: int
    dirichlet_facets: int
    material_coercivity: Fraction
    material_witnesses: tuple[dict[str, Any], ...]
    qoi: EnergyDualQoI | None
    load_means: tuple[Fraction, ...] | None = None
    neumann_flux: tuple[tuple[tuple[int, ...], Fraction], ...] | None = None

    def as_dict(self) -> dict[str, Any]:
        # The model string describes the actual coefficient family, not whether
        # a particular SPD tensor happens to be diagonal or isotropic.
        tensor_model = bool(self.material_witnesses)
        affine_model = any(row.get("kind") == "affine-positive-scalar/v1"
                           for row in self.material_witnesses)
        report = {
            "status": "CONTINUUM_BOUND_VERIFIED",
            "model": "equilibrated-flux-p1-affine-scalar-diffusion/v1" if affine_model else
                     "equilibrated-flux-p1-tensor-diffusion/v1" if tensor_model else
                     "equilibrated-flux-p1-diffusion/v1",
            "continuum_energy_error_squared": format_q(self.energy_error_squared),
            "continuum_energy_error": format_q(self.energy_error),
            "elements": self.elements,
            "interior_facets": self.interior_facets,
            "neumann_facets": self.neumann_facets,
            "dirichlet_facets": self.dirichlet_facets,
            "flux_equilibrium_verified": True,
            "normal_continuity_verified": True,
            "boundary_conditions_verified": True,
            "material_coercivity_lower": format_q(self.material_coercivity),
            "material_witnesses": list(self.material_witnesses),
            "error_norm": "sqrt(sum_K integral_K grad(u-u_h)^T A_K(x) grad(u-u_h))" if affine_model else
                          "sqrt(sum_K integral_K grad(u-u_h)^T A_K grad(u-u_h))" if tensor_model else
                          "sqrt(sum_K integral_K diffusion_K*|grad(u-u_h)|^2)",
            "qoi": None if self.qoi is None else self.qoi.as_dict(),
            "candidate_corrected": False,
            "algebraic_system_solved": False,
            "quadrature_error": (
                "zero: exact affine-residual simplex moments; variable compliance is majorized by the checked uniform lower SPD witness"
                if affine_model else "zero: exact full affine-polynomial simplex moments"
            ),
            "scope": "Energy error for the coercive diffusion weak solution with the supplied P1 Dirichlet trace, cellwise constant load and homogeneous Neumann data. Constant SPD tensors and vertex-identified affine positive scalar coefficients are supported. Optional output bounds concern only the declared energy-dual functional. Not a pointwise bound or a coupled-continuum certificate.",
        }
        if self.load_means is not None:
            report.update(
                load_profile="cellwise-constant-or-vertex-affine/v1",
                cell_load_means=[format_q(mean) for mean in self.load_means],
                flux_lift="quadratic-zero-normal-trace/v1",
                quadrature_error=("zero: exact degree-four simplex moments of the residual majorant"
                                  if affine_model else "zero: exact degree-four simplex moments of the residual"),
                scope=("Energy bound for the declared rational mesh, cellwise affine load, P1 trace and "
                       "homogeneous Neumann data. Exact arithmetic accounts for the supplied candidate. "
                       "Physical geometry and measurement correspondence remain separate obligations."),
            )
        if self.neumann_flux is not None:
            report.update(
                status="EXACT_FINITE_WITNESSES_CHECKED",
                neumann_conormal_flux=[
                    {"vertices": list(face), "conormal_flux": format_q(value)}
                    for face, value in self.neumann_flux
                ],
                boundary_flux_convention="outward-facet-conormal/v1",
                continuum_error_established=False,
                kernel_checked=False,
                scope=("Finite source checks for the declared simplicial mesh, material, load, "
                       "mixed boundary values and energy-dual functional."),
            )
        return report


def _neumann_flux(value, required_facets, dimension, budget):
    code = "MIXED_BOUNDARY_NEUMANN_ROSTER"
    require(type(value) is list and len(value) == len(required_facets), code)
    result = {}
    for row in value:
        _fields(row, {"vertices", "conormal_flux"}, code)
        vertices = row["vertices"]
        require(type(vertices) is list and len(vertices) == dimension
                and all(type(vertex) is int for vertex in vertices), code)
        facet = tuple(sorted(vertices))
        require(facet in required_facets and facet not in result, code)
        result[facet] = budget.fraction(rational(row["conormal_flux"], budget.limits.input_integer_bits))
    return result


def verify_equilibrated_flux(value: Any, *, budget: Budget | None = None) -> EquilibratedFluxResult:
    """Verify an RT0 equilibrated flux and its computable reliability bound.

    For 0.2 certificates the flux residual uses the same checked SPD material
    objects as P1 assembly.  Interior normal continuity, prescribed Neumann
    traces, Dirichlet candidate traces and cell equilibrium are all mandatory.
    The returned energy and optional output bounds concern the actual declared
    weak problem, independently of any submitted exact solution.
    """
    budget = budget or Budget()
    require(type(value) is dict and value.get("format") in (
        FORMAT, TENSOR_FORMAT, AFFINE_LOAD_FORMAT, MIXED_BOUNDARY_FORMAT,
    ), "EQUILIBRATED_FLUX_FORMAT")
    tensor_format = value["format"] != FORMAT
    affine_load = value["format"] in (AFFINE_LOAD_FORMAT, MIXED_BOUNDARY_FORMAT)
    mixed_boundary = value["format"] == MIXED_BOUNDARY_FORMAT
    names = {"format", "mesh", "load", "candidate_nodal_values", "dirichlet_values", "flux", "energy_error_bound"}
    if tensor_format:
        names.add("qoi")
    if mixed_boundary:
        names.add("neumann_flux")
    value = _fields(value, names, "EQUILIBRATED_FLUX_FIELDS")
    mesh = value["mesh"]
    geometry = verify_geometry_and_assembly(mesh, budget=budget)
    dimension, vertices = geometry.dimension, len(mesh["vertices"])
    elements = mesh["elements"]
    require(type(value["load"]) is list and len(value["load"]) == len(elements), "LOAD_IDENTITY")
    require(type(value["flux"]) is list and len(value["flux"]) == len(elements), "FLUX_IDENTITY")
    require(type(value["candidate_nodal_values"]) is list and
            len(value["candidate_nodal_values"]) == vertices, "CANDIDATE_IDENTITY")
    loads = ([_read_cell_load(entry, indices, budget)
              for entry, indices in zip(value["load"], elements, strict=True)]
             if affine_load else [(rational(entry), None) for entry in value["load"]])
    candidate = [rational(entry) for entry in value["candidate_nodal_values"]]
    tagged = {vertex for record in mesh["boundaries"] if record["kind"] == "dirichlet/v1"
              for vertex in record["vertices"]}
    fixed = _dirichlet(value["dirichlet_values"], tagged, vertices)
    require(all(candidate[vertex] == fixed_value for vertex, fixed_value in fixed.items()),
            "DIRICHLET_CANDIDATE")

    qoi_data = value.get("qoi")
    qoi_weights = None
    qoi_offset = qoi_dual_bound = qoi_output_radius = Fraction(0)
    if qoi_data is not None:
        qoi_data = _fields(qoi_data, {"kind", "offset", "weights", "dual_constant_bound", "output_radius"},
                           "QOI_FIELDS")
        require(qoi_data["kind"] == QOI_KIND, "QOI_KIND")
        require(type(qoi_data["weights"]) is list and len(qoi_data["weights"]) == len(elements),
                "QOI_IDENTITY")
        qoi_weights = []
        for weights in qoi_data["weights"]:
            require(type(weights) is list and len(weights) == dimension, "QOI_DIMENSION")
            qoi_weights.append([rational(entry) for entry in weights])
        qoi_offset = rational(qoi_data["offset"])
        qoi_dual_bound = rational(qoi_data["dual_constant_bound"])
        qoi_output_radius = rational(qoi_data["output_radius"])
        require(qoi_dual_bound >= 0 and qoi_output_radius >= 0, "QOI_BOUND_RANGE")

    coordinates = [[rational(entry) for entry in point] for point in mesh["vertices"]]
    boundary_kind = {tuple(sorted(record["vertices"])): record["kind"] for record in mesh["boundaries"]}
    prescribed_neumann = None
    if mixed_boundary:
        required_facets = {face for face, kind in boundary_kind.items() if kind == "neumann/v1"}
        prescribed_neumann = _neumann_flux(value["neumann_flux"], required_facets, dimension, budget)
    facets: dict[tuple[int, ...], list[tuple[int, dict[int, Fraction]]]] = {}
    energy_squared = Fraction(0)
    qoi_center = qoi_offset
    qoi_norm_squared = Fraction(0)
    for element_index, (indices, material) in enumerate(zip(elements, geometry.materials)):
        budget.tick()
        points = [coordinates[index] for index in indices]
        jacobian = [[points[column + 1][row] - points[0][row] for column in range(dimension)]
                    for row in range(dimension)]
        determinant = budget.fraction(_determinant(jacobian))
        measure = determinant / (2 if dimension == 2 else 6)
        inverse = _inverse(jacobian)
        gradients = [[-sum(inverse[row][column] for row in range(dimension)) for column in range(dimension)]]
        gradients += [list(row) for row in inverse]
        flux = _fields(value["flux"][element_index], {"offset", "scale"}, "FLUX_FIELDS")
        require(type(flux["offset"]) is list and len(flux["offset"]) == dimension, "FLUX_DIMENSION")
        offset = [rational(entry) for entry in flux["offset"]]
        scale = rational(flux["scale"])
        mean, load_vertices = loads[element_index]
        require(budget.fraction(dimension * scale) == -mean, "FLUX_EQUILIBRIUM")
        candidate_gradient = [sum(candidate[indices[local]] * gradients[local][a] for local in range(dimension + 1))
                              for a in range(dimension)]
        if load_vertices is None:
            residual_energy = (_affine_scalar_residual_energy if material.is_affine else
                               _tensor_residual_energy)(
                points, measure, material, candidate_gradient, offset, scale, budget)
        else:
            residual_energy = _lifted_residual_energy(
                points, measure, material, candidate_gradient, offset, scale, load_vertices, budget)
        energy_squared = budget.fraction(energy_squared + residual_energy)

        if qoi_weights is not None:
            dual = qoi_weights[element_index]
            flux_gradient = [sum(material.tensor[i][j] * candidate_gradient[j] for j in range(dimension))
                             for i in range(dimension)]
            dual_gradient = [sum(material.tensor[i][j] * dual[j] for j in range(dimension))
                             for i in range(dimension)]
            qoi_center = budget.fraction(qoi_center + measure * _dot(dual, flux_gradient))
            qoi_norm_squared = budget.fraction(qoi_norm_squared + measure * _dot(dual, dual_gradient))

        def at(vertex):
            point = coordinates[vertex]
            return [offset[a] + scale * point[a] for a in range(dimension)]

        for opposite in range(dimension + 1):
            facet_vertices = [indices[local] for local in range(dimension + 1) if local != opposite]
            facet = tuple(sorted(facet_vertices))
            outward = _facet_conormal(points, opposite, budget)
            traces = {vertex: budget.fraction(_dot(at(vertex), outward)) for vertex in facet_vertices}
            facets.setdefault(facet, []).append((element_index, traces))

    parents = list(range(len(elements)))

    def root(index):
        while parents[index] != index:
            parents[index] = parents[parents[index]]
            index = parents[index]
        return index

    def union(left, right):
        left, right = root(left), root(right)
        if left != right:
            parents[right] = left

    neumann = 0
    for facet, records in facets.items():
        if len(records) == 2:
            (_, left), (_, right) = records
            require(all(left[vertex] + right[vertex] == 0 for vertex in facet), "FLUX_NORMAL_CONTINUITY")
            union(records[0][0], records[1][0])
        else:
            kind = boundary_kind[facet]
            if kind == "neumann/v1":
                expected = Fraction() if prescribed_neumann is None else prescribed_neumann[facet]
                require(all(entry == expected for entry in records[0][1].values()), "FLUX_NEUMANN_TRACE")
                neumann += 1

    component_dirichlet = set()
    for facet, kind in boundary_kind.items():
        if kind == "dirichlet/v1":
            component_dirichlet.add(root(facets[facet][0][0]))
    require(component_dirichlet == {root(index) for index in range(len(elements))},
            "DIRICHLET_COMPONENT_COVERAGE")
    energy_error = rational(value["energy_error_bound"])
    require(energy_error >= 0 and energy_squared <= energy_error ** 2, "CONTINUUM_ERROR_WITNESS")

    qoi = None
    if qoi_weights is not None:
        require(qoi_norm_squared <= qoi_dual_bound ** 2, "QOI_DUAL_WITNESS")
        required_radius = budget.fraction(qoi_dual_bound * energy_error)
        require(required_radius <= qoi_output_radius, "QOI_OUTPUT_WITNESS")
        qoi = EnergyDualQoI(qoi_offset, qoi_center, qoi_norm_squared, qoi_dual_bound, qoi_output_radius)

    witnesses = tuple(material.as_dict() for material in geometry.materials) if tensor_format else ()
    return EquilibratedFluxResult(
        energy_squared, energy_error, len(elements), geometry.interior_facets,
        neumann, len(mesh["boundaries"]) - neumann, geometry.material_coercivity, witnesses, qoi,
        tuple(mean for mean, _ in loads) if affine_load else None,
        None if prescribed_neumann is None else tuple(sorted(prescribed_neumann.items())),
    )


def verify_affine_load_source(source, *, requested_claim=None, budget=None):
    """Check a source packet and bind any separate request to the same problem."""
    budget = budget or Budget()
    document = ingress(source, budget.limits)
    require(type(document) is dict and document.get("format") == AFFINE_LOAD_FORMAT, "AFFINE_LOAD_FORMAT")
    result = verify_equilibrated_flux(document, budget=budget)
    report = result.as_dict()
    report["request_supplied_by_caller"] = requested_claim is not None
    if requested_claim is not None:
        raw = requested_claim if type(requested_claim) is bytes else canonical(requested_claim, budget.limits)
        request = ingress(raw, budget.limits)
        fields = ("mesh", "load", "candidate_nodal_values", "dirichlet_values", "qoi")
        require(type(request) is dict and set(request) == {*fields, "format", "energy_error_bound"},
                "AFFINE_LOAD_REQUEST_BINDING")
        expected = {"format": AFFINE_LOAD_REQUEST, "energy_error_bound": request["energy_error_bound"],
                    **{field: document[field] for field in fields}}
        require(canonical(request, budget.limits) == canonical(expected, budget.limits),
                "AFFINE_LOAD_REQUEST_BINDING")
        bound = budget.fraction(rational(request["energy_error_bound"], budget.limits.input_integer_bits))
        require(bound >= result.energy_error, "AFFINE_LOAD_REQUEST_RADIUS")
        report.update(request_sha256=raw_digest(raw), requested_energy_error_bound=format_q(bound))
    return report


def verify_mixed_boundary_source(source, *, requested_claim, budget=None):
    """Check the independently selected mixed boundary problem and its finite witness.

    The Neumann value equals flux dotted with the outward rotated edge in 2D
    or outward face cross product in 3D. This is the boundary density in
    reference-facet coordinates and avoids irrational unit normals.
    """
    budget = budget or Budget()
    limits = budget.limits
    require(type(source) is bytes and type(requested_claim) is bytes, "MIXED_BOUNDARY_ORIGINAL_BYTES")
    document = _fields(ingress(source, limits), {*_MIXED_BOUNDARY_FIELDS, "format", "energy_error_bound", "flux"},
                       "EQUILIBRATED_FLUX_FIELDS")
    request = _fields(ingress(requested_claim, limits), {*_MIXED_BOUNDARY_FIELDS, "format", "energy_error_bound"},
                      "MIXED_BOUNDARY_REQUEST_BINDING")
    require(document["format"] == MIXED_BOUNDARY_FORMAT and request["format"] == MIXED_BOUNDARY_REQUEST,
            "MIXED_BOUNDARY_FORMAT")
    expected = {**request, **{field: document[field] for field in _MIXED_BOUNDARY_FIELDS}}
    require(canonical(request, limits) == canonical(expected, limits), "MIXED_BOUNDARY_REQUEST_BINDING")
    cap = budget.fraction(rational(request["energy_error_bound"], limits.input_integer_bits))
    proposed = budget.fraction(rational(document["energy_error_bound"], limits.input_integer_bits))
    require(0 <= proposed <= cap, "MIXED_BOUNDARY_REQUEST_RADIUS")
    result = verify_equilibrated_flux(document, budget=budget)
    return {
        **result.as_dict(),
        "source_sha256": raw_digest(source),
        "request_sha256": raw_digest(requested_claim),
        "requested_energy_error_bound": format_q(cap),
    }
