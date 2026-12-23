"""Exact geometric containment and measure coverage for nested simplicial meshes.

Both meshes are fully checked by the existing conforming P1 geometry checker.
This module adds no PDE interpolation, prolongation, convergence, or physical
qualification claim.
"""
from __future__ import annotations

from copy import deepcopy
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from ..core.budget import Budget
from ..core.errors import require
from .csr import CSR
from .fem_certificates import _determinant, _inverse, verify_geometry_and_assembly
from .rational import format_q, rational
from .spd import exact_solve, residual_bound


FEM_REFINEMENT_FORMAT = "scicert-fem-refinement/0.1"
FEM_REFINEMENT_PROFILE = "fem-refinement/v1"
_MAX_PARENT_ELEMENTS = 128
_MAX_CHILD_ELEMENTS = 4096
_MAX_VERTICES = 8192


@dataclass(frozen=True)
class VerifiedRefinement:
    """Checked refinement plus internal geometry needed by mesh-transfer contracts."""
    outcome: dict[str, Any]
    document: dict[str, Any]
    parent_geometry: Any
    child_geometry: Any
    parent_points: tuple[tuple[Fraction, ...], ...]
    child_points: tuple[tuple[Fraction, ...], ...]
    parents: tuple[dict[str, Any], ...]
    children: tuple[dict[str, Any], ...]
    assignments: tuple[dict[str, Any], ...]


def _fields(value: Any, names: set[str], code: str = "REFINEMENT_FIELDS") -> dict[str, Any]:
    require(type(value) is dict and set(value) == names, code)
    return value


def _resource_shape(value: Any, *, parent: bool) -> None:
    code = "REFINEMENT_PARENT_FIELDS" if parent else "REFINEMENT_CHILD_FIELDS"
    value = _fields(value, {
        "format", "dimension", "vertices", "elements", "diffusion",
        "shape_regularity", "boundaries",
    }, code)
    vertices, elements = value["vertices"], value["elements"]
    require(type(vertices) is list and 0 < len(vertices) <= _MAX_VERTICES,
            "RESOURCE_LIMIT", "Refinement mesh vertex count exceeds the profile limit")
    maximum = _MAX_PARENT_ELEMENTS if parent else _MAX_CHILD_ELEMENTS
    require(type(elements) is list and 0 < len(elements) <= maximum,
            "RESOURCE_LIMIT", "Refinement mesh element count exceeds the profile limit")


def _points(value: dict[str, Any], dimension: int, budget: Budget) -> list[tuple[Fraction, ...]]:
    points = []
    for vertex in value["vertices"]:
        budget.tick()
        points.append(tuple(budget.fraction(rational(entry, budget.limits.input_integer_bits))
                            for entry in vertex))
    require(all(len(point) == dimension for point in points), "REFINEMENT_DIMENSION")
    return points


def _cell_geometry(indices: list[int], points: list[tuple[Fraction, ...]], dimension: int,
                   budget: Budget) -> dict[str, Any]:
    budget.tick()
    vertices = [points[index] for index in indices]
    jacobian = [[vertices[column + 1][row] - vertices[0][row]
                 for column in range(dimension)] for row in range(dimension)]
    determinant = budget.fraction(_determinant(jacobian))
    inverse = [[budget.fraction(entry) for entry in row] for row in _inverse(jacobian)]
    factorial = 2 if dimension == 2 else 6
    return {
        "origin": vertices[0],
        "inverse": inverse,
        "measure": budget.fraction(determinant / factorial),
        "bounds": tuple((min(point[axis] for point in vertices),
                         max(point[axis] for point in vertices)) for axis in range(dimension)),
    }


def _barycentric(point: tuple[Fraction, ...], cell: dict[str, Any], dimension: int,
                 budget: Budget) -> tuple[Fraction, ...]:
    budget.tick()
    displacement = [budget.fraction(point[row] - cell["origin"][row]) for row in range(dimension)]
    upper = tuple(budget.fraction(sum((cell["inverse"][row][column] * displacement[column]
                                       for column in range(dimension)), Fraction(0)))
                  for row in range(dimension))
    return (budget.fraction(1 - sum(upper, Fraction(0))),) + upper


def _verify_refinement(value: Any, *, budget: Budget | None = None) -> VerifiedRefinement:
    """Verify geometry while retaining checked data for dependent contracts."""
    budget = budget or Budget()
    value = _fields(value, {"format", "parent", "child"})
    require(value["format"] == FEM_REFINEMENT_FORMAT, "REFINEMENT_FORMAT")
    _resource_shape(value["parent"], parent=True)
    _resource_shape(value["child"], parent=False)

    # One budget covers nested geometry, conformity, containment and coverage.
    parent_geometry = verify_geometry_and_assembly(value["parent"], budget=budget)
    child_geometry = verify_geometry_and_assembly(value["child"], budget=budget)
    dimension = parent_geometry.dimension
    require(child_geometry.dimension == dimension, "REFINEMENT_DIMENSION")

    parent_points = _points(value["parent"], dimension, budget)
    child_points = _points(value["child"], dimension, budget)
    parents = [_cell_geometry(indices, parent_points, dimension, budget)
               for indices in value["parent"]["elements"]]
    children = [_cell_geometry(indices, child_points, dimension, budget)
                for indices in value["child"]["elements"]]
    coverage = [Fraction(0) for _ in parents]
    assignments = []

    for child_index, child in enumerate(children):
        containing = []
        for parent_index, parent in enumerate(parents):
            budget.tick()
            # Disjoint axis-aligned bounding boxes cannot contain any vertex.
            if any(child["bounds"][axis][1] < parent["bounds"][axis][0] or
                   parent["bounds"][axis][1] < child["bounds"][axis][0]
                   for axis in range(dimension)):
                continue
            contained = True
            for vertex_index in value["child"]["elements"][child_index]:
                barycentric = _barycentric(child_points[vertex_index], parent, dimension, budget)
                if any(coordinate < 0 for coordinate in barycentric):
                    contained = False
                    break
            if contained:
                containing.append(parent_index)
        require(len(containing) == 1, "REFINEMENT_CONTAINMENT",
                "Each positive-measure child cell must have exactly one containing parent cell")
        parent_index = containing[0]
        coverage[parent_index] = budget.fraction(coverage[parent_index] + child["measure"])
        assignments.append({"child_element": child_index, "parent_element": parent_index,
                            "measure": child["measure"]})

    parent_coverage = []
    for parent_index, parent in enumerate(parents):
        budget.tick()
        require(coverage[parent_index] == parent["measure"], "REFINEMENT_COVERAGE",
                "Exact child measure must cover every parent cell")
        parent_coverage.append({
            "parent_element": parent_index,
            "parent_measure": parent["measure"],
            "child_measure_sum": coverage[parent_index],
            "child_elements": [entry["child_element"] for entry in assignments
                               if entry["parent_element"] == parent_index],
        })

    outcome = {
        "status": "GEOMETRIC_REFINEMENT_VERIFIED",
        "profile": FEM_REFINEMENT_PROFILE,
        "dimension": dimension,
        "parent_elements": len(parents),
        "child_elements": len(children),
        "assignments": assignments,
        "parent_coverage": parent_coverage,
        "total_parent_measure": format_q(sum((cell["measure"] for cell in parents), Fraction(0))),
        "total_child_measure": format_q(sum((cell["measure"] for cell in children), Fraction(0))),
        "geometry_checker": "scicert.numerics.fem_certificates.verify_geometry_and_assembly",
        "lean_theorems": [
            "SciCert.FEM.SimplexIntegration.Cell.covector_ge_of_vertices",
            "SciCert.FEM.SimplexIntegration.SeparatedMesh.aedisjoint",
            "SciCert.FEM.SimplexIntegration.SeparatedMesh.volume_sum",
        ],
        "coverage_semantics": "Child cells are contained in exactly one parent cell, are pairwise non-overlapping, and cover each parent up to Lebesgue-null boundaries by exact measure equality.",
        "native_replay_scope": "Existing mesh-library theorems support the geometric argument; this public per-input refinement route has no original-byte native replay adapter.",
        "resource_profile": {
            "maximum_parent_elements": _MAX_PARENT_ELEMENTS,
            "maximum_child_elements": _MAX_CHILD_ELEMENTS,
            "maximum_vertices_per_mesh": _MAX_VERTICES,
            "rational_input_max_bits": budget.limits.input_integer_bits,
            "capacity_qualification": "NOT_ESTABLISHED",
        },
        "not_established": [
            "PDE interpolation prolongation or mesh transfer",
            "material or physical boundary correspondence",
            "approximation accuracy or convergence rate",
            "physical domain adequacy or empirical validation",
            "public original-byte native refinement replay",
            "independent review production admission or measured capacity",
        ],
        "qualification_status": "NOT_QUALIFIED",
    }
    return VerifiedRefinement(
        outcome, value, parent_geometry, child_geometry, tuple(parent_points), tuple(child_points),
        tuple(parents), tuple(children), tuple(assignments),
    )


def verify_fem_refinement(value: Any, *, budget: Budget | None = None) -> dict[str, Any]:
    """Verify exact a.e. geometric coverage of a parent mesh by a child mesh.

    Vertex containment in an affine simplex is checked in exact barycentric
    coordinates. Convexity extends it to the whole child cell. The nested FEM
    checks establish positive measures and pairwise non-overlap; exact per-parent
    measure sums then exclude both gaps and double coverage almost everywhere.
    """
    return _verify_refinement(value, budget=budget).outcome


def midpoint_refinement(parent: dict[str, Any], *, budget: Budget | None = None) -> dict[str, Any]:
    """Build a conforming four-way split of each P1 triangle, preserving boundary tags.

    The returned child mesh can be supplied to verify_fem_refinement.
    Piecewise constant materials are copied per child. An affine scalar is
    interpolated separately on each parent, including across material jumps.
    """
    work = budget or Budget()
    _resource_shape(parent, parent=True)
    require(parent["dimension"] == 2, "REFINEMENT_DIMENSION")
    verify_geometry_and_assembly(parent, budget=work)
    vertices = [list(point) for point in parent["vertices"]]
    midpoints = {}

    def average(x, y):
        bits = work.limits.input_integer_bits
        return format_q(work.fraction((rational(x, bits) + rational(y, bits)) / 2))

    def midpoint(i, j):
        edge = tuple(sorted((i, j)))
        if edge not in midpoints:
            midpoints[edge] = len(vertices)
            vertices.append([average(x, y) for x, y in zip(vertices[i], vertices[j], strict=True)])
        return midpoints[edge]

    elements, materials, boundaries = [], [], []
    for (a, b, c), material in zip(parent["elements"], parent["diffusion"], strict=True):
        ab, bc, ca = midpoint(a, b), midpoint(b, c), midpoint(c, a)
        children = ([a, ab, ca], [ab, b, bc], [ca, bc, c], [ab, bc, ca])
        elements.extend(children)
        if isinstance(material, dict) and material["kind"] == "affine-positive-scalar/v1":
            values = {v["vertex"]: v["value"] for v in material["vertices"]}
            for i, j, k in ((a, b, ab), (b, c, bc), (c, a, ca)):
                values[k] = average(values[i], values[j])
            for cell in children:
                samples = [{"vertex": i, "value": values[i]} for i in cell]
                materials.append({**material, "vertices": samples})
        else:
            materials.extend(deepcopy(material) for _ in children)
    for face in parent["boundaries"]:
        i, j = face["vertices"]
        m = midpoint(i, j)
        for edge in ([i, m], [m, j]):
            boundaries.append({**deepcopy(face), "vertices": edge})
    child = {**parent, "vertices": vertices, "elements": elements,
             "diffusion": materials, "boundaries": boundaries}
    _resource_shape(child, parent=False)
    verify_geometry_and_assembly(child, budget=work)
    return child


def solve_p1_diffusion(mesh, loads, *, budget: Budget | None = None):
    """Solve a small conforming P1 problem with homogeneous boundary data.

    Supply one rational load string per simplex, constant on that cell.
    Dirichlet values and Neumann fluxes are zero. The residual is checked
    on free nodes only. No continuum error bound follows from this solve.
    """
    work = budget or Budget()
    _resource_shape(mesh, parent=False)
    geometry = verify_geometry_and_assembly(mesh, budget=work)
    stiffness = geometry.stiffness
    require(type(loads) in (tuple, list) and len(loads) == geometry.elements, "P1_CELL_LOADS")
    require(all(face["kind"] in ("dirichlet/v1", "neumann/v1") for face in mesh["boundaries"]),
            "P1_BOUNDARY_KIND")
    fixed = {i for face in mesh["boundaries"] if face["kind"] == "dirichlet/v1"
             for i in face["vertices"]}
    require(fixed, "P1_DIRICHLET_REQUIRED")
    free = [i for i in range(stiffness.n) if i not in fixed]
    require(len(free) <= 64, "UNSUPPORTED_EXACT_SOLVE_SIZE")
    lookup = {i: j for j, i in enumerate(free)}
    rhs = [Fraction()] * len(free)
    points = _points(mesh, geometry.dimension, work)
    for cell, load in zip(mesh["elements"], loads, strict=True):
        volume = _cell_geometry(cell, points, geometry.dimension, work)["measure"]
        value = work.fraction(rational(load, work.limits.input_integer_bits))
        moment = work.fraction(value * volume / len(cell))
        for vertex in cell:
            if vertex in lookup:
                j = lookup[vertex]
                rhs[j] = work.fraction(rhs[j] + moment)
    trial = ["0/1"] * stiffness.n
    if free:
        rows, columns, values = [0], [], []
        for i in free:
            for k in range(stiffness.rows[i], stiffness.rows[i + 1]):
                j = stiffness.columns[k]
                if j in lookup:
                    columns.append(lookup[j])
                    values.append(format_q(stiffness.values[k]))
            rows.append(len(columns))
        operator = CSR(len(free), rows, columns, values, work)
        solution = exact_solve(operator, rhs)
        residual_bound(operator, solution, rhs, Fraction())
        for i, value in zip(free, solution, strict=True):
            trial[i] = format_q(value)
    return trial, [{"vertex": i, "value": "0/1"} for i in sorted(fixed)]
