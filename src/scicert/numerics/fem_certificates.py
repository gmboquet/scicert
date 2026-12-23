"""Exact geometric and assembly checks for general simplicial P1 certificates."""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from importlib.resources import files
from itertools import combinations
import json
from typing import Any

from ..core.budget import Budget
from ..core.errors import require
from .rational import format_q, rational


@lru_cache(maxsize=1)
def contract() -> dict[str, Any]:
    return json.loads(files("scicert.spec").joinpath("fem-certificates.json").read_text())


def _fields(value: Any, names: set[str]) -> dict[str, Any]:
    require(type(value) is dict and set(value) == names, "FEM_FIELDS")
    return value


def _determinant(matrix: list[list[Fraction]]) -> Fraction:
    size = len(matrix)
    require(size in {2, 3} and all(len(row) == size for row in matrix), "FEM_JACOBIAN")
    if size == 2:
        return matrix[0][0] * matrix[1][1] - matrix[0][1] * matrix[1][0]
    return (
        matrix[0][0] * (matrix[1][1] * matrix[2][2] - matrix[1][2] * matrix[2][1])
        - matrix[0][1] * (matrix[1][0] * matrix[2][2] - matrix[1][2] * matrix[2][0])
        + matrix[0][2] * (matrix[1][0] * matrix[2][1] - matrix[1][1] * matrix[2][0])
    )


def _inverse(matrix: list[list[Fraction]]) -> list[list[Fraction]]:
    determinant = _determinant(matrix)
    require(determinant != 0, "FEM_SINGULAR_JACOBIAN")
    if len(matrix) == 2:
        return [[matrix[1][1] / determinant, -matrix[0][1] / determinant], [-matrix[1][0] / determinant, matrix[0][0] / determinant]]
    return [[
        (_determinant([[(matrix[r][c] if c != column else Fraction(int(r == row))) for c in range(3)] for r in range(3)]) / determinant)
        for row in range(3)
    ] for column in range(3)]


def _facet_conormal(points, opposite: int, budget: Budget) -> tuple[Fraction, ...]:
    """Outward facet normal scaled by facet measure, independent of cell height.

    In 2D use a rotated edge, and in 3D a cross product (twice the face area).
    Only its sign depends on the opposite vertex. Thus two conforming cells
    use exactly opposite vectors on a shared facet, even at unequal heights.
    A bare barycentric gradient has the wrong, cell-dependent magnitude.
    No square root or floating normalization is required.
    """
    dimension = len(points[0])
    require(dimension in {2, 3} and len(points) == dimension + 1 and
            all(len(p) == dimension for p in points) and
            type(opposite) is int and 0 <= opposite <= dimension,
            "FEM_FACET_GEOMETRY")
    facet = sorted(point for index, point in enumerate(points) if index != opposite)
    first = [budget.fraction(b-a) for a, b in zip(facet[0], facet[1])]
    if dimension == 2:
        normal = (first[1], -first[0])
    else:
        second = [budget.fraction(b-a) for a, b in zip(facet[0], facet[2])]
        normal = tuple(budget.fraction(first[(i+1)%3]*second[(i+2)%3] -
                                       first[(i+2)%3]*second[(i+1)%3]) for i in range(3))
    apex = [budget.fraction(b-a) for a, b in zip(facet[0], points[opposite])]
    side = budget.fraction(sum((budget.fraction(n*x) for n, x in zip(normal, apex)), Fraction(0)))
    require(side != 0, "FEM_DEGENERATE_FACET")
    return tuple(-n for n in normal) if side > 0 else normal


@dataclass(frozen=True)
class TensorMaterial:
    """A constant SPD tensor or a vertex-identified affine positive scalar.

    For a constant tensor, ``coercivity_lower`` is the rigorous rational bound
    ``1 / sum(abs(inverse[i][j]))``. For an affine scalar, positive vertex
    values and ``0 < lower <= min(a_v)`` extend to the closed simplex by
    convexity; ``max(a_v) <= upper`` is the matching uniform upper witness.
    ``tensor`` is the constant tensor or the exact cell-average scalar tensor.
    No eigenvalue approximation or floating-point decomposition is involved.
    """
    tensor: tuple[tuple[Fraction, ...], ...]
    inverse: tuple[tuple[Fraction, ...], ...]
    spd_minors: tuple[Fraction, ...]
    coercivity_lower: Fraction
    vertex_ids: tuple[int, ...] | None = None
    vertex_values: tuple[Fraction, ...] | None = None
    coercivity_upper: Fraction | None = None

    @property
    def is_affine(self) -> bool:
        return self.vertex_values is not None

    def as_dict(self) -> dict[str, Any]:
        if self.is_affine:
            return {
                "kind": "affine-positive-scalar/v1",
                "vertices": [
                    {"vertex": vertex, "value": format_q(value)}
                    for vertex, value in zip(self.vertex_ids, self.vertex_values, strict=True)
                ],
                "coercivity_lower": format_q(self.coercivity_lower),
                "coercivity_upper": format_q(self.coercivity_upper),
                "coercivity_semantics": (
                    "lower * |v|^2 <= a(x) * |v|^2 <= upper * |v|^2 for every x "
                    "in the closed simplex and every real vector v"
                ),
            }
        return {
            "kind": "constant-symmetric-positive-definite-tensor/v1",
            "tensor": [[format_q(entry) for entry in row] for row in self.tensor],
            "inverse": [[format_q(entry) for entry in row] for row in self.inverse],
            "leading_principal_minors": [format_q(entry) for entry in self.spd_minors],
            "coercivity_lower": format_q(self.coercivity_lower),
            "coercivity_semantics": "v^T A v >= coercivity_lower * v^T v for every real vector v",
        }


def _material(value: Any, dimension: int, budget: Budget) -> TensorMaterial:
    if type(value) is str:
        coefficient = budget.fraction(rational(value, budget.limits.input_integer_bits))
        require(coefficient > 0, "FEM_COERCIVITY")
        tensor = tuple(tuple(coefficient if i == j else Fraction(0) for j in range(dimension))
                       for i in range(dimension))
        inverse = tuple(tuple(1 / coefficient if i == j else Fraction(0) for j in range(dimension))
                        for i in range(dimension))
        return TensorMaterial(tensor, inverse, tuple(coefficient ** k for k in range(1, dimension + 1)),
                              coefficient)
    require(type(value) is dict and "kind" in value, "FEM_MATERIAL_KIND")
    if value["kind"] == "affine-positive-scalar/v1":
        require(dimension == 2, "FEM_MATERIAL_DIMENSION")
        record = _fields(value, {"kind", "vertices", "coercivity_lower", "coercivity_upper"})
        raw_vertices = record["vertices"]
        require(type(raw_vertices) is list and len(raw_vertices) == dimension + 1,
                "FEM_MATERIAL_VERTEX_IDENTITY")
        vertex_ids, values = [], []
        for entry in raw_vertices:
            entry = _fields(entry, {"vertex", "value"})
            require(type(entry["vertex"]) is int and entry["vertex"] >= 0,
                    "FEM_MATERIAL_VERTEX_IDENTITY")
            vertex_ids.append(entry["vertex"])
            values.append(budget.fraction(rational(entry["value"], budget.limits.input_integer_bits)))
        lower = budget.fraction(rational(record["coercivity_lower"], budget.limits.input_integer_bits))
        upper = budget.fraction(rational(record["coercivity_upper"], budget.limits.input_integer_bits))
        require(0 < lower <= min(values) and max(values) <= upper, "FEM_MATERIAL_BOUNDS")
        mean = budget.fraction(sum(values, Fraction(0)) / (dimension + 1))
        tensor = tuple(tuple(mean if i == j else Fraction(0) for j in range(dimension))
                       for i in range(dimension))
        return TensorMaterial(tensor, (), (), lower, tuple(vertex_ids), tuple(values), upper)
    record = _fields(value, {"kind", "tensor"})
    require(record["kind"] == "constant-symmetric-tensor/v1", "FEM_MATERIAL_KIND")
    raw = record["tensor"]
    require(type(raw) is list and len(raw) == dimension and
            all(type(row) is list and len(row) == dimension for row in raw), "FEM_MATERIAL_DIMENSION")
    tensor = tuple(tuple(budget.fraction(rational(entry, budget.limits.input_integer_bits)) for entry in row)
                   for row in raw)
    require(all(tensor[i][j] == tensor[j][i] for i in range(dimension) for j in range(dimension)),
            "FEM_MATERIAL_SYMMETRY")
    minors = (tensor[0][0],) + tuple(
        budget.fraction(_determinant([list(row[:size]) for row in tensor[:size]]))
        for size in range(2, dimension + 1)
    )
    # Sylvester's criterion is exact for a symmetric rational matrix.
    require(all(minor > 0 for minor in minors), "FEM_COERCIVITY")
    inverse = tuple(tuple(budget.fraction(entry) for entry in row) for row in _inverse([list(row) for row in tensor]))
    inverse_entry_sum = budget.fraction(sum((abs(entry) for row in inverse for entry in row), Fraction(0)))
    require(inverse_entry_sum > 0, "FEM_COERCIVITY")
    return TensorMaterial(tensor, inverse, minors, budget.fraction(1 / inverse_entry_sum))


@dataclass(frozen=True)
class P1Stiffness:
    """Unconstrained exact stiffness in vertex order, including its nullspace.

    Boundary labels do not impose values or establish a PDE error bound.
    ``as_operator`` exports the same matrix to the existing solver checker.
    """
    n: int
    rows: tuple[int, ...]
    columns: tuple[int, ...]
    values: tuple[Fraction, ...]

    def as_operator(self) -> dict[str, Any]:
        return {
            "kind": "csr/v1", "n": self.n, "rows": list(self.rows),
            "columns": list(self.columns), "values": [format_q(v) for v in self.values],
        }


@dataclass(frozen=True)
class FEMGeometry:
    dimension: int
    elements: int
    interior_facets: int
    boundary_facets: int
    minimum_jacobian: Fraction
    assembled_nonzeros: int
    stiffness: P1Stiffness
    materials: tuple[TensorMaterial, ...]
    material_coercivity: Fraction


@dataclass(frozen=True)
class _Cell:
    vertices: tuple[int, ...]
    points: tuple[tuple[Fraction, ...], ...]
    # Barycentric coordinates are affine halfspaces: normal . x + offset >= 0.
    halfspaces: tuple[tuple[tuple[Fraction, ...], Fraction], ...]
    bounds: tuple[tuple[Fraction, Fraction], ...]


def _affine_value(halfspace, point, budget):
    normal, offset = halfspace
    return budget.fraction(sum((a * x for a, x in zip(normal, point)), offset))


def _check_intersection(left: _Cell, right: _Cell, budget: Budget) -> None:
    """Require intersection(cell A, cell B) = convex hull(shared vertex IDs).

    The intersection is a bounded polytope. Each vertex has dimension-many
    independent active planes, even for a lower-dimensional intersection.
    Enumerating these planes therefore finds every intersection vertex. The
    common face is convex and already lies in both cells; checking all vertices
    against it proves equality. Arithmetic and feasibility tests are exact.
    """
    dimension = len(left.bounds)
    shared = set(left.vertices).intersection(right.vertices)
    outside = [i for i, vertex in enumerate(left.vertices) if vertex not in shared]
    if len(shared) == dimension:
        # Full-face neighbours conform exactly when their apexes are on
        # opposite sides. This also avoids the general enumeration in grids.
        apex = next(point for vertex, point in zip(right.vertices, right.points) if vertex not in shared)
        require(_affine_value(left.halfspaces[outside[0]], apex, budget) < 0,
                "FEM_NONCONFORMING_INTERSECTION")
        return
    planes = left.halfspaces + right.halfspaces
    for active in combinations(planes, dimension):
        budget.tick()
        matrix = [list(normal) for normal, _ in active]
        determinant = budget.fraction(_determinant(matrix))
        if determinant == 0:
            continue
        inverse = _inverse(matrix)
        point = tuple(budget.fraction(sum(-row[j] * active[j][1] for j in range(dimension))) for row in inverse)
        values = [_affine_value(plane, point, budget) for plane in planes]
        if all(value >= 0 for value in values):
            require(bool(shared) and all(values[i] == 0 for i in outside),
                    "FEM_NONCONFORMING_INTERSECTION")


def _check_conformity(cells: list[_Cell], budget: Budget) -> None:
    # AABB sweep rejects spatially separated pairs cheaply. Dense configurations
    # still charge the budget for every candidate; there is no unchecked cutoff.
    active: list[_Cell] = []
    for cell in sorted(cells, key=lambda c: c.bounds[0][0]):
        remaining = []
        for previous in active:
            budget.tick()
            if previous.bounds[0][1] < cell.bounds[0][0]:
                continue
            remaining.append(previous)
            if all(a[0] <= b[1] and b[0] <= a[1] for a, b in zip(previous.bounds, cell.bounds)):
                _check_intersection(previous, cell, budget)
        remaining.append(cell)
        active = remaining


def _stiffness(n: int, entries: dict[tuple[int, int], Fraction], budget: Budget) -> P1Stiffness:
    rows, columns, values = [0], [], []
    ordered = sorted((i, j, value) for (i, j), value in entries.items() if value)
    cursor = 0
    for i in range(n):
        budget.tick()
        while cursor < len(ordered) and ordered[cursor][0] == i:
            _, j, value = ordered[cursor]
            columns.append(j)
            values.append(value)
            cursor += 1
        rows.append(len(columns))
    return P1Stiffness(n, tuple(rows), tuple(columns), tuple(values))


def verify_geometry_and_assembly(value: Any, *, budget: Budget | None = None) -> FEMGeometry:
    """Check arbitrary oriented 2D/3D conforming meshes and assemble P1 stiffness."""
    budget = budget or Budget()
    value = _fields(value, {"format", "dimension", "vertices", "elements", "diffusion", "shape_regularity", "boundaries"})
    require(value["format"] in contract()["formats"], "FEM_FORMAT")
    dimension = value["dimension"]
    require(type(dimension) is int and dimension in contract()["dimensions"], "FEM_DIMENSION")
    vertices = value["vertices"]
    require(type(vertices) is list and vertices, "FEM_VERTICES")
    coordinates = []
    for vertex in vertices:
        require(type(vertex) is list and len(vertex) == dimension, "FEM_VERTEX_DIMENSION")
        budget.tick()
        coordinates.append(tuple(budget.fraction(rational(entry, budget.limits.input_integer_bits)) for entry in vertex))
    require(len(set(coordinates)) == len(coordinates), "FEM_COINCIDENT_VERTICES")
    elements = value["elements"]
    require(type(elements) is list and elements, "FEM_ELEMENTS")
    require(type(value["diffusion"]) is list and len(value["diffusion"]) == len(elements), "FEM_DIFFUSION_IDENTITY")
    require(value["format"] != contract()["format"] or
            all(type(entry) is str for entry in value["diffusion"]), "FEM_MATERIAL_KIND")
    materials = [_material(entry, dimension, budget) for entry in value["diffusion"]]
    shape_bound = rational(value["shape_regularity"])
    require(shape_bound > 0, "FEM_SHAPE_REGULARITY")
    facets = Counter()
    assembled: dict[tuple[int, int], Fraction] = {}
    cells = []
    seen_elements = set()
    used_vertices = set()
    minimum_jacobian = None
    for indices, material in zip(elements, materials):
        budget.tick()
        require(type(indices) is list and len(indices) == dimension + 1, "FEM_ELEMENT_SIZE")
        require(all(type(index) is int and 0 <= index < len(coordinates) for index in indices), "FEM_VERTEX_REFERENCE")
        require(len(set(indices)) == len(indices), "FEM_DUPLICATE_VERTEX")
        require(material.vertex_ids is None or material.vertex_ids == tuple(indices),
                "FEM_MATERIAL_VERTEX_IDENTITY")
        element = tuple(sorted(indices))
        require(element not in seen_elements, "FEM_DUPLICATE_ELEMENT")
        seen_elements.add(element)
        used_vertices.update(indices)
        points = [coordinates[index] for index in indices]
        jacobian = [[points[column + 1][row] - points[0][row] for column in range(dimension)] for row in range(dimension)]
        determinant = budget.fraction(_determinant(jacobian))
        require(determinant > 0, "FEM_INVERTED_OR_DEGENERATE_ELEMENT")
        minimum_jacobian = determinant if minimum_jacobian is None else min(minimum_jacobian, determinant)
        diameter_squared = max(sum((points[i][axis] - points[j][axis]) ** 2 for axis in range(dimension)) for i, j in combinations(range(dimension + 1), 2))
        require(diameter_squared ** dimension <= shape_bound ** 2 * determinant ** 2, "FEM_SHAPE_REGULARITY")
        inverse = _inverse(jacobian)
        gradients = [[-sum(inverse[row][column] for row in range(dimension)) for column in range(dimension)]]
        # grad_x phi_i = J^{-T} grad_reference phi_i. For i > 0 this
        # is ROW i-1 of J^{-1}, not a column. Axis-aligned cells hide the bug.
        gradients += [list(row) for row in inverse]
        require(all(sum(gradient[axis] for gradient in gradients) == 0 for axis in range(dimension)), "FEM_PARTITION_OF_UNITY")
        halfspaces = tuple((tuple(gradient), budget.fraction(Fraction(int(i == 0)) - sum(g * x for g, x in zip(gradient, points[0])))) for i, gradient in enumerate(gradients))
        cells.append(_Cell(tuple(indices), tuple(points), halfspaces,
                           tuple((min(p[a] for p in points), max(p[a] for p in points)) for a in range(dimension))))
        factorial = 2 if dimension == 2 else 6
        measure = determinant / factorial
        for local_i, global_i in enumerate(indices):
            for local_j, global_j in enumerate(indices):
                energy_density = sum(
                    gradients[local_i][a] * material.tensor[a][b] * gradients[local_j][b]
                    for a in range(dimension) for b in range(dimension)
                )
                entry = budget.fraction(measure * energy_density)
                assembled[global_i, global_j] = budget.fraction(assembled.get((global_i, global_j), Fraction(0)) + entry)
        for facet in combinations(sorted(indices), dimension):
            facets[facet] += 1
    require(all(count in {1, 2} for count in facets.values()), "FEM_NONCONFORMING_FACET")
    require(used_vertices == set(range(len(coordinates))), "FEM_UNUSED_VERTEX")
    _check_conformity(cells, budget)
    declared = value["boundaries"]
    require(type(declared) is list, "FEM_BOUNDARIES")
    boundary = {facet for facet, count in facets.items() if count == 1}
    seen = set()
    for record in declared:
        record = _fields(record, {"vertices", "kind", "unit"})
        require(record["kind"] in contract()["boundary_conditions"], "FEM_BOUNDARY_KIND")
        require(type(record["unit"]) is list and len(record["unit"]) == 7, "FEM_BOUNDARY_UNIT")
        require(all(type(exponent) is int for exponent in record["unit"]), "FEM_BOUNDARY_UNIT")
        require(type(record["vertices"]) is list and len(record["vertices"]) == dimension and
                all(type(index) is int and 0 <= index < len(coordinates) for index in record["vertices"]) and
                len(set(record["vertices"])) == dimension, "FEM_BOUNDARY_IDENTITY")
        facet = tuple(sorted(record["vertices"]))
        require(facet in boundary and facet not in seen, "FEM_BOUNDARY_IDENTITY")
        seen.add(facet)
    require(seen == boundary, "FEM_BOUNDARY_COVERAGE")
    stiffness = _stiffness(len(coordinates), assembled, budget)
    return FEMGeometry(dimension, len(elements), sum(count == 2 for count in facets.values()), len(boundary),
                       minimum_jacobian, len(stiffness.values), stiffness, tuple(materials),
                       min(material.coercivity_lower for material in materials))
