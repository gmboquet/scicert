"""Mesh-assembled P1 operators for steady two-way thermoelastic weak systems."""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from ..core.budget import Budget
from ..core.errors import require
from .fem_certificates import verify_geometry_and_assembly
from .rational import format_q, rational
from .thermoelastic_certificates import TWO_WAY_FORMAT, TwoWayThermoelasticResult, verify_twoway_thermoelastic


FORMAT = "scicert-thermoelastic-fem-certificate/0.1"


def _fields(value: Any, names: set[str], code: str) -> dict[str, Any]:
    require(type(value) is dict and set(value) == names, code)
    return value


def _determinant(matrix: list[list[Fraction]]) -> Fraction:
    if len(matrix) == 2:
        return matrix[0][0] * matrix[1][1] - matrix[0][1] * matrix[1][0]
    return (
        matrix[0][0] * (matrix[1][1] * matrix[2][2] - matrix[1][2] * matrix[2][1])
        - matrix[0][1] * (matrix[1][0] * matrix[2][2] - matrix[1][2] * matrix[2][0])
        + matrix[0][2] * (matrix[1][0] * matrix[2][1] - matrix[1][1] * matrix[2][0])
    )


def _csr(n: int, entries: dict[tuple[int, int], Fraction], budget: Budget) -> dict[str, Any]:
    rows, columns, values = [0], [], []
    for i in range(n):
        budget.tick()
        for j in range(n):
            value = entries.get((i, j), Fraction(0))
            if value:
                columns.append(j)
                values.append(format_q(value))
        rows.append(len(columns))
    return {"kind": "csr/v1", "n": n, "rows": rows, "columns": columns, "values": values}


def _dense(rows: int, columns: int, entries: dict[tuple[int, int], Fraction]) -> dict[str, Any]:
    return {
        "rows": rows,
        "columns": columns,
        "values": [[format_q(entries.get((i, j), Fraction(0))) for j in range(columns)] for i in range(rows)],
    }


def _full_stiffness(geometry) -> dict[tuple[int, int], Fraction]:
    matrix = geometry.stiffness
    return {
        (i, matrix.columns[k]): matrix.values[k]
        for i in range(matrix.n) for k in range(matrix.rows[i], matrix.rows[i + 1])
    }


def _consistent_mass(mesh: dict[str, Any], budget: Budget) -> dict[tuple[int, int], Fraction]:
    """Assemble exact P1 mass entries on the already geometry-checked mesh."""
    dimension = mesh["dimension"]
    coordinates = [[rational(entry) for entry in point] for point in mesh["vertices"]]
    factorial = 2 if dimension == 2 else 6
    mass: dict[tuple[int, int], Fraction] = {}
    for indices in mesh["elements"]:
        budget.tick()
        points = [coordinates[index] for index in indices]
        jacobian = [[points[column + 1][row] - points[0][row] for column in range(dimension)]
                    for row in range(dimension)]
        measure = budget.fraction(_determinant(jacobian) / factorial)
        unit = budget.fraction(measure / ((dimension + 1) * (dimension + 2)))
        for local_i, global_i in enumerate(indices):
            for local_j, global_j in enumerate(indices):
                entry = unit * (2 if local_i == local_j else 1)
                mass[global_i, global_j] = budget.fraction(mass.get((global_i, global_j), Fraction(0)) + entry)
    return mass


def _dirichlet(value: Any, expected: set[int], vertices: int) -> dict[int, Fraction]:
    require(type(value) is list, "DIRICHLET_RECORDS")
    result = {}
    for record in value:
        record = _fields(record, {"vertex", "value"}, "DIRICHLET_FIELDS")
        vertex = record["vertex"]
        require(type(vertex) is int and 0 <= vertex < vertices and vertex not in result,
                "DIRICHLET_IDENTITY")
        result[vertex] = rational(record["value"])
    require(set(result) == expected, "DIRICHLET_COVERAGE")
    return result


def _nodal_load(value: Any, vertices: int) -> list[Fraction]:
    require(type(value) is list and len(value) == vertices, "NODAL_LOAD_IDENTITY")
    return [rational(entry) for entry in value]


@dataclass(frozen=True)
class FEMTwoWayThermoelasticResult:
    result: TwoWayThermoelasticResult
    assembled_certificate: dict[str, Any]
    free_vertices: tuple[int, ...]
    interface_vertices: tuple[int, ...]

    def as_dict(self) -> dict[str, Any]:
        output = self.result.as_dict()
        output["model"] = "two-way-p1-thermoelastic/v1"
        output.update({
            "mesh_geometry_verified": True,
            "assembly_verified": True,
            "free_vertices": list(self.free_vertices),
            "interface_vertices": list(self.interface_vertices),
            "assembled_certificate": self.assembled_certificate,
            "coupling_interpretation": "Exact consistent-P1-mass coupling on the shared constrained mesh; no continuum error estimate.",
        })
        return output


def verify_thermoelastic_fem(value: Any, *, budget: Budget | None = None) -> FEMTwoWayThermoelasticResult:
    """Build and verify the constrained discrete system from mesh-level data.

    If M is the consistent P1 mass and S selects interface temperatures, the
    coupling matrices are G=gamma*M_FF and C=beta*M_FF*S^T.  Known Dirichlet
    contributions are moved to the right-hand side, including feedback from
    fixed mechanical values.  The general two-way checker then verifies the
    submitted external candidate against these assembled operators.
    """
    budget = budget or Budget()
    value = _fields(value, {
        "format", "thermal_mesh", "mechanical_mesh", "thermal_dirichlet", "mechanical_dirichlet",
        "thermal_nodal_load", "mechanical_nodal_load", "interface_vertices", "coupling_coefficients",
        "candidate", "stability", "norm_bounds", "residual_bounds",
    }, "THERMOELASTIC_FEM_FIELDS")
    require(value["format"] == FORMAT, "THERMOELASTIC_FEM_FORMAT")
    thermal_mesh = value["thermal_mesh"]
    mechanical_mesh = value["mechanical_mesh"]
    thermal_geometry = verify_geometry_and_assembly(thermal_mesh, budget=budget)
    mechanical_geometry = verify_geometry_and_assembly(mechanical_mesh, budget=budget)
    geometry_keys = ("format", "dimension", "vertices", "elements", "shape_regularity", "boundaries")
    require(all(thermal_mesh[key] == mechanical_mesh[key] for key in geometry_keys), "SHARED_MESH_IDENTITY")

    vertices = len(thermal_mesh["vertices"])
    tagged = {vertex for record in thermal_mesh["boundaries"] if record["kind"] == "dirichlet/v1"
              for vertex in record["vertices"]}
    thermal_fixed = _dirichlet(value["thermal_dirichlet"], tagged, vertices)
    mechanical_fixed = _dirichlet(value["mechanical_dirichlet"], tagged, vertices)
    free = tuple(vertex for vertex in range(vertices) if vertex not in tagged)
    require(bool(free), "NO_FREE_DEGREES_OF_FREEDOM")
    free_index = {vertex: index for index, vertex in enumerate(free)}
    interface = value["interface_vertices"]
    require(type(interface) is list and interface and
            all(type(vertex) is int and vertex in free_index for vertex in interface) and
            len(set(interface)) == len(interface), "INTERFACE_VERTEX_IDENTITY")

    thermal_load = _nodal_load(value["thermal_nodal_load"], vertices)
    mechanical_load = _nodal_load(value["mechanical_nodal_load"], vertices)
    coefficients = _fields(value["coupling_coefficients"], {"thermal_feedback", "thermal_load"},
                           "COUPLING_COEFFICIENT_FIELDS")
    gamma = rational(coefficients["thermal_feedback"])
    beta = rational(coefficients["thermal_load"])

    thermal_full = _full_stiffness(thermal_geometry)
    mechanical_full = _full_stiffness(mechanical_geometry)
    mass = _consistent_mass(thermal_mesh, budget=budget)
    n = len(free)
    thermal_operator = _csr(n, {(free_index[i], free_index[j]): value
                                for (i, j), value in thermal_full.items() if i in free_index and j in free_index}, budget)
    mechanical_operator = _csr(n, {(free_index[i], free_index[j]): value
                                   for (i, j), value in mechanical_full.items() if i in free_index and j in free_index}, budget)

    thermal_rhs, mechanical_rhs = [], []
    for i in free:
        thermal_base = thermal_load[i] - sum(thermal_full.get((i, j), Fraction(0)) * fixed
                                              for j, fixed in thermal_fixed.items())
        fixed_feedback = sum(mass.get((i, j), Fraction(0)) * fixed
                             for j, fixed in mechanical_fixed.items())
        thermal_rhs.append(format_q(budget.fraction(thermal_base + gamma * fixed_feedback)))
        mechanical_rhs.append(format_q(budget.fraction(mechanical_load[i] -
            sum(mechanical_full.get((i, j), Fraction(0)) * fixed for j, fixed in mechanical_fixed.items()))))

    transfer_entries = {(row, free_index[vertex]): Fraction(1) for row, vertex in enumerate(interface)}
    load_entries = {(free_index[i], row): budget.fraction(beta * mass.get((i, vertex), Fraction(0)))
                    for i in free for row, vertex in enumerate(interface)}
    feedback_entries = {(free_index[i], free_index[j]): budget.fraction(gamma * mass.get((i, j), Fraction(0)))
                        for i in free for j in free}
    assembled = {
        "format": TWO_WAY_FORMAT,
        "thermal": {"operator": thermal_operator, "rhs": thermal_rhs},
        "mechanical": {"operator": mechanical_operator, "rhs": mechanical_rhs},
        "transfer": _dense(len(interface), n, transfer_entries),
        "thermal_load": _dense(n, len(interface), load_entries),
        "thermal_feedback": _dense(n, n, feedback_entries),
        "candidate": value["candidate"],
        "stability": value["stability"],
        "norm_bounds": value["norm_bounds"],
        "residual_bounds": value["residual_bounds"],
    }
    result = verify_twoway_thermoelastic(assembled, budget=budget)
    return FEMTwoWayThermoelasticResult(result, assembled, free, tuple(interface))
