"""Exact P1/RT0-derived conservation on two-component nonmatching interfaces.

The retained bounded profile handles oriented line-segment facets in 2D, each
attached to one positively oriented triangle with exact P1/RT0 constitutive and
load identities. It recomputes positive-length collinear overlaps and derives
integrated outward exchanges from the declared reference RT0 field. Complete
partitions, per-overlap mass/energy closure and component budgets remain exact.
This is finite evidence for the declared discrete fields, not general FEM or
continuum physical validation.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from ..core.budget import Budget
from ..core.errors import require
from .rational import format_q, rational


MULTISCALE_TRANSFER_FORMAT = "scicert-multiscale-transfer/0.2"
MULTISCALE_TRANSFER_PROFILE = "multiscale-transfer/v2"
_MAX_FACETS_PER_COMPONENT = 128
_MAX_EXCHANGES = 4096
_QUANTITIES = ("mass", "energy")


@dataclass(frozen=True)
class _Facet:
    points: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]
    direction: tuple[Fraction, Fraction]
    length_squared: Fraction


@dataclass(frozen=True)
class _RT0Cell:
    points: tuple[tuple[Fraction, Fraction], ...]
    candidate: tuple[Fraction, Fraction, Fraction]
    diffusion: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]
    constant: tuple[Fraction, Fraction]
    drift: Fraction
    load: Fraction
    energy_per_mass: Fraction
    full_facet_outflow: Fraction


def _fields(value: Any, names: set[str], code: str) -> dict[str, Any]:
    require(type(value) is dict and set(value) == names, code)
    return value


def _number(value: Any, budget: Budget) -> Fraction:
    return budget.fraction(rational(value, budget.limits.input_integer_bits))


def _point(value: Any, budget: Budget) -> tuple[Fraction, Fraction]:
    require(type(value) is list and len(value) == 2, "MULTISCALE_POINT")
    x, y = (_number(entry, budget) for entry in value)
    return x, y


def _subtract(left: tuple[Fraction, Fraction], right: tuple[Fraction, Fraction],
              budget: Budget) -> tuple[Fraction, Fraction]:
    return (budget.fraction(left[0] - right[0]), budget.fraction(left[1] - right[1]))


def _cross(left: tuple[Fraction, Fraction], right: tuple[Fraction, Fraction],
           budget: Budget) -> Fraction:
    return budget.fraction(left[0] * right[1] - left[1] * right[0])


def _facet(value: Any, budget: Budget) -> _Facet:
    value = _fields(value, {"vertices"}, "MULTISCALE_FACET_FIELDS")
    require(type(value["vertices"]) is list and len(value["vertices"]) == 2,
            "MULTISCALE_FACET_VERTICES")
    first, second = (_point(entry, budget) for entry in value["vertices"])
    direction = _subtract(second, first, budget)
    length_squared = budget.fraction(direction[0] ** 2 + direction[1] ** 2)
    require(length_squared > 0, "MULTISCALE_DEGENERATE_FACET")
    return _Facet((first, second), direction, length_squared)


def _budget(value: Any, budget: Budget) -> dict[str, Fraction]:
    value = _fields(value, {"production", "consumption", "storage", "other_outflow"},
                    "MULTISCALE_BUDGET_FIELDS")
    return {name: _number(raw, budget) for name, raw in value.items()}


def _diffusion(value: Any, budget: Budget) -> tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]:
    value = _fields(value, {"kind", "tensor"}, "MULTISCALE_DIFFUSION_FIELDS")
    require(value["kind"] == "constant-symmetric-tensor/v1", "MULTISCALE_DIFFUSION_KIND")
    require(type(value["tensor"]) is list and len(value["tensor"]) == 2 and
            all(type(row) is list and len(row) == 2 for row in value["tensor"]),
            "MULTISCALE_DIFFUSION_TENSOR")
    tensor = tuple(tuple(_number(entry, budget) for entry in row) for row in value["tensor"])
    determinant = budget.fraction(tensor[0][0] * tensor[1][1] - tensor[0][1] * tensor[1][0])
    require(tensor[0][1] == tensor[1][0] and tensor[0][0] > 0 and determinant > 0,
            "MULTISCALE_DIFFUSION_SPD")
    return tensor


def _rt0_cell(value: Any, facet: _Facet, budget: Budget) -> _RT0Cell:
    value = _fields(value, {
        "vertices", "candidate_nodal_values", "diffusion", "rt0_flux", "load",
        "energy_per_mass",
    }, "MULTISCALE_RT0_CELL_FIELDS")
    require(type(value["vertices"]) is list and len(value["vertices"]) == 3,
            "MULTISCALE_RT0_CELL_VERTICES")
    points = tuple(_point(entry, budget) for entry in value["vertices"])
    require((points[:2] == facet.points or points[:2] == facet.points[::-1]),
            "MULTISCALE_RT0_INTERFACE_IDENTITY")
    require(type(value["candidate_nodal_values"]) is list and
            len(value["candidate_nodal_values"]) == 3, "MULTISCALE_CANDIDATE_IDENTITY")
    candidate = tuple(_number(entry, budget) for entry in value["candidate_nodal_values"])
    diffusion = _diffusion(value["diffusion"], budget)
    flux = _fields(value["rt0_flux"], {"constant", "drift"}, "MULTISCALE_RT0_FLUX_FIELDS")
    constant = _point(flux["constant"], budget)
    drift = _number(flux["drift"], budget)
    load = _number(value["load"], budget)
    energy_per_mass = _number(value["energy_per_mass"], budget)

    first_edge = _subtract(points[1], points[0], budget)
    second_edge = _subtract(points[2], points[0], budget)
    determinant = budget.fraction(_cross(first_edge, second_edge, budget))
    require(determinant > 0, "MULTISCALE_RT0_CELL_ORIENTATION")
    first = budget.fraction(candidate[1] - candidate[0])
    second = budget.fraction(candidate[2] - candidate[0])
    gradient = (
        budget.fraction((first * second_edge[1] - second * first_edge[1]) / determinant),
        budget.fraction((second * first_edge[0] - first * second_edge[0]) / determinant),
    )
    material_gradient = (
        budget.fraction(diffusion[0][0] * gradient[0] + diffusion[0][1] * gradient[1]),
        budget.fraction(diffusion[1][0] * gradient[0] + diffusion[1][1] * gradient[1]),
    )
    transported_constant = (
        budget.fraction(first_edge[0] * constant[0] + second_edge[0] * constant[1]),
        budget.fraction(first_edge[1] * constant[0] + second_edge[1] * constant[1]),
    )
    require(drift == 0 and transported_constant == tuple(
        budget.fraction(determinant * entry) for entry in material_gradient),
        "MULTISCALE_RT0_CONSTITUTIVE",
        "The retained profile requires exact constant physical RT0 flux equal to diffusion times the P1 gradient")
    require(budget.fraction(determinant * load + 2 * drift) == 0,
            "MULTISCALE_RT0_EQUILIBRIUM")
    # Bottom reference facet 2 is exactly cell edge p0 -> p1. Its integrated
    # physical RT0 outward flux is -constant[1] by Cell.rt0_facetIntegral_constant.
    return _RT0Cell(points, candidate, diffusion, constant, drift, load, energy_per_mass,
                    budget.fraction(-constant[1]))


def _components(value: Any, budget: Budget) -> tuple[
        list[list[_Facet]], list[dict[str, Any]], list[list[_RT0Cell]]]:
    require(type(value) is list and len(value) == 2, "MULTISCALE_COMPONENTS")
    facets = []
    documents = []
    cells = []
    for raw in value:
        budget.tick()
        document = _fields(raw, {"facets", "rt0_cells", "mass_budget", "energy_budget"},
                           "MULTISCALE_COMPONENT_FIELDS")
        require(type(document["facets"]) is list and
                0 < len(document["facets"]) <= _MAX_FACETS_PER_COMPONENT,
                "RESOURCE_LIMIT", "Component interface facet count exceeds the profile limit")
        component_facets = [_facet(entry, budget) for entry in document["facets"]]
        require(type(document["rt0_cells"]) is list and
                len(document["rt0_cells"]) == len(component_facets),
                "MULTISCALE_RT0_CELL_IDENTITY")
        facets.append(component_facets)
        cells.append([_rt0_cell(cell, facet, budget)
                      for cell, facet in zip(document["rt0_cells"], component_facets)])
        documents.append(document)
    return facets, documents, cells


def _derived_flux(cell: _RT0Cell, interval: tuple[Fraction, Fraction], quantity: str,
                  budget: Budget) -> Fraction:
    mass = budget.fraction((interval[1] - interval[0]) * cell.full_facet_outflow)
    return mass if quantity == "mass" else budget.fraction(cell.energy_per_mass * mass)


def _overlap(left: _Facet, right: _Facet, budget: Budget) -> dict[str, Any] | None:
    """Return the exact positive segment overlap, or None for disjoint/null cases."""
    budget.tick()
    displacement = _subtract(right.points[0], left.points[0], budget)
    if (_cross(left.direction, right.direction, budget) != 0 or
            _cross(left.direction, displacement, budget) != 0):
        return None
    left_axis = 0 if abs(left.direction[0]) >= abs(left.direction[1]) else 1
    right_parameters = [
        budget.fraction((point[left_axis] - left.points[0][left_axis]) /
                        left.direction[left_axis]) for point in right.points
    ]
    lower = budget.fraction(max(Fraction(0), min(right_parameters)))
    upper = budget.fraction(min(Fraction(1), max(right_parameters)))
    if lower >= upper:
        return None

    overlap_points = [
        (budget.fraction(left.points[0][0] + parameter * left.direction[0]),
         budget.fraction(left.points[0][1] + parameter * left.direction[1]))
        for parameter in (lower, upper)
    ]
    right_axis = 0 if abs(right.direction[0]) >= abs(right.direction[1]) else 1
    right_interval = sorted(
        budget.fraction((point[right_axis] - right.points[0][right_axis]) /
                        right.direction[right_axis]) for point in overlap_points
    )
    left_interval = (lower, upper)
    left_length = budget.fraction(upper - lower)
    right_length = budget.fraction(right_interval[1] - right_interval[0])
    left_measure = budget.fraction(left_length ** 2 * left.length_squared)
    right_measure = budget.fraction(right_length ** 2 * right.length_squared)
    require(left_measure == right_measure and left_measure > 0,
            "MULTISCALE_OVERLAP_MEASURE")
    return {
        "left_interval": left_interval,
        "right_interval": (right_interval[0], right_interval[1]),
        "overlap_vertices": (overlap_points[0], overlap_points[1]),
        "overlap_measure_squared": left_measure,
    }


def _check_component_facets(facets: list[list[_Facet]], budget: Budget) -> None:
    """A component's declared interface partition cannot double-cover itself."""
    for component in facets:
        for left_index, left in enumerate(component):
            for right in component[left_index + 1:]:
                require(_overlap(left, right, budget) is None,
                        "MULTISCALE_FACET_OVERLAP")


def _interval(value: Any, budget: Budget) -> tuple[Fraction, Fraction]:
    require(type(value) is list and len(value) == 2, "MULTISCALE_INTERVAL")
    lower, upper = (_number(entry, budget) for entry in value)
    require(0 <= lower < upper <= 1, "MULTISCALE_INTERVAL")
    return lower, upper


def _flux(value: Any, budget: Budget) -> dict[str, Fraction]:
    value = _fields(value, {"left", "right"}, "MULTISCALE_FLUX_FIELDS")
    return {name: _number(raw, budget) for name, raw in value.items()}


def _check_coverage(coverage: list[list[tuple[Fraction, Fraction]]], side: str) -> None:
    for intervals in coverage:
        cursor = Fraction(0)
        for lower, upper in sorted(intervals):
            require(lower == cursor, f"MULTISCALE_{side.upper()}_COVERAGE",
                    "Exchange intervals must cover every facet exactly once without gaps or overlaps")
            cursor = upper
        require(cursor == 1, f"MULTISCALE_{side.upper()}_COVERAGE",
                "Exchange intervals must cover every facet exactly once without gaps or overlaps")


def verify_multiscale_transfer(value: Any, *, budget: Budget | None = None) -> dict[str, Any]:
    """Verify exact pairwise exchange and component balances on a 2D interface.

    Every exchange is checked locally before either component total is formed, so
    equal and opposite errors on separate overlaps cannot cancel. The submitted
    normalized intervals and squared overlap measure bind each flux witness to the
    current facet geometry. All arithmetic is exact rational arithmetic.
    """
    budget = budget or Budget()
    value = _fields(value, {"format", "components", "exchanges"}, "MULTISCALE_FIELDS")
    require(value["format"] == MULTISCALE_TRANSFER_FORMAT, "MULTISCALE_FORMAT")
    facets, documents, cells = _components(value["components"], budget)
    _check_component_facets(facets, budget)
    require(type(value["exchanges"]) is list and
            0 < len(value["exchanges"]) <= _MAX_EXCHANGES,
            "RESOURCE_LIMIT", "Component exchange count exceeds the profile limit")

    coverage = [[[] for _ in component] for component in facets]
    exchange_fluxes = {quantity: [[], []] for quantity in _QUANTITIES}
    rows = []
    seen_pairs = set()
    maxima = {quantity: Fraction(0) for quantity in _QUANTITIES}

    for raw in value["exchanges"]:
        budget.tick()
        record = _fields(raw, {
            "left_facet", "right_facet", "left_interval", "right_interval",
            "overlap_vertices", "overlap_measure_squared", "mass", "energy",
        }, "MULTISCALE_EXCHANGE_FIELDS")
        left_index, right_index = record["left_facet"], record["right_facet"]
        require(type(left_index) is int and 0 <= left_index < len(facets[0]) and
                type(right_index) is int and 0 <= right_index < len(facets[1]),
                "MULTISCALE_FACET_REFERENCE")
        require((left_index, right_index) not in seen_pairs, "MULTISCALE_DUPLICATE_EXCHANGE")
        seen_pairs.add((left_index, right_index))

        geometry = _overlap(facets[0][left_index], facets[1][right_index], budget)
        require(geometry is not None, "MULTISCALE_EXCHANGE_GEOMETRY",
                "An exchange requires a positive-length collinear segment overlap")
        submitted_intervals = (
            _interval(record["left_interval"], budget),
            _interval(record["right_interval"], budget),
        )
        require(type(record["overlap_vertices"]) is list and
                len(record["overlap_vertices"]) == 2, "MULTISCALE_OVERLAP_VERTICES")
        submitted_vertices = tuple(_point(point, budget) for point in record["overlap_vertices"])
        submitted_measure = _number(record["overlap_measure_squared"], budget)
        require(submitted_intervals == (geometry["left_interval"], geometry["right_interval"]) and
                submitted_vertices == geometry["overlap_vertices"] and
                submitted_measure == geometry["overlap_measure_squared"],
                "MULTISCALE_STALE_OVERLAP_WITNESS",
                "Submitted exchange geometry must equal the current facets' exact overlap")
        coverage[0][left_index].append(geometry["left_interval"])
        coverage[1][right_index].append(geometry["right_interval"])

        quantity_rows = {}
        for quantity in _QUANTITIES:
            flux = _flux(record[quantity], budget)
            derived = {
                "left": _derived_flux(cells[0][left_index], geometry["left_interval"], quantity, budget),
                "right": _derived_flux(cells[1][right_index], geometry["right_interval"], quantity, budget),
            }
            require(flux == derived, f"MULTISCALE_DERIVED_{quantity.upper()}_FLUX",
                    f"Submitted {quantity} exchange must equal the exact RT0 field integral on the overlap")
            residual = budget.fraction(flux["left"] + flux["right"])
            local_error = budget.fraction(abs(residual))
            maxima[quantity] = max(maxima[quantity], local_error)
            require(local_error == 0, f"MULTISCALE_LOCAL_{quantity.upper()}_RESIDUAL",
                    f"{quantity} flux must cancel on every individual geometric overlap")
            exchange_fluxes[quantity][0].append(flux["left"])
            exchange_fluxes[quantity][1].append(flux["right"])
            quantity_rows[quantity] = {
                "left_outward_flux": format_q(flux["left"]),
                "right_outward_flux": format_q(flux["right"]),
                "left_rt0_derived_flux": format_q(derived["left"]),
                "right_rt0_derived_flux": format_q(derived["right"]),
                "signed_residual": format_q(residual),
                "local_error": format_q(local_error),
            }
        rows.append({
            "left_facet": left_index,
            "right_facet": right_index,
            "left_interval": [format_q(entry) for entry in geometry["left_interval"]],
            "right_interval": [format_q(entry) for entry in geometry["right_interval"]],
            "overlap_vertices": [
                [format_q(coordinate) for coordinate in point]
                for point in geometry["overlap_vertices"]
            ],
            "overlap_measure_squared": format_q(geometry["overlap_measure_squared"]),
            **quantity_rows,
        })

    _check_coverage(coverage[0], "left")
    _check_coverage(coverage[1], "right")

    component_rows = []
    component_maxima = {quantity: Fraction(0) for quantity in _QUANTITIES}
    for component_index, document in enumerate(documents):
        budget.tick()
        quantity_rows = {}
        for quantity in _QUANTITIES:
            submitted = _budget(document[f"{quantity}_budget"], budget)
            exchange = budget.fraction(sum(exchange_fluxes[quantity][component_index], Fraction(0)))
            residual = budget.fraction(
                submitted["storage"] + submitted["other_outflow"] + submitted["consumption"] +
                exchange - submitted["production"]
            )
            local_error = budget.fraction(abs(residual))
            component_maxima[quantity] = max(component_maxima[quantity], local_error)
            require(local_error == 0, f"MULTISCALE_COMPONENT_{quantity.upper()}_BUDGET",
                    f"Component {quantity} budget must close after all local exchanges close")
            quantity_rows[quantity] = {
                "exchange_outflow": format_q(exchange),
                "signed_residual": format_q(residual),
                "local_error": format_q(local_error),
            }
        component_rows.append({"component": component_index, **quantity_rows})

    return {
        "status": "CONSERVATIVE_COMPONENT_EXCHANGE_VERIFIED",
        "profile": MULTISCALE_TRANSFER_PROFILE,
        "dimension": 2,
        "component_facets": [len(component) for component in facets],
        "rt0_cells_checked": [len(component) for component in cells],
        "exchanges_checked": len(rows),
        "exchanges": rows,
        "components": component_rows,
        "maximum_local_mass_error": format_q(maxima["mass"]),
        "maximum_local_energy_error": format_q(maxima["energy"]),
        "maximum_component_mass_error": format_q(component_maxima["mass"]),
        "maximum_component_energy_error": format_q(component_maxima["energy"]),
        "bounded_pde_rt0_exchanges_derived": True,
        "rt0_constitutive_residual_zero": True,
        "rt0_load_equilibrium_verified": True,
        "geometry_semantics": "Each exchange is the exact positive-length collinear overlap of its referenced segments. Normalized witness intervals and squared length are recomputed, and exchange intervals form a gap-free, nonoverlapping partition of every declared facet.",
        "flux_semantics": "On each positively oriented triangle, the declared reference RT0 field has zero drift, exact constitutive identity B*c = det(B)*A*grad(P1), and det(B)*load + 2*drift = 0. Bottom reference facet 2 is the declared interface edge. Its full integrated physical outward flux is -c_y; each overlap uses its exact normalized length times that full flux. Energy is the declared energy_per_mass factor times this derived mass flux. Submitted integrated values must equal these derivations before local closure and component aggregation.",
        "budget_semantics": "For each component and quantity: storage + other_outflow + consumption + exchange_outflow - production = 0, with its exact absolute local error reported.",
        "resource_profile": {
            "maximum_facets_per_component": _MAX_FACETS_PER_COMPONENT,
            "maximum_rt0_cells_per_component": _MAX_FACETS_PER_COMPONENT,
            "maximum_exchanges": _MAX_EXCHANGES,
            "rational_input_max_bits": budget.limits.input_integer_bits,
            "capacity_qualification": "NOT_ESTABLISHED",
        },
        "not_established": [
            "nonzero constitutive residuals, general FEM residual bounds, or derivation from an exact continuum solution",
            "interfaces other than two-component 2D line-segment partitions with one retained RT0 triangle per facet",
            "continuum conservation, physical domain adequacy, or empirical validation",
            "public registry admission or original-byte native replay",
            "independent review production admission or measured capacity",
        ],
        "qualification_status": "NOT_QUALIFIED",
    }
