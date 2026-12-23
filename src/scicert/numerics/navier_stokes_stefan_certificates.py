"""Exact space--time polynomial certificates for 3D Navier--Stokes--Stefan flow.

The model is incompressible Navier--Stokes coupled to a regularized enthalpy
Stefan equation with liquid-fraction-dependent Darcy drag.  Polynomial fields
are expressed in normalized coordinates on one space--time rectangular cell.
All derivatives, products and integrals are evaluated with exact rationals.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Any, Iterable

from ..core.budget import Budget
from ..core.errors import require
from .rational import format_q, rational


FORMAT = "scicert-navier-stokes-stefan-certificate/0.1"
AXES = ("x", "y", "z", "t")
FACES = {f"{axis}{side}": (index, side) for index, axis in enumerate(AXES[:3]) for side in (0, 1)}
Poly = dict[tuple[int, int, int, int], Fraction]


def _clean(terms: Poly) -> Poly:
    return {powers: coefficient for powers, coefficient in terms.items() if coefficient}


def _constant(value: Fraction | int) -> Poly:
    return {} if not value else {(0, 0, 0, 0): Fraction(value)}


def _variable(axis: int) -> Poly:
    powers = [0, 0, 0, 0]
    powers[axis] = 1
    return {tuple(powers): Fraction(1)}


def _add(*polynomials: Poly) -> Poly:
    result: Poly = {}
    for polynomial in polynomials:
        for powers, coefficient in polynomial.items():
            result[powers] = result.get(powers, Fraction(0)) + coefficient
    return _clean(result)


def _negate(polynomial: Poly) -> Poly:
    return {powers: -coefficient for powers, coefficient in polynomial.items()}


def _subtract(left: Poly, right: Poly) -> Poly:
    return _add(left, _negate(right))


def _scale(polynomial: Poly, coefficient: Fraction) -> Poly:
    return _clean({powers: coefficient * entry for powers, entry in polynomial.items()})


def _multiply(left: Poly, right: Poly) -> Poly:
    result: Poly = {}
    for left_powers, left_coefficient in left.items():
        for right_powers, right_coefficient in right.items():
            powers = tuple(left_powers[axis] + right_powers[axis] for axis in range(4))
            result[powers] = result.get(powers, Fraction(0)) + left_coefficient * right_coefficient
    return _clean(result)


def _derivative(polynomial: Poly, axis: int, lengths: tuple[Fraction, ...]) -> Poly:
    result: Poly = {}
    for powers, coefficient in polynomial.items():
        if powers[axis]:
            updated = list(powers)
            degree = updated[axis]
            updated[axis] -= 1
            result[tuple(updated)] = coefficient * degree / lengths[axis]
    return _clean(result)


def _laplacian(polynomial: Poly, lengths: tuple[Fraction, ...]) -> Poly:
    return _add(*(_derivative(_derivative(polynomial, axis, lengths), axis, lengths)
                  for axis in range(3)))


def _restrict(polynomial: Poly, axis: int, value: int) -> Poly:
    require(value in (0, 1), "POLYNOMIAL_FACE")
    result: Poly = {}
    for powers, coefficient in polynomial.items():
        if value == 0 and powers[axis]:
            continue
        updated = list(powers)
        updated[axis] = 0
        key = tuple(updated)
        result[key] = result.get(key, Fraction(0)) + coefficient
    return _clean(result)


def _integrate_axes(polynomial: Poly, axes: Iterable[int],
                    lengths: tuple[Fraction, ...]) -> Poly:
    result: Poly = {}
    for powers, coefficient in polynomial.items():
        updated = list(powers)
        for axis in axes:
            coefficient *= lengths[axis] / (updated[axis] + 1)
            updated[axis] = 0
        key = tuple(updated)
        result[key] = result.get(key, Fraction(0)) + coefficient
    return _clean(result)


def _scalar(polynomial: Poly) -> Fraction:
    require(set(polynomial) <= {(0, 0, 0, 0)}, "POLYNOMIAL_SCALAR_REQUIRED")
    return polynomial.get((0, 0, 0, 0), Fraction(0))


def _coefficient_range(polynomial: Poly) -> tuple[Fraction, Fraction]:
    """Conservative exact range on the normalized unit space--time cell."""
    lower = upper = Fraction(0)
    for coefficient in polynomial.values():
        if coefficient < 0:
            lower += coefficient
        else:
            upper += coefficient
    return lower, upper


def _polynomial(value: Any, budget: Budget) -> Poly:
    value = _fields(value, {"terms"}, "POLYNOMIAL_FIELDS")
    require(type(value["terms"]) is list and len(value["terms"]) <= 10000, "POLYNOMIAL_TERM_LIMIT")
    result: Poly = {}
    for term in value["terms"]:
        budget.tick()
        term = _fields(term, {"coefficient", "powers"}, "POLYNOMIAL_TERM_FIELDS")
        require(type(term["powers"]) is list and len(term["powers"]) == 4 and
                all(type(power) is int and 0 <= power <= 64 for power in term["powers"]),
                "POLYNOMIAL_POWERS")
        powers = tuple(term["powers"])
        coefficient = rational(term["coefficient"], budget.limits.input_integer_bits)
        result[powers] = budget.fraction(result.get(powers, Fraction(0)) + coefficient)
    return _clean(result)


def _polynomial_vector(value: Any, budget: Budget) -> list[Poly]:
    require(type(value) is list and len(value) == 3, "VECTOR_FIELD_IDENTITY")
    return [_polynomial(entry, budget) for entry in value]


def _json_polynomial(polynomial: Poly) -> dict[str, Any]:
    return {"terms": [
        {"coefficient": format_q(coefficient), "powers": list(powers)}
        for powers, coefficient in sorted(polynomial.items())
    ]}


def _fields(value: Any, names: set[str], code: str) -> dict[str, Any]:
    require(type(value) is dict and set(value) == names, code)
    return value


def _positive(value: Any, code: str) -> Fraction:
    result = rational(value)
    require(result > 0, code)
    return result


def _nonnegative(value: Any, code: str) -> Fraction:
    result = rational(value)
    require(result >= 0, code)
    return result


def _residual_squared(polynomial: Poly, lengths: tuple[Fraction, ...]) -> Fraction:
    return _scalar(_integrate_axes(_multiply(polynomial, polynomial), range(4), lengths))


def _check_residual(actual: Fraction, declared: Any, code: str) -> Fraction:
    bound = _nonnegative(declared, code)
    require(actual <= bound ** 2, code)
    return bound


def _zero_boundary(actual: Poly, code: str) -> None:
    require(not actual, code)


def verify_navier_stokes_stefan(value: Any, *, budget: Budget | None = None) -> dict[str, Any]:
    """Recompute all strong-form PDE, constitutive and boundary residuals."""
    budget = budget or Budget()
    value = _fields(value, {
        "format", "domain", "parameters", "fields", "forcing", "initial",
        "velocity_dirichlet", "thermal_dirichlet", "residual_bounds",
    }, "NS_STEFAN_FIELDS")
    require(value["format"] == FORMAT, "NS_STEFAN_FORMAT")
    domain = _fields(value["domain"], set(AXES), "NS_STEFAN_DOMAIN_FIELDS")
    bounds = []
    for axis in AXES:
        require(type(domain[axis]) is list and len(domain[axis]) == 2, "NS_STEFAN_DOMAIN")
        lower, upper = map(rational, domain[axis])
        require(lower == 0 and upper == 1, "NS_STEFAN_NORMALIZED_DOMAIN")
        bounds.append((lower, upper))
    lengths = tuple(upper - lower for lower, upper in bounds)
    space_volume = lengths[0] * lengths[1] * lengths[2]

    parameters = _fields(value["parameters"], {
        "density", "dynamic_viscosity", "heat_capacity", "latent_heat",
        "thermal_conductivity", "melting_temperature", "transition_half_width",
        "darcy_drag", "outlet_discharge_threshold",
    }, "NS_STEFAN_PARAMETER_FIELDS")
    density = _positive(parameters["density"], "DENSITY_RANGE")
    viscosity = _nonnegative(parameters["dynamic_viscosity"], "VISCOSITY_RANGE")
    heat_capacity = _positive(parameters["heat_capacity"], "HEAT_CAPACITY_RANGE")
    latent = _nonnegative(parameters["latent_heat"], "LATENT_HEAT_RANGE")
    conductivity = _nonnegative(parameters["thermal_conductivity"], "CONDUCTIVITY_RANGE")
    melting_temperature = rational(parameters["melting_temperature"])
    half_width = _positive(parameters["transition_half_width"], "PHASE_TRANSITION_RANGE")
    drag = _nonnegative(parameters["darcy_drag"], "DARCY_DRAG_RANGE")
    discharge_threshold = _nonnegative(
        parameters["outlet_discharge_threshold"], "DISCHARGE_THRESHOLD_RANGE")

    fields = _fields(value["fields"], {
        "velocity", "pressure", "temperature", "liquid_fraction",
    }, "NS_STEFAN_FIELD_FIELDS")
    velocity = _polynomial_vector(fields["velocity"], budget)
    pressure = _polynomial(fields["pressure"], budget)
    temperature = _polynomial(fields["temperature"], budget)
    liquid = _polynomial(fields["liquid_fraction"], budget)
    liquid_lower, liquid_upper = _coefficient_range(liquid)
    require(liquid_lower >= 0 and liquid_upper <= 1, "LIQUID_FRACTION_RANGE")

    forcing = _fields(value["forcing"], {
        "body_force", "climate_source", "climate_top_heat_flux",
    }, "NS_STEFAN_FORCING_FIELDS")
    body_force = _polynomial_vector(forcing["body_force"], budget)
    climate_source = _polynomial(forcing["climate_source"], budget)
    climate_flux = _polynomial(forcing["climate_top_heat_flux"], budget)

    initial = _fields(value["initial"], {
        "velocity", "temperature", "liquid_fraction",
    }, "NS_STEFAN_INITIAL_FIELDS")
    initial_velocity = _polynomial_vector(initial["velocity"], budget)
    initial_temperature = _polynomial(initial["temperature"], budget)
    initial_liquid = _polynomial(initial["liquid_fraction"], budget)
    for component, supplied in zip(velocity, initial_velocity):
        _zero_boundary(_subtract(_restrict(component, 3, 0), supplied), "INITIAL_VELOCITY_RESIDUAL")
    _zero_boundary(_subtract(_restrict(temperature, 3, 0), initial_temperature),
                   "INITIAL_TEMPERATURE_RESIDUAL")
    _zero_boundary(_subtract(_restrict(liquid, 3, 0), initial_liquid),
                   "INITIAL_PHASE_RESIDUAL")

    require(type(value["velocity_dirichlet"]) is list and len(value["velocity_dirichlet"]) == 6,
            "VELOCITY_BOUNDARY_COVERAGE")
    velocity_boundaries = {}
    for record in value["velocity_dirichlet"]:
        record = _fields(record, {"face", "value"}, "VELOCITY_BOUNDARY_FIELDS")
        require(record["face"] in FACES and record["face"] not in velocity_boundaries,
                "VELOCITY_BOUNDARY_COVERAGE")
        velocity_boundaries[record["face"]] = _polynomial_vector(record["value"], budget)
    require(set(velocity_boundaries) == set(FACES), "VELOCITY_BOUNDARY_COVERAGE")
    for face, supplied in velocity_boundaries.items():
        axis, side = FACES[face]
        for component, boundary in zip(velocity, supplied):
            _zero_boundary(_subtract(_restrict(component, axis, side), boundary),
                           "VELOCITY_BOUNDARY_RESIDUAL")

    require(type(value["thermal_dirichlet"]) is list and len(value["thermal_dirichlet"]) == 5,
            "THERMAL_BOUNDARY_COVERAGE")
    thermal_boundaries = {}
    for record in value["thermal_dirichlet"]:
        record = _fields(record, {"face", "value"}, "THERMAL_BOUNDARY_FIELDS")
        require(record["face"] in FACES and record["face"] != "z1" and
                record["face"] not in thermal_boundaries, "THERMAL_BOUNDARY_COVERAGE")
        thermal_boundaries[record["face"]] = _polynomial(record["value"], budget)
    require(set(thermal_boundaries) == set(FACES) - {"z1"}, "THERMAL_BOUNDARY_COVERAGE")
    for face, supplied in thermal_boundaries.items():
        axis, side = FACES[face]
        _zero_boundary(_subtract(_restrict(temperature, axis, side), supplied),
                       "THERMAL_BOUNDARY_RESIDUAL")
    conducted_flux = _scale(_derivative(temperature, 2, lengths), conductivity)
    _zero_boundary(_subtract(_restrict(conducted_flux, 2, 1), _restrict(climate_flux, 2, 1)),
                   "CLIMATE_FLUX_RESIDUAL")

    enthalpy = _add(_scale(temperature, heat_capacity), _scale(liquid, latent))
    enthalpy_time = _derivative(enthalpy, 3, lengths)
    energy_advection = _add(*(_multiply(velocity[axis], _derivative(enthalpy, axis, lengths))
                              for axis in range(3)))
    energy = _add(
        enthalpy_time,
        energy_advection,
        _negate(_scale(_laplacian(temperature, lengths), conductivity)),
        _negate(climate_source),
    )
    phase = _subtract(liquid, _scale(
        _add(temperature, _constant(half_width - melting_temperature)), 1 / (2 * half_width)))
    continuity = _add(*(_derivative(velocity[axis], axis, lengths) for axis in range(3)))
    momentum = []
    for component in range(3):
        acceleration = _add(_derivative(velocity[component], 3, lengths),
                            *(_multiply(velocity[axis], _derivative(velocity[component], axis, lengths))
                              for axis in range(3)))
        darcy = _multiply(_scale(_subtract(_constant(Fraction(1)), liquid), drag), velocity[component])
        residual = _add(
            _scale(acceleration, density),
            _negate(_scale(_laplacian(velocity[component], lengths), viscosity)),
            _derivative(pressure, component, lengths),
            _scale(darcy, density),
            _negate(_scale(body_force[component], density)),
        )
        momentum.append(residual)

    residual_bounds = _fields(value["residual_bounds"], {
        "momentum", "continuity", "energy", "phase",
    }, "NS_STEFAN_RESIDUAL_FIELDS")
    require(type(residual_bounds["momentum"]) is list and len(residual_bounds["momentum"]) == 3,
            "MOMENTUM_RESIDUAL_IDENTITY")
    momentum_squared = [_residual_squared(residual, lengths) for residual in momentum]
    continuity_squared = _residual_squared(continuity, lengths)
    energy_squared = _residual_squared(energy, lengths)
    phase_squared = _residual_squared(phase, lengths)
    for actual, declared in zip(momentum_squared, residual_bounds["momentum"]):
        _check_residual(actual, declared, "MOMENTUM_RESIDUAL_WITNESS")
    _check_residual(continuity_squared, residual_bounds["continuity"], "CONTINUITY_RESIDUAL_WITNESS")
    _check_residual(energy_squared, residual_bounds["energy"], "ENERGY_RESIDUAL_WITNESS")
    _check_residual(phase_squared, residual_bounds["phase"], "PHASE_RESIDUAL_WITNESS")

    initial_mean_liquid = _scalar(_integrate_axes(_restrict(liquid, 3, 0), range(3), lengths)) / space_volume
    final_mean_liquid = _scalar(_integrate_axes(_restrict(liquid, 3, 1), range(3), lengths)) / space_volume
    melted_volume = (final_mean_liquid - initial_mean_liquid) * space_volume
    outlet = _integrate_axes(_restrict(velocity[0], 0, 1), (1, 2), lengths)
    discharge_mean = density * _scalar(_integrate_axes(outlet, (3,), lengths)) / lengths[3]
    climate_energy = _scalar(_integrate_axes(climate_source, range(4), lengths))
    classical = not any(momentum_squared) and not continuity_squared and not energy_squared and not phase_squared
    return {
        "status": "CLASSICAL_SOLUTION_VERIFIED" if classical else "RESIDUAL_BOUND_VERIFIED",
        "model": "space-time-3d-incompressible-navier-stokes-enthalpy-stefan/v1",
        "classical_solution_verified": classical,
        "momentum_residual_squared": [format_q(entry) for entry in momentum_squared],
        "continuity_residual_squared": format_q(continuity_squared),
        "energy_residual_squared": format_q(energy_squared),
        "phase_residual_squared": format_q(phase_squared),
        "liquid_fraction_range": {"lower": format_q(liquid_lower), "upper": format_q(liquid_upper)},
        "initial_mean_liquid_fraction": format_q(initial_mean_liquid),
        "final_mean_liquid_fraction": format_q(final_mean_liquid),
        "melted_volume": format_q(melted_volume),
        "climate_energy_input": format_q(climate_energy),
        "outlet_discharge_time_average": format_q(discharge_mean),
        "outlet_discharge_threshold": format_q(discharge_threshold),
        "outlet_discharge_threshold_exceeded": discharge_mean > discharge_threshold,
        "candidate_corrected": False,
        "model_solved": False,
        "physical_validation": "NOT_ESTABLISHED",
        "scope": "Exact polynomial strong-form verification on one normalized space-time rectangular cell with regularized linear enthalpy phase constitution and Darcy drag. Zero residuals certify a classical solution of the declared equations and data. Nonzero residuals alone do not bound solution error. No free-surface air/water interface, spatial mesh convergence, real climate prediction or inundation-map validation is established.",
    }
