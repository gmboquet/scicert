"""Source-bound rainfall Saint-Venant step with a bounded Manning solve.

The source uses an integer-power form of the finite-width Manning closure.
The reviewer proves a rational bracket around each positive implicit root;
it does not assert continuum, floating-point, or field-data accuracy.
"""

import re

from scicert.core.codec import raw_digest

from . import physical_models as pm
from .physical_finite_volume import _exact, _number, _roster, _selected
from .physical_shallow_water import (
    MESH_FORMAT, _ACCELERATION, _DEPTH, _DISCHARGE, _MOMENTUM_FLUX,
    _VELOCITY, _MAX_CELLS, _MAX_TIME_LEVELS, _cell_rows, _fixed_state, _inventory,
)
from .physical_rainfall_shallow_water import _flux
from .physical_source import _need


PROFILE = "cartesian-dry-rainfall-manning-shallow-water-rusanov/v1"
REQUEST_FORMAT = "scicert-physical-manning-shallow-water-request/1"
WITNESS_FORMAT = "scicert-physical-manning-shallow-water-witness/1"
RESULT_FORMAT = "scicert-physical-manning-shallow-water-review/1"
_CODE = "PHYSICAL_MANNING_SHALLOW_WATER"
_FRICTION = (2, 0, -2, 0, 0, 0, 0)
_N_CUBED = (-1, 0, 3, 0, 0, 0, 0)
_RAIN_RATE = (1, 0, -1, 0, 0, 0, 0)
_FIELDS = {"depth": _DEPTH, "discharge": _DISCHARGE,
           "momentum_flux": _MOMENTUM_FLUX, "hydraulic_radius": _DEPTH,
           "friction_accel": _FRICTION}
_PARAMETERS = {"gravity": _ACCELERATION, "rainfall_rate": _RAIN_RATE,
               "bed_slope": pm.DIMENSIONLESS, "channel_width": _DEPTH,
               "manning_cubed": _N_CUBED}
_MAX_ERROR = _number("1/1000000000000")


def source_spec(model):
    """Recognize the closed SI equations, radius law and cubed Manning law."""
    domains = {item.variable: item for item in model.domains}
    grid = model.shallow_water_grid
    _need(type(grid) is pm.ShallowWaterGrid and type(grid.mesh_sha256) is str
          and re.fullmatch(r"sha256:[0-9a-f]{64}", grid.mesh_sha256) is not None
          and grid.signal_speed.dimension == _VELOCITY and grid.signal_speed.reference_value > 0,
          _CODE + "_GRID", "Declare an original mesh and dimensioned positive speed bound")
    parameters = {item.name: item for item in model.parameters}
    _need(domains.keys() == {"x", "t"} and model.time_variable == "t"
          and domains["x"].dimension == pm.LENGTH and domains["t"].dimension == pm.TIME
          and {item.name: item.dimension for item in model.states} == _FIELDS
          and {name: item.dimension for name, item in parameters.items()} == _PARAMETERS
          and len(model.parameters) == len(_PARAMETERS)
          and not (model.couplings or model.predicates or model.stochastic_rate or model.upwind_mesh_sha256),
          _CODE + "_FAMILY", "Require the rainfall, slope, finite-width and Manning hydraulic fields")
    g, rain, slope, width, n_cubed = (parameters[name].value.reference_value for name in _PARAMETERS)
    _need(g > 0 and rain >= 0 and slope >= 0 and width > 0 and n_cubed > 0,
          _CODE + "_PARAMETER", "Require positive gravity, width and roughness, and nonnegative forcing")
    h, q, f, radius, g_ref, width_ref, n_ref = map(pm.ref,
        ("depth", "discharge", "friction_accel", "hydraulic_radius", "gravity", "channel_width", "manning_cubed"))
    pressure = pm.Divide(pm.Multiply(pm.Multiply(g_ref, h), h), pm.Constant(pm.scalar(2)))
    momentum_flux = pm.Add(pm.Divide(pm.Multiply(q, q), h), pressure)
    radius_law = pm.Divide(pm.Multiply(width_ref, h),
                           pm.Add(width_ref, pm.Multiply(pm.Constant(pm.scalar(2)), h)))
    closure_left = pm.Multiply(pm.Multiply(pm.Power(f, 3), pm.Power(h, 3)), pm.Power(radius, 4))
    closure_right = pm.Multiply(pm.Multiply(pm.Power(g_ref, 3), pm.Power(n_ref, 2)), pm.Power(q, 6))
    momentum_source = pm.Subtract(pm.Add(pm.Negate(pm.derivative("momentum_flux", "x")),
        pm.Multiply(pm.Multiply(g_ref, h), pm.ref("bed_slope"))), f)
    required = {
        ("pde", pm.Subtract(pm.derivative("depth"), pm.Add(
            pm.Negate(pm.derivative("discharge", "x")), pm.ref("rainfall_rate")))),
        ("pde", pm.Subtract(pm.derivative("discharge"), momentum_source)),
        ("constitutive", pm.Subtract(pm.ref("momentum_flux"), momentum_flux)),
        ("constitutive", pm.Subtract(radius, radius_law)),
        ("algebraic", pm.Subtract(closure_left, closure_right)),
    }
    _need(len(model.residuals) == len(required)
          and {(item.family, item.expression) for item in model.residuals} == required,
          _CODE + "_FAMILY", "Require exact rainfall and momentum equations, finite-width radius, and cubed Manning closure")
    initial = {item.name: item for item in model.constraints if type(item) is pm.InitialConstraint}
    boundary = [item for item in model.constraints if type(item) is pm.BoundaryConstraint]
    _need(initial.keys() == {"initial_depth", "initial_discharge"}
          and all(item.at == {"t": domains["t"].lower} for item in initial.values())
          and len(boundary) == 1 and len(model.constraints) == 3
          and boundary[0].at == {"x": domains["x"].lower}
          and _fixed_state(boundary[0], "discharge") == 0,
          _CODE + "_CONDITION", "Require a reflecting left wall and a transmissive right end")
    opening = (_fixed_state(initial["initial_depth"], "depth"),
               _fixed_state(initial["initial_discharge"], "discharge"))
    _need(opening[0] >= 0 and opening[1] >= 0 and (opening[0] > 0 or opening[1] == 0),
          _CODE + "_CONDITION", "Require nonnegative dry-compatible opening fields")
    return domains, g, rain, slope, width, n_cubed, grid.signal_speed.reference_value, opening


def _root_comparison(x, target, h, radius, duration, gravity, n_cubed):
    """Compare x + dt*g*n²*x²/(h*R^(4/3)) with target by cubing positives."""
    remainder = _exact(target - x)
    if remainder <= 0:
        return 1 if remainder < 0 else (0 if x == 0 else 1)
    left = _exact(_exact(remainder * h / duration) ** 3 * radius ** 4)
    right = _exact(gravity ** 3 * n_cubed ** 2 * x ** 6)
    return (right > left) - (right < left)


def _root_bracket(candidate, q_star, depth, width, duration, gravity, n_cubed, tolerance):
    if depth == 0:
        return candidate == q_star == 0
    radius = _exact(width * depth / (width + 2 * depth))
    low = max(0, candidate - tolerance)
    high = _exact(candidate + tolerance)
    return (_root_comparison(low, q_star, depth, radius, duration, gravity, n_cubed) <= 0
            and _root_comparison(high, q_star, depth, radius, duration, gravity, n_cubed) >= 0)


def verify(model, attachments, request, target):
    """Reconstruct exact FV fluxes and bound each implicit Manning root."""
    domains, gravity, rain, slope, width, n_cubed, signal, opening = source_spec(model)
    digest = model.digest
    keys = {"format", "model", "model_source_sha256", "model_digest", "mesh_sha256",
            "witness_sha256", "time_levels_s", "max_discharge_error_m2_s"}
    _need(type(target) is dict and target.keys() == keys and target["format"] == REQUEST_FORMAT
          and target["model"] == model.model_id and target["model_source_sha256"] == model.source_sha256
          and target["model_digest"] == digest and target["mesh_sha256"] == model.shallow_water_grid.mesh_sha256
          and target["mesh_sha256"] != target["witness_sha256"], _CODE + "_REQUEST",
          "Select the exact model, original mesh, witness and bounded Manning solve error")
    tolerance = _number(target["max_discharge_error_m2_s"])
    _need(0 < tolerance <= _MAX_ERROR, _CODE + "_ERROR_BOUND",
          "Declare a positive absolute discharge error no larger than 1e-12 m2/s")
    mesh = _selected(attachments, target["mesh_sha256"], MESH_FORMAT, {"faces_m"},
                     code=_CODE + "_ORIGINAL")
    witness = _selected(attachments, target["witness_sha256"], WITNESS_FORMAT,
                        {"model_digest", "mesh_sha256", "time_levels_s", "cell_depth_discharge_si",
                         "max_discharge_error_m2_s"}, code=_CODE + "_ORIGINAL")
    _need((witness["model_digest"], witness["mesh_sha256"], witness["time_levels_s"],
           witness["max_discharge_error_m2_s"])
          == (digest, target["mesh_sha256"], target["time_levels_s"],
              target["max_discharge_error_m2_s"]), _CODE + "_WITNESS",
          "Witness must use the selected model, grid, clock and error bound")
    faces = _roster(mesh["faces_m"], _MAX_CELLS + 1, domains["x"], _CODE + "_MESH")
    time = _roster(target["time_levels_s"], _MAX_TIME_LEVELS, domains["t"], _CODE + "_TIME")
    widths = [_exact(right - left) for left, right in zip(faces, faces[1:])]
    rows = _cell_rows(witness["cell_depth_discharge_si"], len(time), len(widths))
    inventories = [_inventory(widths, row) for row in rows]
    violations, steps = [], []
    if any(state != opening for state in rows[0]):
        violations.append({"code": _CODE + "_INITIAL"})
    if any(h < 0 or q < 0 or (h == 0 and q != 0) for row in rows for h, q in row):
        violations.append({"code": _CODE + "_SUPPORT"})
    else:
        for index, (left, right) in enumerate(zip(time, time[1:])):
            old, new = rows[index], rows[index + 1]
            duration = _exact(right - left)
            max_velocity = max(q / h if h else 0 for h, q in old)
            max_depth = max(h for h, _ in old)
            margin = _exact(signal - max_velocity)
            _need(margin >= 0 and _exact(margin * margin) >= _exact(gravity * max_depth),
                  _CODE + "_SIGNAL_BOUND", "Signal must bound both wave characteristics")
            courant = _exact(duration * signal / min(widths))
            _need(courant <= 1, _CODE + "_CFL", "Step must satisfy CFL")
            states = [(old[0][0], -old[0][1]), *old, old[-1]]
            physical = [_flux(state, gravity) for state in states]
            fluxes = [tuple(_exact((a + b - signal * (v - u)) / 2)
                            for u, v, a, b in zip(lstate, rstate, lflux, rflux, strict=True))
                      for lstate, rstate, lflux, rflux in zip(states, states[1:], physical, physical[1:])]
            depth_residuals, root_brackets = [], []
            for cell, (cell_width, before, after, incoming, outgoing) in enumerate(
                    zip(widths, old, new, fluxes[:-1], fluxes[1:], strict=True)):
                h, q = after
                depth_residual = _exact(cell_width * (h - before[0])
                                        - duration * (incoming[0] - outgoing[0])
                                        - duration * cell_width * rain)
                q_star = _exact(before[1] + duration * (incoming[1] - outgoing[1]) / cell_width
                                + duration * gravity * h * slope)
                bracket = _root_bracket(q, q_star, h, width, duration, gravity, n_cubed, tolerance)
                depth_residuals.append(depth_residual)
                root_brackets.append(bracket)
                if depth_residual or not bracket:
                    violations.append({"code": _CODE + "_STEP", "step": index, "cell": cell})
            boundary_mass = _exact(duration * (fluxes[0][0] - fluxes[-1][0]))
            rain_mass = _exact(duration * rain * sum(widths))
            inventory_mass = _exact(inventories[index + 1][0] - inventories[index][0])
            if inventory_mass != _exact(boundary_mass + rain_mass):
                violations.append({"code": _CODE + "_GLOBAL_MASS", "step": index})
            steps.append({"interval_s": [pm._fq(left), pm._fq(right)],
                          "maximum_courant_number": pm._fq(courant),
                          "face_flux_depth_discharge_si": [list(map(pm._fq, pair)) for pair in fluxes],
                          "cell_depth_residuals_m2": list(map(pm._fq, depth_residuals)),
                          "manning_implicit_root_bracketed": root_brackets,
                          "signed_boundary_mass_change_m2": pm._fq(boundary_mass),
                          "rain_mass_change_m2": pm._fq(rain_mass),
                          "inventory_mass_change_m2": pm._fq(inventory_mass)})
    verified = not violations
    return {"status": "LOCAL_DECISION_VERIFIED" if verified else "REJECTED",
            "verification_scope": "exact-mass-and-rationally-bounded-manning-implicit-rusanov-witness",
            "request_sha256": raw_digest(request), "physical_model_digest": digest,
            "shallow_water": {"format": RESULT_FORMAT, "profile": PROFILE,
                "mesh_sha256": target["mesh_sha256"], "witness_sha256": target["witness_sha256"],
                "gravity_m_per_s2": pm._fq(gravity), "rainfall_rate_m_per_s": pm._fq(rain),
                "bed_slope": pm._fq(slope), "channel_width_m": pm._fq(width),
                "manning_cubed_s3_per_m": pm._fq(n_cubed),
                "signal_speed_m_per_s": pm._fq(signal),
                "max_discharge_error_m2_s": pm._fq(tolerance),
                "inventory_si": [list(map(pm._fq, pair)) for pair in inventories],
                "steps": steps, "violations": violations,
                "candidate_verified": verified, "bounded_discrete_step_established": verified,
                "native_proof_established": False, "continuous_dynamics_enclosure_established": False,
                "discretization_error_bound_established": False,
                "physical_qualification_established": False}}
