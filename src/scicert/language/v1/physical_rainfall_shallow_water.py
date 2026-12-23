"""Exact, source-bound dry-to-wet rainfall and slope finite-volume review.

This profile checks a first-order Rusanov discretization of the declared
Saint-Venant equations.  It deliberately excludes Manning drag and numerical
rounding; those require separate, explicitly bounded obligations.
"""

import re

from scicert.core.codec import raw_digest

from . import physical_models as pm
from .physical_finite_volume import _exact, _roster, _selected
from .physical_shallow_water import (
    MESH_FORMAT, WITNESS_FORMAT, _ACCELERATION, _CODE, _DEPTH, _DISCHARGE,
    _FIELDS, _MOMENTUM_FLUX, _VELOCITY, _MAX_CELLS, _MAX_TIME_LEVELS,
    _cell_rows, _fixed_state, _inventory,
)
from .physical_source import _need


PROFILE = "cartesian-dry-rainfall-slope-shallow-water-rusanov/v1"
REQUEST_FORMAT = "scicert-physical-rainfall-shallow-water-request/1"
RESULT_FORMAT = "scicert-physical-rainfall-shallow-water-review/1"
_RAIN_RATE = (1, 0, -1, 0, 0, 0, 0)
_PARAMETERS = {"gravity": _ACCELERATION, "rainfall_rate": _RAIN_RATE,
               "bed_slope": pm.DIMENSIONLESS}
_REVIEW = "PHYSICAL_RAINFALL_SHALLOW_WATER"


def source_spec(model):
    """Recognize exact SI field equations and the declared left wall."""
    domains = {item.variable: item for item in model.domains}
    grid = model.shallow_water_grid
    _need(type(grid) is pm.ShallowWaterGrid and type(grid.mesh_sha256) is str
          and re.fullmatch(r"sha256:[0-9a-f]{64}", grid.mesh_sha256) is not None
          and grid.signal_speed.dimension == _VELOCITY
          and grid.signal_speed.reference_value > 0, _REVIEW + "_GRID",
          "Declare an original mesh and positive dimensioned wave-speed bound")
    parameters = {item.name: item for item in model.parameters}
    _need(domains.keys() == {"x", "t"} and model.time_variable == "t"
          and domains["x"].dimension == pm.LENGTH and domains["t"].dimension == pm.TIME
          and {field.name: field.dimension for field in model.states} == _FIELDS
          and {name: item.dimension for name, item in parameters.items()} == _PARAMETERS
          and len(model.parameters) == len(_PARAMETERS)
          and not (model.couplings or model.predicates or model.stochastic_rate or model.upwind_mesh_sha256),
          _REVIEW + "_FAMILY", "Require rainfall, slope and gravity in the Cartesian shallow-water family")
    g, rain, slope = (parameters[name].value.reference_value for name in _PARAMETERS)
    _need(g > 0 and rain >= 0, _REVIEW + "_PARAMETER", "Gravity must be positive and rain nonnegative")
    depth, discharge, gravity = map(pm.ref, ("depth", "discharge", "gravity"))
    pressure = pm.Divide(pm.Multiply(pm.Multiply(gravity, depth), depth), pm.Constant(pm.scalar(2)))
    constitutive = pm.Add(pm.Divide(pm.Multiply(discharge, discharge), depth), pressure)
    required = {
        ("pde", pm.Subtract(pm.derivative("depth"), pm.Add(
            pm.Negate(pm.derivative("discharge", "x")), pm.ref("rainfall_rate")))),
        ("pde", pm.Subtract(pm.derivative("discharge"), pm.Add(
            pm.Negate(pm.derivative("momentum_flux", "x")),
            pm.Multiply(pm.Multiply(gravity, depth), pm.ref("bed_slope"))))),
        ("constitutive", pm.Subtract(pm.ref("momentum_flux"), constitutive)),
    }
    _need(len(model.residuals) == len(required)
          and {(item.family, item.expression) for item in model.residuals} == required,
          _REVIEW + "_FAMILY", "Require both sourced conservation equations and the nonlinear momentum flux")
    initial = {item.name: item for item in model.constraints if type(item) is pm.InitialConstraint}
    boundary = [item for item in model.constraints if type(item) is pm.BoundaryConstraint]
    _need(initial.keys() == {"initial_depth", "initial_discharge"}
          and all(item.at == {"t": domains["t"].lower} for item in initial.values())
          and len(boundary) == 1 and len(model.constraints) == 3
          and boundary[0].at == {"x": domains["x"].lower}
          and _fixed_state(boundary[0], "discharge") == 0,
          _REVIEW + "_CONDITION", "Require a reflecting left face and a transmissive right face")
    opening = (_fixed_state(initial["initial_depth"], "depth"),
               _fixed_state(initial["initial_discharge"], "discharge"))
    _need(opening[0] >= 0 and (opening[0] > 0 or opening[1] == 0),
          _REVIEW + "_CONDITION", "A dry initial state must have zero discharge")
    return domains, g, rain, slope, grid.signal_speed.reference_value, opening


def _flux(state, gravity):
    depth, discharge = state
    if depth == 0:
        _need(discharge == 0, _REVIEW + "_DRY_DISCHARGE", "Dry cells cannot carry discharge")
        return 0, 0
    return discharge, _exact(discharge * discharge / depth + gravity * depth * depth / 2)


def _step(old, new, widths, duration, gravity, rain, slope, signal):
    max_velocity = max(abs(q) / h if h else 0 for h, q in old)
    max_depth = max(h for h, _ in old)
    margin = _exact(signal - max_velocity)
    _need(margin >= 0 and _exact(margin * margin) >= _exact(gravity * max_depth),
          _REVIEW + "_SIGNAL_BOUND", "The declared signal must bound all gravity-wave characteristics")
    courant = _exact(duration * signal / min(widths))
    _need(courant <= 1, _REVIEW + "_CFL", "The declared signal and step must satisfy CFL")
    states = [(old[0][0], -old[0][1]), *old, old[-1]]
    physical = [_flux(state, gravity) for state in states]
    faces = [tuple(_exact((a + b - signal * (v - u)) / 2)
                   for u, v, a, b in zip(left, right, fleft, fright, strict=True))
             for left, right, fleft, fright in
             zip(states, states[1:], physical, physical[1:])]
    sources = [(rain, _exact(gravity * after[0] * slope)) for after in new]
    residuals = [tuple(_exact(width * (after - before) - duration * (inflow - outflow)
                              - duration * width * source)
                       for before, after, inflow, outflow, source in
                       zip(previous, current, incoming, outgoing, forcing, strict=True))
                 for width, previous, current, incoming, outgoing, forcing in
                 zip(widths, old, new, faces[:-1], faces[1:], sources, strict=True)]
    boundary = tuple(_exact(duration * (left - right))
                     for left, right in zip(faces[0], faces[-1], strict=True))
    source_total = tuple(_exact(sum(duration * width * source[index]
                                    for width, source in zip(widths, sources, strict=True)))
                         for index in (0, 1))
    return courant, faces, residuals, boundary, source_total


def verify(model, attachments, request, target):
    """Reopen original mesh/witness bytes and replay every exact source term."""
    domains, gravity, rain, slope, signal, opening = source_spec(model)
    digest = model.digest
    keys = {"format", "model", "model_source_sha256", "model_digest", "mesh_sha256",
            "witness_sha256", "time_levels_s"}
    _need(type(target) is dict and target.keys() == keys and target["format"] == REQUEST_FORMAT
          and target["model"] == model.model_id and target["model_source_sha256"] == model.source_sha256
          and target["model_digest"] == digest and target["mesh_sha256"] == model.shallow_water_grid.mesh_sha256
          and target["mesh_sha256"] != target["witness_sha256"], _REVIEW + "_REQUEST",
          "Select the exact model source, original mesh and distinct witness")
    mesh = _selected(attachments, target["mesh_sha256"], MESH_FORMAT, {"faces_m"},
                     code=_REVIEW + "_ORIGINAL")
    witness = _selected(attachments, target["witness_sha256"], WITNESS_FORMAT,
                        {"model_digest", "mesh_sha256", "time_levels_s", "cell_depth_discharge_si"},
                        code=_REVIEW + "_ORIGINAL")
    _need((witness["model_digest"], witness["mesh_sha256"], witness["time_levels_s"])
          == (digest, target["mesh_sha256"], target["time_levels_s"]), _REVIEW + "_WITNESS",
          "The witness must use the selected model, mesh and clock")
    faces = _roster(mesh["faces_m"], _MAX_CELLS + 1, domains["x"], _REVIEW + "_MESH")
    time = _roster(target["time_levels_s"], _MAX_TIME_LEVELS, domains["t"], _REVIEW + "_TIME")
    widths = [_exact(right - left) for left, right in zip(faces, faces[1:])]
    rows = _cell_rows(witness["cell_depth_discharge_si"], len(time), len(widths))
    inventories = [_inventory(widths, row) for row in rows]
    violations, steps = [], []
    if any(state != opening for state in rows[0]):
        violations.append({"code": _REVIEW + "_INITIAL"})
    if any(h < 0 or (h == 0 and q != 0) for row in rows for h, q in row):
        violations.append({"code": _REVIEW + "_DRY_SUPPORT"})
    else:
        for index, (left, right) in enumerate(zip(time, time[1:])):
            courant, fluxes, residuals, boundary, source = _step(
                rows[index], rows[index + 1], widths, _exact(right - left), gravity, rain, slope, signal)
            change = tuple(_exact(new - old)
                           for new, old in zip(inventories[index + 1], inventories[index], strict=True))
            if any(any(cell) for cell in residuals) or change != tuple(a + b for a, b in zip(boundary, source)):
                violations.append({"code": _REVIEW + "_BALANCE", "step": index})
            steps.append({
                "interval_s": [pm._fq(left), pm._fq(right)],
                "maximum_courant_number": pm._fq(courant),
                "face_flux_depth_discharge_si": [list(map(pm._fq, pair)) for pair in fluxes],
                "cell_depth_discharge_residuals_si": [list(map(pm._fq, pair)) for pair in residuals],
                "signed_boundary_change_si": list(map(pm._fq, boundary)),
                "signed_source_change_si": list(map(pm._fq, source)),
                "inventory_change_si": list(map(pm._fq, change)),
            })
    verified = not violations
    return {
        "status": "LOCAL_DECISION_VERIFIED" if verified else "REJECTED",
        "verification_scope": "exact-rainfall-slope-dry-to-wet-rusanov-finite-volume-witness",
        "request_sha256": raw_digest(request), "physical_model_digest": digest,
        "shallow_water": {
            "format": RESULT_FORMAT, "profile": PROFILE,
            "mesh_sha256": target["mesh_sha256"], "witness_sha256": target["witness_sha256"],
            "gravity_m_per_s2": pm._fq(gravity), "rainfall_rate_m_per_s": pm._fq(rain),
            "bed_slope": pm._fq(slope), "signal_speed_m_per_s": pm._fq(signal),
            "inventory_dimensions": [[2, 0, 0, 0, 0, 0, 0], [3, 0, -1, 0, 0, 0, 0]],
            "face_flux_dimensions": [list(_DISCHARGE), list(_MOMENTUM_FLUX)],
            "inventory_si": [list(map(pm._fq, pair)) for pair in inventories],
            "steps": steps, "violations": violations,
            "candidate_verified": verified, "discrete_balance_established": verified,
            "native_proof_established": False, "continuous_dynamics_enclosure_established": False,
            "discretization_error_bound_established": False, "physical_qualification_established": False,
        },
    }
