"""Check an original nonlinear flat-bed shallow-water finite-volume witness."""

import re

from scicert.core.codec import raw_digest

from . import physical_models as pm
from .physical_finite_volume import _exact, _number, _roster, _selected
from .physical_source import _need


PROFILE = "cartesian-fully-wet-shallow-water-rusanov/v1"
REQUEST_FORMAT = "scicert-physical-shallow-water-request/1"
MESH_FORMAT = "scicert-physical-shallow-water-mesh/1"
WITNESS_FORMAT = "scicert-physical-shallow-water-witness/1"
RESULT_FORMAT = "scicert-physical-shallow-water-review/1"
_CODE = "PHYSICAL_SHALLOW_WATER"
_DEPTH = pm.LENGTH
_DISCHARGE = (2, 0, -1, 0, 0, 0, 0)
_MOMENTUM_FLUX = (3, 0, -2, 0, 0, 0, 0)
_ACCELERATION = (1, 0, -2, 0, 0, 0, 0)
_VELOCITY = (1, 0, -1, 0, 0, 0, 0)
_FIELDS = {"depth": _DEPTH, "discharge": _DISCHARGE, "momentum_flux": _MOMENTUM_FLUX}
_MAX_CELLS = 128
_MAX_TIME_LEVELS = 64


def _fixed_state(condition, name):
    expression = condition.expression
    _need(condition.tolerance is None and type(expression) is pm.Subtract and expression.left == pm.ref(name),
          _CODE + "_CONDITION", "Declare an exact constant for the selected hydraulic field")
    constant = expression.right
    sign = 1
    if type(constant) is pm.Negate:
        sign, constant = -1, constant.value
    _need(type(constant) is pm.Constant and constant.value.dimension == _FIELDS[name],
          _CODE + "_CONDITION", "Declare an exact constant for the selected hydraulic field")
    return sign * constant.value.reference_value


def source_spec(model):
    """Recognize the typed conservation equations and fixed reflecting walls."""
    domains = {item.variable: item for item in model.domains}
    grid = model.shallow_water_grid
    _need(type(grid) is pm.ShallowWaterGrid and type(grid.mesh_sha256) is str
          and re.fullmatch(r"sha256:[0-9a-f]{64}", grid.mesh_sha256) is not None
          and type(grid.signal_speed) is pm.Quantity and grid.signal_speed.dimension == _VELOCITY
          and grid.signal_speed.reference_value > 0,
          _CODE + "_GRID", "Require an original mesh and dimensioned positive signal-speed bound")
    signal = _exact(grid.signal_speed.reference_value)
    _need(domains.keys() == {"x", "t"} and model.time_variable == "t"
          and domains["x"].dimension == pm.LENGTH and domains["t"].dimension == pm.TIME
          and {field.name: field.dimension for field in model.states} == _FIELDS
          and not (model.couplings or model.predicates or model.stochastic_rate or model.upwind_mesh_sha256)
          and len(model.parameters) == 1 and model.parameters[0].name == "gravity"
          and model.parameters[0].dimension == _ACCELERATION and model.parameters[0].value.reference_value > 0,
          _CODE + "_FAMILY", "Require the flat-bed shallow-water fields, gravity and Cartesian space and time")
    depth, discharge, gravity = map(pm.ref, ("depth", "discharge", "gravity"))
    pressure = pm.Divide(pm.Multiply(pm.Multiply(gravity, depth), depth), pm.Constant(pm.scalar(2)))
    constitutive = pm.Add(pm.Divide(pm.Multiply(discharge, discharge), depth), pressure)
    required = {
        ("pde", pm.Subtract(pm.derivative("depth"), pm.Negate(pm.derivative("discharge", "x")))),
        ("pde", pm.Subtract(pm.derivative("discharge"), pm.Negate(pm.derivative("momentum_flux", "x")))),
        ("constitutive", pm.Subtract(pm.ref("momentum_flux"), constitutive)),
    }
    _need(len(model.residuals) == len(required)
          and {(item.family, item.expression) for item in model.residuals} == required,
          _CODE + "_FAMILY", "Require both conservative equations and the exact nonlinear momentum flux")
    initial = {item.name: item for item in model.constraints if type(item) is pm.InitialConstraint}
    boundaries = [item for item in model.constraints if type(item) is pm.BoundaryConstraint]
    _need(initial.keys() == {"initial_depth", "initial_discharge"}
          and all(item.at == {"t": domains["t"].lower} for item in initial.values())
          and len(model.constraints) == 4 and len(boundaries) == 2
          and all(tuple(item.at) == ("x",) for item in boundaries), _CODE + "_CONDITION",
          "Require both original opening fields and both walls")
    _need({item.at["x"].reference_value for item in boundaries}
          == {domains["x"].lower.reference_value, domains["x"].upper.reference_value}
          and all(_fixed_state(item, "discharge") == 0 for item in boundaries),
          _CODE + "_CONDITION", "Reflecting walls must set zero discharge on the exact domain faces")
    opening = (_fixed_state(initial["initial_depth"], "depth"),
               _fixed_state(initial["initial_discharge"], "discharge"))
    _need(opening[0] > 0, _CODE + "_CONDITION", "This profile requires a strictly wet opening")
    return domains, model.parameters[0].value.reference_value, signal, opening


def _cell_rows(value, levels, count):
    _need(type(value) is list and len(value) == levels
          and all(type(row) is list and len(row) == count
                  and all(type(cell) is list and len(cell) == 2 for cell in row) for row in value),
          _CODE + "_WITNESS", "Give both conserved fields at every original cell and time")
    return [[tuple(map(_number, cell)) for cell in row] for row in value]


def _inventory(widths, row):
    mass = momentum = 0
    for width, (depth, discharge) in zip(widths, row, strict=True):
        mass = _exact(mass + _exact(width * depth))
        momentum = _exact(momentum + _exact(width * discharge))
    return mass, momentum


def _flux(state, gravity):
    depth, discharge = state
    advection = _exact(_exact(discharge * discharge) / depth)
    pressure = _exact(_exact(_exact(gravity * depth) * depth) / 2)
    return discharge, _exact(advection + pressure)


def _step(old, new, widths, duration, gravity, signal):
    # With h positive, velocity on a face segment is a depth-weighted
    # average of endpoint velocities. Check one bound for the entire grid.
    max_velocity = max(_exact(abs(discharge) / depth) for depth, discharge in old)
    max_depth = max(depth for depth, _ in old)
    margin = _exact(signal - max_velocity)
    _need(margin >= 0 and _exact(margin * margin) >= _exact(gravity * max_depth),
          _CODE + "_SIGNAL_BOUND", "The declared speed must bound both gravity-wave characteristics")
    courant = _exact(_exact(duration * signal) / min(widths))
    _need(courant <= 1, _CODE + "_CFL", "Every original time step must obey the local Courant bound")
    left_wall = (old[0][0], -old[0][1])
    right_wall = (old[-1][0], -old[-1][1])
    states = [left_wall, *old, right_wall]
    physical = [_flux(state, gravity) for state in states]
    faces = [
        tuple(_exact(_exact(f_left + f_right - _exact(signal * _exact(u_right - u_left))) / 2)
              for u_left, u_right, f_left, f_right in zip(left, right, left_flux, right_flux, strict=True))
        for left, right, left_flux, right_flux in
        zip(states, states[1:], physical, physical[1:])
    ]
    residuals = [
        tuple(_exact(_exact(width * _exact(after - before)) - _exact(duration * _exact(inflow - outflow)))
              for before, after, inflow, outflow in zip(previous, current, incoming, outgoing, strict=True))
        for width, previous, current, incoming, outgoing in
        zip(widths, old, new, faces[:-1], faces[1:], strict=True)
    ]
    boundary = tuple(_exact(duration * _exact(left - right)) for left, right in zip(faces[0], faces[-1], strict=True))
    return courant, faces, residuals, boundary


def verify(model, attachments, request, target):
    """Reconstruct every signed face and cell balance from the source-selected mesh."""
    if type(target) is dict and target.get("format") == "scicert-physical-manning-shallow-water-request/1":
        from .physical_manning_shallow_water import verify as verify_manning
        return verify_manning(model, attachments, request, target)
    if type(target) is dict and target.get("format") == "scicert-physical-rainfall-shallow-water-request/1":
        from .physical_rainfall_shallow_water import verify as verify_rainfall
        return verify_rainfall(model, attachments, request, target)
    domains, gravity, signal, opening = source_spec(model)
    digest = model.digest
    keys = {"format", "model", "model_source_sha256", "model_digest", "mesh_sha256", "witness_sha256", "time_levels_s"}
    _need(type(target) is dict and target.keys() == keys and target["format"] == REQUEST_FORMAT
          and target["model"] == model.model_id and target["model_source_sha256"] == model.source_sha256
          and target["model_digest"] == digest and target["mesh_sha256"] == model.shallow_water_grid.mesh_sha256
          and target["mesh_sha256"] != target["witness_sha256"], _CODE + "_REQUEST",
          "Select the original typed model and mesh with a distinct supplied witness")
    mesh = _selected(attachments, target["mesh_sha256"], MESH_FORMAT, {"faces_m"}, code=_CODE + "_ORIGINAL")
    witness = _selected(attachments, target["witness_sha256"], WITNESS_FORMAT,
                        {"model_digest", "mesh_sha256", "time_levels_s", "cell_depth_discharge_si"},
                        code=_CODE + "_ORIGINAL")
    _need((witness["model_digest"], witness["mesh_sha256"], witness["time_levels_s"])
          == (digest, target["mesh_sha256"], target["time_levels_s"]), _CODE + "_WITNESS",
          "The witness must use the original model, grid and time schedule")
    faces = _roster(mesh["faces_m"], _MAX_CELLS + 1, domains["x"], _CODE + "_MESH")
    time = _roster(target["time_levels_s"], _MAX_TIME_LEVELS, domains["t"], _CODE + "_TIME")
    widths = [_exact(right - left) for left, right in zip(faces, faces[1:])]
    rows = _cell_rows(witness["cell_depth_discharge_si"], len(time), len(widths))
    inventories = [_inventory(widths, row) for row in rows]
    violations, steps = [], []
    if any(state != opening for state in rows[0]):
        violations.append({"code": _CODE + "_INITIAL"})
    if any(depth <= 0 for row in rows for depth, _ in row):
        violations.append({"code": _CODE + "_WET_SUPPORT"})
    else:
        for index, (left, right) in enumerate(zip(time, time[1:])):
            courant, fluxes, residuals, boundary = _step(rows[index], rows[index + 1], widths,
                                                         _exact(right - left), gravity, signal)
            change = tuple(_exact(new - old)
                           for new, old in zip(inventories[index + 1], inventories[index], strict=True))
            if any(any(cell) for cell in residuals) or change != boundary:
                violations.append({"code": _CODE + "_BALANCE", "step": index})
            steps.append({
                "interval_s": [pm._fq(left), pm._fq(right)],
                "maximum_courant_number": pm._fq(courant),
                "face_flux_depth_discharge_si": [list(map(pm._fq, pair)) for pair in fluxes],
                "cell_depth_discharge_residuals_si": [list(map(pm._fq, pair)) for pair in residuals],
                "signed_wall_change_si": list(map(pm._fq, boundary)),
                "inventory_change_si": list(map(pm._fq, change)),
            })
    verified = not violations
    return {
        "status": "LOCAL_DECISION_VERIFIED" if verified else "REJECTED",
        "verification_scope": "exact-balance-of-the-declared-fully-wet-flat-bed-finite-volume-witness",
        "request_sha256": raw_digest(request),
        "physical_model_digest": digest,
        "shallow_water": {
            "format": RESULT_FORMAT,
            "profile": PROFILE,
            "mesh_sha256": target["mesh_sha256"],
            "witness_sha256": target["witness_sha256"],
            "gravity_m_per_s2": pm._fq(gravity),
            "signal_speed_m_per_s": pm._fq(signal),
            "inventory_dimensions": [[2, 0, 0, 0, 0, 0, 0], [3, 0, -1, 0, 0, 0, 0]],
            "face_flux_dimensions": [list(_DISCHARGE), list(_MOMENTUM_FLUX)],
            "inventory_si": [list(map(pm._fq, pair)) for pair in inventories],
            "steps": steps,
            "violations": violations,
            "candidate_verified": verified,
            "discrete_balance_established": verified,
            "native_proof_established": False,
            "continuous_dynamics_enclosure_established": False,
            "discretization_error_bound_established": False,
            "physical_qualification_established": False,
        },
    }
