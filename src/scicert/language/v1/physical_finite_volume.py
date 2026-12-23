"""Replay a bounded one-dimensional upwind transport discretization."""

from . import physical_models as pm
from .physical_source import _LIMITS, _need
from scicert.core.codec import decode, raw_digest
from scicert.numerics.rational import rational


REQUEST_FORMAT = "scicert-physical-upwind-request/1"
MESH_FORMAT = "scicert-physical-upwind-mesh/1"
CANDIDATE_FORMAT = "scicert-physical-upwind-witness/1"
RESULT_FORMAT = "scicert-physical-upwind-review/1"
PROFILE = "cartesian-first-order-upwind-transport/v1"
_CODE = "PHYSICAL_FINITE_VOLUME"
_VELOCITY = pm._add_dimensions(pm.LENGTH, pm.TIME, -1)
_MAX_CELLS = 256
_MAX_TIME_LEVELS = 128


def _state_constant(constraint, state):
    expression = constraint.expression
    _need(constraint.tolerance is None and type(expression) is pm.Subtract
          and expression.left == pm.ref(state.name) and type(expression.right) is pm.Constant
          and expression.right.value.dimension == state.dimension and expression.right.value.reference_value >= 0,
          _CODE + "_CONDITION", "Use an exact nonnegative constant state value at opening and inflow")
    return expression.right.value.reference_value


def source_spec(model):
    """Lower only the declared constant-speed conservative transport equation."""
    domains = {item.variable: item for item in model.domains}
    _need(domains.keys() == {"t", "x"} and model.time_variable == "t" and domains["x"].dimension == pm.LENGTH
          and domains["t"].dimension == pm.TIME and len(model.states) == len(model.parameters) == len(model.residuals) == 1
          and not model.couplings and not model.predicates and model.stochastic_rate is None,
          _CODE + "_FAMILY", "Upwind replay requires one scalar transport equation on a Cartesian space/time box")
    state, = model.states
    speed, = model.parameters
    equation, = model.residuals
    velocity = speed.value.reference_value
    _need(speed.dimension == _VELOCITY and velocity != 0
          and equation.family == "pde"
          and equation.expression == pm.Subtract(
              pm.derivative(state.name), pm.Negate(pm.Multiply(pm.ref(speed.name), pm.derivative(state.name, "x"))),
          ), _CODE + "_FAMILY", "Expected dt(state) == -(speed * partial(state, x)) with nonzero fixed speed")
    initial = [item for item in model.constraints if type(item) is pm.InitialConstraint]
    boundaries = [item for item in model.constraints if type(item) is pm.BoundaryConstraint]
    _need(len(initial) == len(boundaries) == 1 and len(model.constraints) == 2
          and initial[0].at == {"t": domains["t"].lower}, _CODE + "_CONDITION",
          "Declare exactly one uniform initial condition and the inflow boundary")
    inflow_side = "left" if velocity > 0 else "right"
    location = domains["x"].lower if velocity > 0 else domains["x"].upper
    _need(boundaries[0].at == {"x": location}, _CODE + "_INFLOW_FACE",
          "The boundary must be on the inflow face selected by the source speed")
    return state, domains, velocity, inflow_side, _state_constant(initial[0], state), _state_constant(boundaries[0], state)


def _selected(attachments, pin, format_id, fields, *, code=_CODE + "_ORIGINAL"):
    _need(type(pin) is str, code, "Select an original mesh or witness by digest")
    raw = (attachments or {}).get(pin)
    _need(type(raw) is bytes and 0 < len(raw) <= _LIMITS.bytes and raw_digest(raw) == pin, code,
          "Selected mesh or witness bytes are missing or mismatched")
    document = decode(raw, _LIMITS)
    _need(type(document) is dict and document.keys() == {"format", *fields} and document["format"] == format_id,
          code, "Selected original has the wrong finite-volume schema")
    return document


def _number(value):
    return rational(value, max_bits=pm.DEFAULT_LIMITS.max_rational_bits)


def _exact(value):
    return pm._check_bits(value, pm.DEFAULT_LIMITS, "finite-volume calculation")


def _roster(values, maximum, domain, code):
    _need(type(values) is list and 2 <= len(values) <= maximum, code, "Missing or unbounded coordinate roster")
    result = [_number(value) for value in values]
    _need(result[0] == domain.lower.reference_value and result[-1] == domain.upper.reference_value
          and all(left < right for left, right in zip(result, result[1:])), code,
          "Coordinates must increase strictly and span the exact source domain")
    return result


def verify(model, attachments, request, target):
    """Check every supplied cell at every independently selected time level."""
    state, domains, velocity, inflow_side, opening, inflow = source_spec(model)
    digest = model.digest
    required = {"format", "model", "model_source_sha256", "model_digest", "mesh_sha256", "witness_sha256", "time_levels_s"}
    _need(type(target) is dict and target.keys() == required and target["format"] == REQUEST_FORMAT
          and target["model"] == model.model_id and target["model_source_sha256"] == model.source_sha256
          and target["model_digest"] == digest and model.upwind_mesh_sha256 is not None
          and target["mesh_sha256"] == model.upwind_mesh_sha256 and target["mesh_sha256"] != target["witness_sha256"],
          _CODE + "_REQUEST", "Select the exact model, source-declared mesh and a separate witness")
    mesh = _selected(attachments, target["mesh_sha256"], MESH_FORMAT, {"faces_m"})
    witness = _selected(attachments, target["witness_sha256"], CANDIDATE_FORMAT,
                        {"model_digest", "mesh_sha256", "state", "time_levels_s", "cell_averages_si"})
    _need(witness["model_digest"] == digest and witness["mesh_sha256"] == target["mesh_sha256"]
          and witness["state"] == state.name and witness["time_levels_s"] == target["time_levels_s"],
          _CODE + "_WITNESS", "Witness must use the same source, field, mesh and entire time schedule")
    faces = _roster(mesh["faces_m"], _MAX_CELLS + 1, domains["x"], _CODE + "_MESH")
    time = _roster(target["time_levels_s"], _MAX_TIME_LEVELS, domains["t"], _CODE + "_TIME")
    widths = [_exact(right - left) for left, right in zip(faces, faces[1:])]
    minimum_width = min(widths)
    rows = witness["cell_averages_si"]
    _need(type(rows) is list and len(rows) == len(time)
          and all(type(row) is list and len(row) == len(widths) for row in rows), _CODE + "_WITNESS",
          "Supply every cell average at every independently selected time level")
    states = [list(map(_number, row)) for row in rows]

    def inventory(values):
        total = 0
        for width, value in zip(widths, values, strict=True):
            total = _exact(total + _exact(width * value))
        return total

    supplied_inventory = [inventory(row) for row in states]
    violations, steps = [], []
    if any(value != opening for value in states[0]):
        violations.append({"code": _CODE + "_INITIAL"})
    if any(value < 0 for row in states for value in row):
        violations.append({"code": _CODE + "_NEGATIVE"})
    for index, (left, right) in enumerate(zip(time, time[1:])):
        old, new = states[index:index + 2]
        duration = _exact(right - left)
        distance = _exact(abs(velocity) * duration)
        maximum_courant = _exact(distance / minimum_width)
        _need(maximum_courant <= 1, _CODE + "_CFL", "Every selected time step must satisfy the local Courant bound")
        upwind = [inflow, *old] if velocity > 0 else [*old, inflow]
        flux = [_exact(velocity * value) for value in upwind]
        residuals = [
            _exact(_exact(width * _exact(new[i] - old[i])) - _exact(duration * _exact(flux[i] - flux[i + 1])))
            for i, width in enumerate(widths)
        ]
        change = _exact(supplied_inventory[index + 1] - supplied_inventory[index])
        boundary_change = _exact(duration * _exact(flux[0] - flux[-1]))
        if any(residuals) or change != boundary_change:
            violations.append({"code": _CODE + "_BALANCE", "step": index})
        steps.append({
            "interval_s": [pm._fq(left), pm._fq(right)], "maximum_courant_number": pm._fq(maximum_courant),
            "face_flux_si": list(map(pm._fq, flux)), "cell_balance_residuals_si": list(map(pm._fq, residuals)),
            "signed_boundary_change_si": pm._fq(boundary_change), "inventory_change_si": pm._fq(change),
        })
    verified = not violations
    return {
        "status": "LOCAL_DECISION_VERIFIED" if verified else "REJECTED",
        "verification_scope": "exact-replay-of-declared-upwind-cell-and-inventory-balances",
        "request_sha256": raw_digest(request), "physical_model_digest": digest,
        "finite_volume": {
            "format": RESULT_FORMAT, "profile": PROFILE, "state": state.name, "inflow_face": inflow_side,
            "mesh_sha256": target["mesh_sha256"], "witness_sha256": target["witness_sha256"],
            "velocity_m_per_s": pm._fq(velocity), "inflow_state_si": pm._fq(inflow),
            "inventory_dimension": list(pm._add_dimensions(state.dimension, pm.LENGTH)),
            "face_flux_dimension": list(pm._add_dimensions(state.dimension, _VELOCITY)),
            "inventory_si": list(map(pm._fq, supplied_inventory)), "steps": steps, "violations": violations,
            "candidate_verified": verified, "exact_discrete_conservation_established": verified,
            "continuous_dynamics_enclosure_established": False, "discretization_error_bound_established": False,
            "physical_qualification_established": False, "native_proof_established": False,
        },
    }
