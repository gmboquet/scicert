"""Bind a coupled quadratic RK2 solver packet to an independent trajectory demand."""

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.verifier import json_values
from .dynamics_certificates import _fields, verify_dynamics
from .rational import format_q, rational


REQUEST = "geolean-vector-quadratic-trajectory-request/1"
SOLVER = "scicert-dynamics-certificate/0.6"
RESULT = "scicert-vector-quadratic-trajectory-result/1"
SELECTED_FIELDS = ("scheme", "model", "domain", "initial_time", "initial_state", "initial_error")


def _check_vector_trajectory(request_raw, solver_raw, adopted_digest, limits):
    require(type(request_raw) is bytes and type(solver_raw) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(request_raw) + len(solver_raw) <= limits.bytes, "BYTE_LIMIT")
    require(raw_digest(request_raw) == adopted_digest, "VECTOR_TRAJECTORY_REQUEST_PIN")
    demand = _fields(decode(request_raw, limits), set(SELECTED_FIELDS) |
                     {"format", "final_time", "endpoint", "maximum_error"},
                     "VECTOR_TRAJECTORY_REQUEST_FIELDS")
    require(demand["format"] == REQUEST and demand["scheme"] == "explicit_midpoint",
            "VECTOR_TRAJECTORY_REQUEST_FORMAT")
    solver = decode(solver_raw, limits)
    require(type(solver) is dict and solver.get("format") == SOLVER, "VECTOR_TRAJECTORY_SOLVER_FORMAT")
    require(canonical({key: solver.get(key) for key in SELECTED_FIELDS}, limits) ==
            canonical({key: demand[key] for key in SELECTED_FIELDS}, limits),
            "VECTOR_TRAJECTORY_SOURCE_SCOPE")

    endpoint = demand["endpoint"]
    require(type(endpoint) is list, "VECTOR_TRAJECTORY_SELECTED_ENDPOINT")
    maximum = rational(demand["maximum_error"], limits.input_integer_bits)
    finish = rational(demand["final_time"], limits.input_integer_bits)
    require(maximum >= 0, "VECTOR_TRAJECTORY_ACCURACY")

    outcome = verify_dynamics(solver)
    require(finish == outcome["final_time"], "VECTOR_TRAJECTORY_SELECTED_CLOCK")
    checked_endpoint = outcome["stage_bounds"][-1]["state"]
    require(len(endpoint) == len(checked_endpoint) and
            [rational(value, limits.input_integer_bits) for value in endpoint] == checked_endpoint,
            "VECTOR_TRAJECTORY_SELECTED_ENDPOINT")
    require(outcome["trajectory_error"] <= maximum, "VECTOR_TRAJECTORY_ACCURACY")
    return demand, solver, outcome


def verify_vector_trajectory(request_raw: bytes, solver_raw: bytes, *, adopted_digest: str,
                             limits: Limits | None = None, proof_backend=None) -> dict:
    """Check actual solver stages and the independently selected continuous-error scope.

    An optional owned kernel backend checks the supported original solver packet.
    The independent demand remains a host binding. The trajectory statement is
    conditional on the modeled in-box solution and initial error bound.
    """
    limits = limits or Limits()
    demand, _, outcome = _check_vector_trajectory(request_raw, solver_raw, adopted_digest, limits)
    solver_digest = raw_digest(solver_raw)
    stage_count = outcome["stage_count"]
    radius = format_q(outcome["trajectory_error"])
    result = {
        "format": RESULT, "status": outcome["status"],
        "request_digest": adopted_digest, "solver_digest": solver_digest,
        "final_time": demand["final_time"], "endpoint": demand["endpoint"],
        "maximum_error": demand["maximum_error"], "trajectory_error": radius,
        "stage_count": stage_count, "continuous_half_stage_count": 2 * stage_count,
        "trajectory": json_values(outcome),
        "solution_premises": [
            "The exact solution satisfies the selected coupled ODE and stays in the selected box.",
            "The exact initial solution differs from the selected initial state by at most its declared error.",
        ],
        "native_solver_replayed": False,
        "native_independent_demand_replayed": False,
        "in_box_solution_established": False,
        "physical_qualification_established": False,
    }
    if proof_backend is not None:
        from ..core.dynamics_kernel import replay

        native = replay(solver_raw, proof_backend, budget=Budget(limits))
        claim = native["claim"]
        endpoint = claim["second_next_state"] if stage_count == 2 else claim["next_state"]
        require(native["kernel_checked"] is True and native["source_sha256"] == solver_digest
                and endpoint == demand["endpoint"] and claim["trajectory_error"] == radius,
                "VECTOR_TRAJECTORY_NATIVE_BINDING")
        result["native_solver_replayed"] = True
        result["kernel_evidence"] = native
    return result
