"""Actual producer for the explicitly scoped E2E affine coupling slice.

The frozen ``protocol.json`` is not assumed to exist.  This module therefore
consumes a self-describing source document with these fields::

    format: "scicert-e2e-affine-source/0.1"
    case_id: ASCII string
    model: {slow: {self_rate, other_rate, offset},
            fast: {self_rate, other_rate, offset}}
    initial_time, final_time: reduced rational strings
    initial_state: {slow, fast}
    macro_steps, micro_steps: positive integers
    observation_times: rational strings in the closed time interval
    observation: {linear: two rows of two coefficients, offset: two values}
    domain: {slow: {lower, upper}, fast: {lower, upper}}
    gronwall: {series_degree, growth_bound, accuracy_bound}
    reference_series_degree: nonnegative integer (used by reference.py)

The continuous model is x'=Ax+b.  The producer deliberately uses the existing
frozen-slow/fast-micro/slow-macro explicit-Euler scheme, not the independent
matrix-exponential reference.  Raw observations are controlled, noise-free
affine readouts of the computed candidate field; they are not retained real
measurements and establish no physical qualification.

``execute_producer`` computes every state from the supplied source.  Its
witness is consumable by ``verify_multirate_coupling`` without trusting the
producer's execution status.  ``verify_producer_output`` additionally binds
all reported fields and observations to the complete source and witness.
"""
from __future__ import annotations

import argparse
import json
from fractions import Fraction
from pathlib import Path
from typing import Any

from scicert.core.codec import canonical, digest
from scicert.core.errors import require
from scicert.numerics.dynamics_certificates import _quadratic_residual_bound
from scicert.numerics.multirate_coupling import (
    _e2e_stage_schedule,
    _e2e_validate_source_fields,
    multirate_model_digest,
    multirate_stage_digest,
    multirate_state_digest,
    verify_multirate_coupling,
)
from scicert.numerics.rational import format_q, rational


SOURCE_FORMAT = "scicert-e2e-affine-source/0.1"
OUTPUT_FORMAT = "scicert-e2e-producer-output/0.1"
SCHEME = "frozen-slow-fast-micro-slow-macro/v1"
IMPLEMENTATION = "explicit-euler-frozen-slow-fast-micro-slow-macro/v1"


def source_digest(source: dict[str, Any]) -> str:
    return digest({"format": "scicert-e2e-producer-source/0.1", "source": source})


def _fields(value: Any, names: set[str], code: str = "SOURCE_FIELDS") -> dict[str, Any]:
    require(type(value) is dict and set(value) == names, code)
    return value


def _q(value: Any) -> Fraction:
    return rational(value)


def _model(value: Any) -> dict[str, Fraction]:
    value = _fields(value, {"self_rate", "other_rate", "offset"}, "MODEL_FIELDS")
    return {name: _q(value[name]) for name in ("self_rate", "other_rate", "offset")}


def _parse_source(source: dict[str, Any]) -> dict[str, Any]:
    _e2e_validate_source_fields(source)
    require(source["format"] == SOURCE_FORMAT, "SOURCE_FORMAT")
    require(type(source["case_id"]) is str and source["case_id"], "CASE_IDENTITY")
    models = _fields(source["model"], {"slow", "fast"}, "MODEL_FIELDS")
    slow, fast = _model(models["slow"]), _model(models["fast"])
    initial_time, final_time = _q(source["initial_time"]), _q(source["final_time"])
    require(initial_time < final_time, "TIME_INTERVAL")
    initial = _fields(source["initial_state"], {"slow", "fast"}, "INITIAL_STATE_FIELDS")
    initial_slow, initial_fast = _q(initial["slow"]), _q(initial["fast"])
    macro_steps, durations, ratios = _e2e_stage_schedule(source, initial_time, final_time)
    raw_times = source["observation_times"]
    require(type(raw_times) is list and raw_times, "OBSERVATION_TIMES")
    times = [_q(value) for value in raw_times]
    require(times == sorted(set(times)) and all(initial_time <= t <= final_time for t in times),
            "OBSERVATION_TIMES")
    observation = _fields(source["observation"], {"linear", "offset"}, "OBSERVATION_FIELDS")
    require(type(observation["linear"]) is list and len(observation["linear"]) == 2,
            "OBSERVATION_FIELDS")
    linear = []
    for row in observation["linear"]:
        require(type(row) is list and len(row) == 2, "OBSERVATION_FIELDS")
        linear.append([_q(entry) for entry in row])
    require(type(observation["offset"]) is list and len(observation["offset"]) == 2,
            "OBSERVATION_FIELDS")
    offset = [_q(entry) for entry in observation["offset"]]
    degree = source["reference_series_degree"]
    require(type(degree) is int and 0 <= degree <= 256, "RESOURCE_LIMIT")
    # The existing multirate verifier performs full domain and Grönwall checks.
    return {
        "slow": slow, "fast": fast, "initial_time": initial_time,
        "final_time": final_time, "initial_slow": initial_slow,
        "initial_fast": initial_fast, "macro_steps": macro_steps,
        "durations": durations, "ratios": ratios, "times": times, "linear": linear, "offset": offset,
    }


def _stage_defect(parsed: dict[str, Any], previous_slow: Fraction,
                  slow_state: Fraction, fast_states: list[Fraction],
                  step: Fraction, micro_steps: int) -> Fraction:
    """Recompute the continuous defect of the actual split linear interpolant."""
    slow_model, fast_model = parsed["slow"], parsed["fast"]
    micro_step = step / micro_steps
    bounds = []
    for index in range(micro_steps):
        left, right = fast_states[index:index + 2]
        fast_derivative = (right - left) / micro_step
        slow_derivative = (slow_state - previous_slow) / step

        def fast_residual(tau: Fraction, left=left, right=right,
                          derivative=fast_derivative) -> Fraction:
            fast_point = left + (right - left) * tau
            slow_point = previous_slow + (slow_state - previous_slow) * tau
            return derivative - (fast_model["self_rate"] * fast_point +
                                 fast_model["other_rate"] * slow_point + fast_model["offset"])

        def slow_residual(tau: Fraction, left=left, right=right,
                          derivative=slow_derivative) -> Fraction:
            fast_point = left + (right - left) * tau
            slow_point = previous_slow + (slow_state - previous_slow) * tau
            return derivative - (slow_model["self_rate"] * slow_point +
                                 slow_model["other_rate"] * fast_point + slow_model["offset"])

        bounds.extend((_quadratic_residual_bound(fast_residual)[0],
                       _quadratic_residual_bound(slow_residual)[0]))
    return max(bounds)


def _build_witness(source: dict[str, Any], parsed: dict[str, Any]) -> dict[str, Any]:
    slow, fast = parsed["slow"], parsed["fast"]
    initial_time = parsed["initial_time"]
    previous_slow, previous_fast = parsed["initial_slow"], parsed["initial_fast"]
    stages = []
    start = initial_time
    for step, micro_steps in zip(parsed["durations"], parsed["ratios"], strict=True):
        end = start + step
        fast_states = [previous_fast]
        for _ in range(micro_steps):
            current = fast_states[-1]
            fast_states.append(current + (step / micro_steps) * (
                fast["self_rate"] * current + fast["other_rate"] * previous_slow +
                fast["offset"]))
        slow_state = previous_slow + step * (
            slow["self_rate"] * previous_slow + slow["other_rate"] * fast_states[-1] +
            slow["offset"])
        defect = _stage_defect(parsed, previous_slow, slow_state, fast_states,
                               step, micro_steps)
        stages.append({
            "stage_digest": "sha256:" + "0" * 64,
            "state_digest": "sha256:" + "0" * 64,
            "start": format_q(start), "end": format_q(end),
            "micro_steps": micro_steps, "slow_state": format_q(slow_state),
            "fast_states": [format_q(value) for value in fast_states],
            "defect_bound": format_q(defect), "roundoff_bound": "0/1",
        })
        start = end
        previous_slow, previous_fast = slow_state, fast_states[-1]
    witness = {
        "format": "scicert-multirate-coupling/0.1",
        "model_digest": multirate_model_digest(SCHEME, source["model"]),
        "scheme": SCHEME, "models": source["model"], "domain": source["domain"],
        "initial_time": source["initial_time"], "initial_slow": source["initial_state"]["slow"],
        "initial_fast": source["initial_state"]["fast"], "initial_error": "0/1",
        "stages": stages, "events": [], "gronwall": source["gronwall"],
    }
    for stage in stages:
        stage["state_digest"] = multirate_state_digest(stage)
        stage["stage_digest"] = multirate_stage_digest(witness["model_digest"], stage)
    return witness


def _candidate_at(witness: dict[str, Any], time: Fraction) -> dict[str, str]:
    initial_time = _q(witness["initial_time"])
    if time == initial_time:
        return {"time": format_q(time), "slow": witness["initial_slow"],
                "fast": witness["initial_fast"]}
    previous_slow = _q(witness["initial_slow"])
    for stage in witness["stages"]:
        start, end = _q(stage["start"]), _q(stage["end"])
        if start <= time <= end:
            step = end - start
            slow_state = _q(stage["slow_state"])
            slow = previous_slow + (slow_state - previous_slow) * (time - start) / step
            micro_steps = stage["micro_steps"]
            micro_step = step / micro_steps
            position = (time - start) / micro_step
            index = position.numerator // position.denominator
            if index == micro_steps:
                index -= 1
            tau = position - index
            left = _q(stage["fast_states"][index])
            right = _q(stage["fast_states"][index + 1])
            fast = left + (right - left) * tau
            return {"time": format_q(time), "slow": format_q(slow), "fast": format_q(fast)}
        previous_slow = _q(stage["slow_state"])
    raise AssertionError("validated observation time is outside the witness")


def _trajectory(witness: dict[str, Any]) -> list[dict[str, str]]:
    result = [{"time": witness["initial_time"], "slow": witness["initial_slow"],
               "fast": witness["initial_fast"]}]
    result.extend({"time": stage["end"], "slow": stage["slow_state"],
                   "fast": stage["fast_states"][-1]} for stage in witness["stages"])
    return result


def _observations(fields: list[dict[str, str]], parsed: dict[str, Any]) -> list[dict[str, str]]:
    result = []
    for field in fields:
        state = [_q(field["slow"]), _q(field["fast"])]
        values = [parsed["offset"][i] + sum(parsed["linear"][i][j] * state[j]
                                            for j in range(2)) for i in range(2)]
        result.append({"time": field["time"], "values": [format_q(value) for value in values]})
    return result


def _expected_outputs(source: dict[str, Any], parsed: dict[str, Any],
                      witness: dict[str, Any]) -> tuple[list[dict[str, str]], ...]:
    fields = [_candidate_at(witness, time) for time in parsed["times"]]
    return fields, _trajectory(witness), _observations(fields, parsed)


def verify_producer_output(source: dict[str, Any], output: dict[str, Any]) -> dict[str, Any]:
    """Check source identity, actual dynamics semantics, and every derived artifact."""
    parsed = _parse_source(source)
    _fields(output, {
        "format", "case_id", "source_digest", "implementation", "execution",
        "raw_observations", "candidate_field", "trajectory", "dynamics_witness",
        "verification", "not_established",
    }, "PRODUCER_OUTPUT_FIELDS")
    require(output["format"] == OUTPUT_FORMAT, "PRODUCER_OUTPUT_FORMAT")
    require(output["case_id"] == source["case_id"], "CASE_IDENTITY")
    require(output["source_digest"] == source_digest(source), "SOURCE_IDENTITY")
    require(output["implementation"] == IMPLEMENTATION, "PRODUCER_IMPLEMENTATION")
    witness = output["dynamics_witness"]
    outcome = verify_multirate_coupling(witness)
    require(canonical(witness["models"]) == canonical(source["model"]) and
            canonical(witness["domain"]) == canonical(source["domain"]) and
            canonical(witness["gronwall"]) == canonical(source["gronwall"]),
            "SOURCE_MODEL_BINDING")
    require(witness["initial_time"] == source["initial_time"] and
            witness["initial_slow"] == source["initial_state"]["slow"] and
            witness["initial_fast"] == source["initial_state"]["fast"],
            "INITIAL_STATE_BINDING")
    require(len(witness["stages"]) == parsed["macro_steps"] and
            outcome["final_time"] == parsed["final_time"], "SOURCE_TRAJECTORY_BINDING")
    start = parsed["initial_time"]
    for stage, step, ratio in zip(witness["stages"], parsed["durations"], parsed["ratios"], strict=True):
        end = start + step
        require(stage["micro_steps"] == ratio and _q(stage["start"]) == start and _q(stage["end"]) == end,
                "SOURCE_TRAJECTORY_BINDING")
        start = end
    fields, trajectory, observations = _expected_outputs(source, parsed, witness)
    require(canonical(output["candidate_field"]) == canonical(fields), "CANDIDATE_FIELD_BINDING")
    require(canonical(output["trajectory"]) == canonical(trajectory), "TRAJECTORY_BINDING")
    require(canonical(output["raw_observations"]) == canonical(observations),
            "RAW_OBSERVATION_BINDING")
    verification = {
        "status": outcome["status"], "final_time": format_q(outcome["final_time"]),
        "trajectory_error": format_q(outcome["trajectory_error"]),
    }
    require(canonical(output["verification"]) == canonical(verification),
            "VERIFICATION_BINDING")
    require(output["execution"] == {"status": "COMPLETED"}, "EXECUTION_BINDING")
    require(output["not_established"] == [
        "real_observation_validation", "physical_model_qualification",
        "complete_e2e_pipeline", "production_admission",
    ], "AUTHORITY_BINDING")
    return verification


def execute_producer(source: dict[str, Any]) -> dict[str, Any]:
    """Execute from source parameters and return only JSON-serializable artifacts."""
    parsed = _parse_source(source)
    witness = _build_witness(source, parsed)
    fields, trajectory, observations = _expected_outputs(source, parsed, witness)
    checked = verify_multirate_coupling(witness)
    output = {
        "format": OUTPUT_FORMAT, "case_id": source["case_id"],
        "source_digest": source_digest(source), "implementation": IMPLEMENTATION,
        "execution": {"status": "COMPLETED"}, "raw_observations": observations,
        "candidate_field": fields, "trajectory": trajectory,
        "dynamics_witness": witness,
        "verification": {
            "status": checked["status"], "final_time": format_q(checked["final_time"]),
            "trajectory_error": format_q(checked["trajectory_error"]),
        },
        "not_established": [
            "real_observation_validation", "physical_model_qualification",
            "complete_e2e_pipeline", "production_admission",
        ],
    }
    verify_producer_output(source, output)
    return output


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    source = json.loads(args.source.read_text(encoding="utf-8"))
    result = execute_producer(source)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
