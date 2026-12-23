"""Independent exact-affine reference for the E2E producer slice.

This module does not import the producer or its time-stepping helpers.  For
x'=Ax+b it exponentiates the augmented 3-by-3 matrix ``[[A,b],[0,0]]`` with
exact rational Taylor arithmetic.  Each emitted state includes a rigorous
truncation enclosure derived from the augmented matrix norm and geometric
series tail.  Thus the reference algorithm differs from the producer's split
explicit-Euler trajectory while consuming the same source document described
in ``producer.py``.

The local witness checker is deliberately separate from production admission:
it checks source identity, series states, digest binding and observation
readouts.  It does not assert physical qualification, native proof, empirical
validation, or a complete E2E pipeline.
"""
from __future__ import annotations

import argparse
import json
from fractions import Fraction
from itertools import accumulate
from math import factorial
from pathlib import Path
from typing import Any

from scicert.core.codec import canonical, digest
from scicert.core.errors import require
from scicert.numerics.multirate_coupling import _e2e_stage_schedule, _e2e_validate_source_fields
from scicert.numerics.rational import format_q, rational


SOURCE_FORMAT = "scicert-e2e-affine-source/0.1"
OUTPUT_FORMAT = "scicert-e2e-reference-output/0.1"
WITNESS_FORMAT = "scicert-e2e-affine-reference-witness/0.1"
IMPLEMENTATION = "augmented-affine-matrix-exponential-rational-taylor/v1"


def source_digest(source: dict[str, Any]) -> str:
    # Same public identity convention as the producer, implemented independently.
    return digest({"format": "scicert-e2e-producer-source/0.1", "source": source})


def _fields(value: Any, names: set[str], code: str) -> dict[str, Any]:
    require(type(value) is dict and set(value) == names, code)
    return value


def _q(value: Any) -> Fraction:
    return rational(value)


def _parse_source(source: dict[str, Any]) -> dict[str, Any]:
    _e2e_validate_source_fields(source)
    require(source["format"] == SOURCE_FORMAT, "SOURCE_FORMAT")
    require(type(source["case_id"]) is str and source["case_id"], "CASE_IDENTITY")
    _fields(source["model"], {"slow", "fast"}, "MODEL_FIELDS")
    matrix = []
    offset = []
    for component in ("slow", "fast"):
        model = _fields(source["model"][component],
                        {"self_rate", "other_rate", "offset"}, "MODEL_FIELDS")
        self_rate, other_rate = _q(model["self_rate"]), _q(model["other_rate"])
        # State coordinates are always (slow, fast), unlike the named model fields.
        matrix.append([self_rate, other_rate] if component == "slow"
                      else [other_rate, self_rate])
        offset.append(_q(model["offset"]))
    initial = _fields(source["initial_state"], {"slow", "fast"}, "INITIAL_STATE_FIELDS")
    initial_state = [_q(initial["slow"]), _q(initial["fast"])]
    initial_time, final_time = _q(source["initial_time"]), _q(source["final_time"])
    require(initial_time < final_time, "TIME_INTERVAL")
    _, durations, _ = _e2e_stage_schedule(source, initial_time, final_time)
    require(type(source["observation_times"]) is list and source["observation_times"],
            "OBSERVATION_TIMES")
    times = [_q(value) for value in source["observation_times"]]
    require(times == sorted(set(times)) and all(initial_time <= t <= final_time for t in times),
            "OBSERVATION_TIMES")
    observation = _fields(source["observation"], {"linear", "offset"}, "OBSERVATION_FIELDS")
    require(type(observation["linear"]) is list and len(observation["linear"]) == 2,
            "OBSERVATION_FIELDS")
    linear = []
    for row in observation["linear"]:
        require(type(row) is list and len(row) == 2, "OBSERVATION_FIELDS")
        linear.append([_q(value) for value in row])
    require(type(observation["offset"]) is list and len(observation["offset"]) == 2,
            "OBSERVATION_FIELDS")
    observation_offset = [_q(value) for value in observation["offset"]]
    degree = source["reference_series_degree"]
    require(type(degree) is int and 0 <= degree <= 256, "RESOURCE_LIMIT")
    return {
        "matrix": matrix, "offset": offset, "initial_state": initial_state,
        "initial_time": initial_time, "final_time": final_time,
        "macro_times": list(accumulate(durations, initial=initial_time)), "times": times, "linear": linear,
        "observation_offset": observation_offset, "degree": degree,
    }


def _model_digest(source: dict[str, Any]) -> str:
    return digest({"format": "scicert-e2e-affine-reference-model/0.1",
                   "model": source["model"]})


def _series_state(parsed: dict[str, Any], time: Fraction,
                  degree: int) -> tuple[list[Fraction], list[Fraction]]:
    """Return the Taylor partial sum and a componentwise rigorous tail bound."""
    dt = time - parsed["initial_time"]
    require(dt >= 0, "REFERENCE_TIME")
    matrix = parsed["matrix"]
    offset = parsed["offset"]
    initial = parsed["initial_state"]
    augmented_norm = max(sum(abs(value) for value in matrix[i]) + abs(offset[i])
                         for i in range(2))
    z = dt * augmented_norm
    ratio = z / (degree + 2)
    require(ratio < 1, "REFERENCE_SERIES_TAIL")

    # y=(x,1) obeys y'=M*y.  Recurrence avoids any producer integration code.
    term = [initial[0], initial[1], Fraction(1)]
    total = term.copy()
    for order in range(1, degree + 1):
        previous = term
        term = [
            dt * (matrix[0][0] * previous[0] + matrix[0][1] * previous[1] +
                  offset[0] * previous[2]) / order,
            dt * (matrix[1][0] * previous[0] + matrix[1][1] * previous[1] +
                  offset[1] * previous[2]) / order,
            Fraction(0),
        ]
        total = [total[i] + term[i] for i in range(3)]

    initial_norm = max(abs(initial[0]), abs(initial[1]), Fraction(1))
    next_term = initial_norm * z ** (degree + 1) / factorial(degree + 1)
    tail = next_term / (1 - ratio)
    return total[:2], [tail, tail]


def constant_offset_reference(source, component, interval):
    """Enclose the state and readouts for every fixed offset in the interval.

    The exact solution and each readout depend affinely on the offset. The
    hull of the independently bounded endpoint responses covers the whole
    interval, including the effect of a negative observation coefficient.
    """
    parsed = _parse_source(source)
    require(component in ("slow", "fast") and interval[0] <= interval[1], "REFERENCE_OFFSET")
    index = ("slow", "fast").index(component)
    endpoint_models = []
    for value in interval:
        offsets = parsed["offset"].copy()
        offsets[index] = value
        endpoint_models.append({**parsed, "offset": offsets})
    samples = {
        time: [_series_state(model, time, parsed["degree"]) for model in endpoint_models]
        for time in sorted(set(parsed["times"]) | {parsed["final_time"]})
    }
    observations = {}
    for time in parsed["times"]:
        readouts = []
        for coefficients, offset in zip(parsed["linear"], parsed["observation_offset"], strict=True):
            bounds = []
            for state, tail in samples[time]:
                center = offset + sum(a*x for a, x in zip(coefficients, state, strict=True))
                radius = sum(abs(a)*r for a, r in zip(coefficients, tail, strict=True))
                bounds.append((center - radius, center + radius))
            readouts.append((min(row[0] for row in bounds), max(row[1] for row in bounds)))
        observations[time] = readouts
    endpoints = samples[parsed["final_time"]]
    terminal = [
        (min(state[i] - tail[i] for state, tail in endpoints),
         max(state[i] + tail[i] for state, tail in endpoints))
        for i in range(2)
    ]
    return terminal, observations


def _required_times(parsed: dict[str, Any]) -> list[Fraction]:
    return sorted(set(parsed["macro_times"] + parsed["times"]))


def _state_entry(identity: str, parsed: dict[str, Any], time: Fraction,
                 degree: int) -> dict[str, Any]:
    state, bound = _series_state(parsed, time, degree)
    entry = {
        "time": format_q(time), "state": [format_q(value) for value in state],
        "truncation_bound": [format_q(value) for value in bound],
    }
    entry["state_digest"] = digest({
        "format": "scicert-e2e-affine-reference-state/0.1",
        "source_digest": identity, **entry,
    })
    return entry


def _build_witness(source: dict[str, Any], parsed: dict[str, Any]) -> dict[str, Any]:
    identity = source_digest(source)
    return {
        "format": WITNESS_FORMAT, "source_digest": identity,
        "model_digest": _model_digest(source), "series_degree": parsed["degree"],
        "initial_time": source["initial_time"], "initial_state": source["initial_state"],
        "states": [_state_entry(identity, parsed, time, parsed["degree"])
                   for time in _required_times(parsed)],
    }


def verify_reference_witness(source: dict[str, Any], witness: dict[str, Any]) -> dict[str, Any]:
    """Recompute every Taylor state and tail; do not trust a status label."""
    parsed = _parse_source(source)
    _fields(witness, {
        "format", "source_digest", "model_digest", "series_degree",
        "initial_time", "initial_state", "states",
    }, "REFERENCE_WITNESS_FIELDS")
    require(witness["format"] == WITNESS_FORMAT, "REFERENCE_WITNESS_FORMAT")
    identity = source_digest(source)
    require(witness["source_digest"] == identity, "SOURCE_IDENTITY")
    require(witness["model_digest"] == _model_digest(source), "CONTINUOUS_MODEL_IDENTITY")
    require(witness["series_degree"] == parsed["degree"], "REFERENCE_SERIES_BINDING")
    require(witness["initial_time"] == source["initial_time"] and
            canonical(witness["initial_state"]) == canonical(source["initial_state"]),
            "INITIAL_STATE_BINDING")
    require(type(witness["states"]) is list, "REFERENCE_STATE_COVERAGE")
    for entry in witness["states"]:
        _fields(entry, {"time", "state", "truncation_bound", "state_digest"},
                "REFERENCE_STATE_FIELDS")
        body = {key: entry[key] for key in ("time", "state", "truncation_bound")}
        expected_digest = digest({
            "format": "scicert-e2e-affine-reference-state/0.1",
            "source_digest": identity, **body,
        })
        require(entry["state_digest"] == expected_digest, "REALIZED_STATE_IDENTITY")
    expected = [_state_entry(identity, parsed, time, parsed["degree"])
                for time in _required_times(parsed)]
    require(canonical(witness["states"]) == canonical(expected), "REFERENCE_SERIES_BINDING")
    maximum = max((_q(value) for entry in expected for value in entry["truncation_bound"]),
                  default=Fraction(0))
    return {
        "status": "BOUND_VERIFIED", "scheme": IMPLEMENTATION,
        "state_count": len(expected), "max_truncation_error": format_q(maximum),
        "not_established": ["native_profile_replay", "physical_model_qualification",
                            "production_admission"],
    }


def _by_time(witness: dict[str, Any]) -> dict[str, list[str]]:
    return {entry["time"]: entry["state"] for entry in witness["states"]}


def _derived_outputs(source: dict[str, Any], parsed: dict[str, Any],
                     witness: dict[str, Any]) -> tuple[list[dict[str, Any]], ...]:
    states = _by_time(witness)
    fields = [{"time": format_q(time), "state": states[format_q(time)]}
              for time in parsed["times"]]
    trajectory = [{"time": format_q(time), "state": states[format_q(time)]}
                  for time in parsed["macro_times"]]
    observations = []
    for field in fields:
        state = [_q(value) for value in field["state"]]
        values = [parsed["observation_offset"][i] +
                  sum(parsed["linear"][i][j] * state[j] for j in range(2))
                  for i in range(2)]
        observations.append({"time": field["time"],
                             "values": [format_q(value) for value in values]})
    return fields, trajectory, observations


def verify_reference_output(source: dict[str, Any], output: dict[str, Any]) -> dict[str, Any]:
    parsed = _parse_source(source)
    _fields(output, {
        "format", "case_id", "source_digest", "implementation", "execution",
        "raw_observations", "candidate_field", "trajectory", "reference_witness",
        "verification", "not_established",
    }, "REFERENCE_OUTPUT_FIELDS")
    require(output["format"] == OUTPUT_FORMAT, "REFERENCE_OUTPUT_FORMAT")
    require(output["case_id"] == source["case_id"], "CASE_IDENTITY")
    require(output["source_digest"] == source_digest(source), "SOURCE_IDENTITY")
    require(output["implementation"] == IMPLEMENTATION, "REFERENCE_IMPLEMENTATION")
    checked = verify_reference_witness(source, output["reference_witness"])
    fields, trajectory, observations = _derived_outputs(
        source, parsed, output["reference_witness"])
    require(canonical(output["candidate_field"]) == canonical(fields), "CANDIDATE_FIELD_BINDING")
    require(canonical(output["trajectory"]) == canonical(trajectory), "TRAJECTORY_BINDING")
    require(canonical(output["raw_observations"]) == canonical(observations),
            "RAW_OBSERVATION_BINDING")
    verification = {"status": checked["status"], "scheme": IMPLEMENTATION,
                    "max_truncation_error": checked["max_truncation_error"]}
    require(canonical(output["verification"]) == canonical(verification),
            "VERIFICATION_BINDING")
    require(output["execution"] == {"status": "COMPLETED"}, "EXECUTION_BINDING")
    require(output["not_established"] == [
        "real_observation_validation", "physical_model_qualification",
        "complete_e2e_pipeline", "production_admission",
    ], "AUTHORITY_BINDING")
    return verification


def execute_reference(source: dict[str, Any]) -> dict[str, Any]:
    """Independently execute the source and return JSON-serializable artifacts."""
    parsed = _parse_source(source)
    witness = _build_witness(source, parsed)
    fields, trajectory, observations = _derived_outputs(source, parsed, witness)
    checked = verify_reference_witness(source, witness)
    output = {
        "format": OUTPUT_FORMAT, "case_id": source["case_id"],
        "source_digest": source_digest(source), "implementation": IMPLEMENTATION,
        "execution": {"status": "COMPLETED"}, "raw_observations": observations,
        "candidate_field": fields, "trajectory": trajectory,
        "reference_witness": witness,
        "verification": {"status": checked["status"], "scheme": IMPLEMENTATION,
                         "max_truncation_error": checked["max_truncation_error"]},
        "not_established": [
            "real_observation_validation", "physical_model_qualification",
            "complete_e2e_pipeline", "production_admission",
        ],
    }
    verify_reference_output(source, output)
    return output


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    source = json.loads(args.source.read_text(encoding="utf-8"))
    result = execute_reference(source)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
