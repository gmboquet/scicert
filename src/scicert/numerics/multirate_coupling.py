"""Validated two-component affine multirate explicit-Euler coupling.

Fast microsteps use the macro-start slow state; the slow macro-step uses the
final fast microstate. Continuous defects are evaluated against the original
coupled field, so splitting, lag and linear-interpolation errors are not erased.
"""
from __future__ import annotations

from collections.abc import Mapping
from fractions import Fraction
from itertools import pairwise
from math import ceil, floor
from typing import Any

from .dynamics_certificates import (
    _digest,
    _exp_upper,
    _fields,
    _nonnegative,
)
from .rational import format_q, rational
from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, digest, raw_digest
from ..core.errors import require


MULTIRATE_FORMAT = "scicert-multirate-coupling/0.1"
FORCED_MULTIRATE_FORMAT = "scicert-forced-multirate-history/0.1"
MOVING_BOX_SCHEDULE_REQUEST = "scicert-moving-box-exchange-schedule-request/1"
MOVING_BOX_SCHEDULE_RESULT = "scicert-moving-box-exchange-schedule-result/1"
FORCING_ENCLOSURE_FORMAT = "scicert-e2e-forcing-enclosure/0.1"
E2E_STEPPED_IMPLEMENTATION = "explicit-euler-frozen-slow-fast-micro-slow-macro/v1"
E2E_CLOSED_FORM_IMPLEMENTATION = "geometric-affine-split-endpoint-defect/v1"
_E2E_IMPLEMENTATIONS = (E2E_STEPPED_IMPLEMENTATION, E2E_CLOSED_FORM_IMPLEMENTATION)
_MAX_MACRO_STEPS = 512
_MAX_MICRO_STEPS = 64
_MAX_EXP_DEGREE = 256


def _moving_box_partition_for_window(partition, begin, end):
    from .moving_grid_transfer import _edges_at

    times, axes, cells, ids = partition
    interior = [time for time in times if begin < time < end]
    knots = [begin, *interior, end]
    snapshots = [_edges_at(times, axes, time) for time in knots]
    return knots, list(zip(*snapshots, strict=True)), cells, ids


def moving_box_exchange_schedule(request_raw: bytes, *, adopted_digest: str,
                                 attachments: Mapping[str, bytes], limits: Limits | None = None) -> dict:
    """Derive both oriented swept-area fractions on every adopted exchange window."""
    return _moving_box_exchange_schedule(request_raw, adopted_digest, attachments, Budget(limits))


def _moving_box_exchange_schedule(request_raw, adopted_digest, attachments, budget):
    from .moving_grid_transfer import _exchange, _partition

    require(type(request_raw) is bytes and isinstance(attachments, Mapping), "MOVING_BOX_SCHEDULE_INPUT")
    limits = budget.limits
    require(len(request_raw) <= limits.bytes, "BYTE_LIMIT")
    require(raw_digest(request_raw) == adopted_digest, "MOVING_BOX_SCHEDULE_PIN")
    request = _fields(decode(request_raw, limits), {
        "format", "source_grid", "destination_grid", "macro_knots_s", "exchange_knots_s",
    }, "MOVING_BOX_SCHEDULE_FIELDS")
    require(request["format"] == MOVING_BOX_SCHEDULE_REQUEST, "MOVING_BOX_SCHEDULE_FORMAT")
    raw_grids = []
    used_bytes = len(request_raw)
    for role in ("source_grid", "destination_grid"):
        pin = _digest(request[role], "MOVING_BOX_GRID_PIN")
        original = attachments.get(pin)
        require(type(original) is bytes, "MOVING_BOX_GRID_ORIGINAL", role)
        used_bytes += len(original)
        require(used_bytes <= limits.bytes, "BYTE_LIMIT")
        require(raw_digest(original) == pin, "MOVING_BOX_GRID_PIN", role)
        raw_grids.append(decode(original, limits))
    donor, receiver = raw_grids
    source, destination = _partition(donor), _partition(receiver)
    require(all(partition[2] == [["left", "right"]] for partition in (source, destination)),
            "MOVING_BOX_TOPOLOGY")
    require(all(donor[key] == receiver[key] for key in ("frame", "time_datum", "axes")), "MOVING_BOX_COORDINATES")

    macro_wire, exchange_wire = request["macro_knots_s"], request["exchange_knots_s"]
    require(type(macro_wire) is list and 2 <= len(macro_wire) <= _MAX_MACRO_STEPS + 1 and
            type(exchange_wire) is list and 2 <= len(exchange_wire) <= _MAX_MACRO_STEPS * _MAX_MICRO_STEPS + 1,
            "MOVING_BOX_SCHEDULE_COUNT")
    macro, exchange = [[rational(value, limits.input_integer_bits) for value in knots]
                       for knots in (macro_wire, exchange_wire)]
    require(all(left < right for knots in (macro, exchange) for left, right in pairwise(knots)),
            "MOVING_BOX_SCHEDULE_ORDER")
    horizon = (exchange[0], exchange[-1])
    require(all((times[0], times[-1]) == horizon for times in (macro, source[0], destination[0])),
            "MOVING_BOX_SCHEDULE_HORIZON")
    indices = {time: i for i, time in enumerate(exchange)}
    require(all(time in indices for time in macro), "MOVING_BOX_SCHEDULE_MACRO_ALIGNMENT")
    require(all(indices[end] - indices[begin] <= _MAX_MICRO_STEPS for begin, end in pairwise(macro)),
            "MOVING_BOX_SCHEDULE_COUNT")

    schedule = []
    for begin, end in pairwise(exchange):
        source_window = _moving_box_partition_for_window(source, begin, end)
        destination_window = _moving_box_partition_for_window(destination, begin, end)
        measures, _, overlap, _ = _exchange(source_window, destination_window, budget)
        forward = budget.fraction(overlap.get(("left", "right"), Fraction(0)) / measures["left"])
        reverse = budget.fraction(overlap.get(("right", "left"), Fraction(0)) / measures["right"])
        schedule.append({
            "interval_s": [format_q(begin), format_q(end)],
            "left_to_right_fraction": format_q(forward),
            "right_to_left_fraction": format_q(reverse),
        })
    return {
        "format": MOVING_BOX_SCHEDULE_RESULT,
        "request_digest": adopted_digest,
        "source_grid": request["source_grid"],
        "destination_grid": request["destination_grid"],
        "time_datum": donor["time_datum"],
        "macro_knots_s": macro_wire,
        "exchange_schedule": schedule,
    }


def multirate_model_digest(scheme: Any, models: Any) -> str:
    """Canonical identity of the actual coupled source and selected scheme."""
    return digest({
        "format": "scicert-multirate-model/0.1",
        "scheme": scheme,
        "models": models,
    })


def multirate_state_digest(stage: Any) -> str:
    """Canonical identity of realized states at their actual times and ratio."""
    return digest({
        "format": "scicert-multirate-state/0.1",
        "start": stage["start"],
        "end": stage["end"],
        "micro_steps": stage["micro_steps"],
        "slow_state": stage["slow_state"],
        "fast_states": stage["fast_states"],
    })


def multirate_stage_digest(model_digest: Any, stage: Any) -> str:
    """Canonical identity binding a stage proof to source and realized input."""
    body = {key: item for key, item in stage.items()
            if key not in {"stage_digest", "state_digest"}}
    return digest({
        "format": "scicert-multirate-stage/0.1",
        "model_digest": model_digest,
        "stage": body,
    })


def _model(value: Any) -> tuple[Fraction, Fraction, Fraction]:
    value = _fields(value, {"self_rate", "other_rate", "offset"}, "MULTIRATE_MODEL_FIELDS")
    return (rational(value["self_rate"]), rational(value["other_rate"]),
            rational(value["offset"]))


def _interval(value: Any, code: str) -> tuple[Fraction, Fraction]:
    value = _fields(value, {"lower", "upper"}, code)
    lower, upper = rational(value["lower"]), rational(value["upper"])
    require(lower <= upper, code)
    return lower, upper


def _micro_defect(derivative, model, state, other):
    """Evaluate the affine residual at the two synchronized endpoints."""
    self_rate, other_rate, offset = model
    left, right = (derivative - (self_rate * s + other_rate * o + offset)
                   for s, o in zip(state, other))
    return {"bound": max(abs(left), abs(right)), "critical_tau": Fraction(0), "critical_defect": left}


def verify_multirate_coupling(value: Any) -> dict[str, Any]:
    value = _fields(value, {
        "format", "model_digest", "scheme", "models", "domain", "initial_time",
        "initial_slow", "initial_fast", "initial_error", "stages", "events", "gronwall",
    }, "MULTIRATE_FIELDS")
    require(value["format"] == MULTIRATE_FORMAT, "MULTIRATE_FORMAT")
    require(value["scheme"] == "frozen-slow-fast-micro-slow-macro/v1", "TIME_SCHEME")
    models = _fields(value["models"], {"slow", "fast"}, "MULTIRATE_MODEL_FIELDS")
    slow_self, slow_other, slow_offset = _model(models["slow"])
    fast_self, fast_other, fast_offset = _model(models["fast"])
    model_digest = _digest(value["model_digest"], "CONTINUOUS_MODEL_IDENTITY")
    require(model_digest == multirate_model_digest(value["scheme"], value["models"]),
            "CONTINUOUS_MODEL_IDENTITY")
    domain = _fields(value["domain"], {"slow", "fast"}, "CONTRACTION_DOMAIN")
    slow_lower, slow_upper = _interval(domain["slow"], "CONTRACTION_DOMAIN")
    fast_lower, fast_upper = _interval(domain["fast"], "CONTRACTION_DOMAIN")
    lipschitz = max(abs(slow_self) + abs(slow_other), abs(fast_self) + abs(fast_other))

    initial_time = rational(value["initial_time"])
    initial_slow = rational(value["initial_slow"])
    initial_fast = rational(value["initial_fast"])
    require(slow_lower <= initial_slow <= slow_upper, "INITIAL_STATE_DOMAIN")
    require(fast_lower <= initial_fast <= fast_upper, "INITIAL_STATE_DOMAIN")
    error = _nonnegative(value["initial_error"], "INITIAL_ERROR")
    stages = value["stages"]
    require(type(stages) is list and 0 < len(stages) <= _MAX_MACRO_STEPS,
            "RESOURCE_LIMIT" if type(stages) is list and len(stages) > _MAX_MACRO_STEPS else "DYNAMICS_STAGES")
    gronwall = _fields(value["gronwall"], {
        "series_degree", "growth_bound", "accuracy_bound",
    }, "GRONWALL_FIELDS")
    degree = gronwall["series_degree"]
    require(type(degree) is int and 0 <= degree <= _MAX_EXP_DEGREE,
            "RESOURCE_LIMIT", "Grönwall series degree exceeds the multirate profile")
    growth_bound = _nonnegative(gronwall["growth_bound"], "GROWTH_ENCLOSURE")
    accuracy_bound = _nonnegative(gronwall["accuracy_bound"], "ACCURACY_BOUND")

    previous_time = initial_time
    previous_slow, previous_fast = initial_slow, initial_fast
    growth = Fraction(1)
    stage_bounds = []
    for stage in stages:
        stage = _fields(stage, {
            "stage_digest", "state_digest", "start", "end", "micro_steps",
            "slow_state", "fast_states", "defect_bound", "roundoff_bound",
        }, "MULTIRATE_STAGE_FIELDS")
        stage_digest = _digest(stage["stage_digest"], "ACTUAL_STAGE_IDENTITY")
        state_digest = _digest(stage["state_digest"], "REALIZED_STATE_IDENTITY")
        require(stage_digest == multirate_stage_digest(model_digest, stage),
                "ACTUAL_STAGE_IDENTITY")
        require(state_digest == multirate_state_digest(stage),
                "REALIZED_STATE_IDENTITY")
        start, end = rational(stage["start"]), rational(stage["end"])
        require(start == previous_time and start < end, "TIME_INTERVAL_COVERAGE")
        step = end - start
        micro_steps = stage["micro_steps"]
        require(type(micro_steps) is int and 1 <= micro_steps <= _MAX_MICRO_STEPS,
                "RESOURCE_LIMIT" if type(micro_steps) is int and micro_steps > _MAX_MICRO_STEPS else "MICRO_STEP_RATIO")
        fast_states = stage["fast_states"]
        require(type(fast_states) is list and len(fast_states) == micro_steps + 1,
                "MICRO_STEP_COVERAGE")
        fast_states = [rational(state) for state in fast_states]
        slow_state = rational(stage["slow_state"])
        require(fast_states[0] == previous_fast, "MICRO_STEP_COVERAGE")
        require(slow_lower <= slow_state <= slow_upper, "STAGE_STATE_DOMAIN")
        require(all(fast_lower <= state <= fast_upper for state in fast_states),
                "STAGE_STATE_DOMAIN")
        micro_step = step / micro_steps
        micro_residuals = []
        for index in range(micro_steps):
            target = (fast_states[index] + micro_step *
                      (fast_self * fast_states[index] + fast_other * previous_slow + fast_offset))
            residual = abs(fast_states[index + 1] - target)
            require(residual == 0, "FAST_MICRO_STAGE_EQUATION")
            micro_residuals.append(residual)
        slow_target = previous_slow + step * (
            slow_self * previous_slow + slow_other * fast_states[-1] + slow_offset)
        slow_residual = abs(slow_state - slow_target)
        require(slow_residual == 0, "SLOW_MACRO_STAGE_EQUATION")

        micro_defects = []
        slow_derivative = (slow_state - previous_slow) / step
        slow_increment = (slow_state - previous_slow) / micro_steps
        for index in range(micro_steps):
            fast_pair = fast_states[index:index + 2]
            fast_derivative = (fast_pair[1] - fast_pair[0]) / micro_step
            slow_left = previous_slow + index * slow_increment
            slow_pair = (slow_left, slow_left + slow_increment)
            micro_defects.append({
                "index": index,
                "fast": _micro_defect(fast_derivative, (fast_self, fast_other, fast_offset), fast_pair, slow_pair),
                "slow": _micro_defect(slow_derivative, (slow_self, slow_other, slow_offset), slow_pair, fast_pair),
            })
        actual_defect = max(entry[component]["bound"]
                            for entry in micro_defects for component in ("fast", "slow"))
        defect = _nonnegative(stage["defect_bound"], "DEFECT_BOUND")
        require(actual_defect <= defect, "STAGE_DEFECT_BOUND")
        roundoff = _nonnegative(stage["roundoff_bound"], "STEP_ROUNDOFF")
        amplification = _exp_upper(lipschitz * step, degree)
        integrated_growth = step if lipschitz == 0 else (amplification - 1) / lipschitz
        error = error * amplification + defect * integrated_growth + roundoff
        growth *= amplification
        stage_bounds.append({
            "end_time": end, "micro_steps": micro_steps,
            "slow_state": slow_state, "fast_states": fast_states,
            "fast_micro_equation_residuals": micro_residuals,
            "slow_macro_equation_residual": slow_residual,
            "micro_defects": micro_defects, "actual_defect": actual_defect,
            "gronwall_amplification": amplification, "accumulated_error": error,
        })
        previous_time, previous_slow, previous_fast = end, slow_state, fast_states[-1]

    events = value["events"]
    require(type(events) is list, "EVENT_COVERAGE")
    for event in events:
        event = _fields(event, {"start", "end", "witness_digest"}, "EVENT_FIELDS")
        start, end = rational(event["start"]), rational(event["end"])
        require(initial_time <= start <= end <= previous_time, "EVENT_INTERVAL")
        _digest(event["witness_digest"], "EVENT_WITNESS")
    require(growth <= growth_bound, "GROWTH_ENCLOSURE")
    unresolved = [] if error <= accuracy_bound else ["trajectory_accuracy_after_growth"]
    return {
        "status": "OPEN" if unresolved else "BOUND_VERIFIED",
        "scheme": "two-component-affine-frozen-slow-fast-micro-slow-macro/v1",
        "stage_correspondence": "SciCert.Nonlinear.multirate_stage_residuals_eq_zero_iff",
        "defect_theorem": "SciCert.Nonlinear.affine_segment_residual_le",
        "continuous_defect_includes": ["operator_splitting", "frozen_slow_lag", "linear_interpolation"],
        "domain_lipschitz": lipschitz,
        "final_time": previous_time, "trajectory_error": error,
        "growth_enclosure": growth, "accuracy_bound": accuracy_bound,
        "stage_count": len(stages), "stage_bounds": stage_bounds,
        "event_count": len(events), "unresolved": unresolved,
        "not_established": [
            "higher_order_or_stiff_multirate_convergence", "event_completeness",
            "general_nonlinear_coupling", "empirical_or_physical_validation",
            "production_admission",
        ],
        "resource_profile": {
            "maximum_macro_stages": _MAX_MACRO_STEPS,
            "maximum_micro_steps_per_macro": _MAX_MICRO_STEPS,
            "gronwall_series_degree": degree,
            "maximum_gronwall_series_degree": _MAX_EXP_DEGREE,
            "rational_input_max_bits": 4096,
        },
    }


def fast_window_enclosures(checked, initial_time, window):
    """Bound the fast trajectory over a closed window of an already checked run."""
    lower, upper = window
    require(initial_time <= lower <= upper <= checked["final_time"], "MULTIRATE_WINDOW_SUPPORT")
    pieces = []
    start = initial_time
    point_window = lower == upper
    for index, stage in enumerate(checked["stage_bounds"]):
        end = stage["end_time"]
        left, right = max(start, lower), min(end, upper)
        if left < right or (point_window and left == right):
            states = stage["fast_states"]
            step = (end - start) / stage["micro_steps"]
            first, last = (left - start) / step, (right - start) / step

            def interpolate(position):
                i = min(floor(position), len(states) - 2)
                return states[i] + (position - i) * (states[i + 1] - states[i])

            # The interpolant is affine between knots, so clipped endpoints
            # and interior knots suffice for the exact nominal image.
            values = [interpolate(first), *states[ceil(first):floor(last) + 1], interpolate(last)]
            pieces.append({
                "stage_index": index,
                "time": {"lower": left, "upper": right},
                "nominal": {"lower": min(values), "upper": max(values)},
                "state_error_upper": stage["accumulated_error"],
            })
        start = end
        if end >= upper:
            break
    return pieces


def forced_multirate_history_digest(value: Any) -> str:
    """Bind the complete forced run, including its frozen output tolerance."""
    require(type(value) is dict and "history_digest" in value,
            "FORCED_HISTORY_FIELDS")
    body = {key: item for key, item in value.items() if key != "history_digest"}
    return digest({
        "format": "scicert-forced-multirate-history-identity/0.1",
        "history": body,
    })


def _multirate_candidate_at(witness: dict[str, Any], time: Fraction) -> tuple[
        dict[str, str], int | None]:
    """Reconstruct a producer field and the stage supplying its error bound."""
    initial_time = rational(witness["initial_time"])
    if time == initial_time:
        return ({
            "time": format_q(time), "slow": witness["initial_slow"],
            "fast": witness["initial_fast"],
        }, None)
    previous_slow = rational(witness["initial_slow"])
    for stage_index, stage in enumerate(witness["stages"]):
        start, end = rational(stage["start"]), rational(stage["end"])
        if start <= time <= end:
            step = end - start
            slow_state = rational(stage["slow_state"])
            slow = previous_slow + (slow_state - previous_slow) * (time - start) / step
            micro_steps = stage["micro_steps"]
            micro_step = step / micro_steps
            position = (time - start) / micro_step
            index = position.numerator // position.denominator
            if index == micro_steps:
                index -= 1
            tau = position - index
            left = rational(stage["fast_states"][index])
            right = rational(stage["fast_states"][index + 1])
            fast = left + (right - left) * tau
            return ({
                "time": format_q(time), "slow": format_q(slow), "fast": format_q(fast),
            }, stage_index)
        previous_slow = rational(stage["slow_state"])
    require(False, "OBSERVATION_TIMES")
    raise AssertionError("unreachable")


_E2E_SOURCE_COMMON_FIELDS = {
    "format", "case_id", "model", "initial_time", "initial_state",
    "final_time", "observation_times", "observation", "domain", "gronwall",
    "reference_series_degree",
}
_E2E_SCALAR_SOURCE_FIELDS = _E2E_SOURCE_COMMON_FIELDS | {"macro_steps", "micro_steps"}
_E2E_STAGED_SOURCE_FIELDS = _E2E_SOURCE_COMMON_FIELDS | {
    "macro_steps", "stage_durations", "micro_step_ratios",
}


def _e2e_validate_source_fields(source: Any) -> None:
    require(type(source) is dict and
            set(source) in (_E2E_SCALAR_SOURCE_FIELDS, _E2E_STAGED_SOURCE_FIELDS),
            "SOURCE_FIELDS")


def _e2e_stage_schedule(source: Any, initial_time: Fraction,
                        final_time: Fraction) -> tuple[int, list[Fraction], list[int]]:
    """Decode either the legacy uniform schedule or an exact staged schedule."""
    _e2e_validate_source_fields(source)
    fields = set(source)
    scalar_fields = _E2E_SCALAR_SOURCE_FIELDS
    macro_steps = source["macro_steps"]
    require(type(macro_steps) is int and 1 <= macro_steps <= _MAX_MACRO_STEPS,
            "RESOURCE_LIMIT")
    if fields == scalar_fields:
        micro_steps = source["micro_steps"]
        require(type(micro_steps) is int and 1 <= micro_steps <= _MAX_MICRO_STEPS,
                "RESOURCE_LIMIT")
        step = (final_time - initial_time) / macro_steps
        return macro_steps, [step] * macro_steps, [micro_steps] * macro_steps

    raw_steps = source["stage_durations"]
    raw_micro_steps = source["micro_step_ratios"]
    require(type(raw_steps) is list and type(raw_micro_steps) is list and
            len(raw_steps) == len(raw_micro_steps) == macro_steps,
            "SOURCE_TRAJECTORY_BINDING")
    steps = [rational(value) for value in raw_steps]
    require(all(step > 0 for step in steps) and
            sum(steps, Fraction(0)) == final_time - initial_time,
            "SOURCE_TRAJECTORY_BINDING")
    require(all(type(value) is int and 1 <= value <= _MAX_MICRO_STEPS
                for value in raw_micro_steps), "RESOURCE_LIMIT")
    return macro_steps, steps, raw_micro_steps


def _e2e_readout(source: dict[str, Any], witness: dict[str, Any]) -> tuple:
    """Apply the shared source readout contract to a realized witness."""
    initial_time = rational(source["initial_time"])
    final_time = rational(source["final_time"])
    raw_times = source["observation_times"]
    require(type(raw_times) is list and raw_times, "OBSERVATION_TIMES")
    times = [rational(value) for value in raw_times]
    require(times == sorted(set(times)) and
            all(initial_time <= time <= final_time for time in times),
            "OBSERVATION_TIMES")
    observation = _fields(source["observation"], {"linear", "offset"},
                          "OBSERVATION_FIELDS")
    require(type(observation["linear"]) is list and len(observation["linear"]) == 2,
            "OBSERVATION_FIELDS")
    linear = []
    for row in observation["linear"]:
        require(type(row) is list and len(row) == 2, "OBSERVATION_FIELDS")
        linear.append([rational(entry) for entry in row])
    require(type(observation["offset"]) is list and len(observation["offset"]) == 2,
            "OBSERVATION_FIELDS")
    offset = [rational(entry) for entry in observation["offset"]]
    degree = source["reference_series_degree"]
    require(type(degree) is int and 0 <= degree <= 256, "RESOURCE_LIMIT")

    located_fields = [_multirate_candidate_at(witness, time) for time in times]
    fields = [entry[0] for entry in located_fields]
    trajectory = [{
        "time": witness["initial_time"], "slow": witness["initial_slow"],
        "fast": witness["initial_fast"],
    }]
    trajectory.extend({
        "time": stage["end"], "slow": stage["slow_state"],
        "fast": stage["fast_states"][-1],
    } for stage in witness["stages"])
    observations = []
    for field in fields:
        state = [rational(field["slow"]), rational(field["fast"])]
        values = [offset[i] + sum(linear[i][j] * state[j] for j in range(2))
                  for i in range(2)]
        observations.append({
            "time": field["time"], "values": [format_q(value) for value in values],
        })
    return times, linear, offset, fields, trajectory, observations


def _e2e_producer_binding(source: Any, output: Any, outcome: dict[str, Any]) -> tuple[
        list[Fraction], list[list[Fraction]], list[Fraction], list[dict[str, str]]]:
    """Reverify the read-only producer slice without importing solver code."""
    _e2e_validate_source_fields(source)
    require(source["format"] == "scicert-e2e-affine-source/0.1", "SOURCE_FORMAT")
    require(type(source["case_id"]) is str and source["case_id"], "CASE_IDENTITY")
    output = _fields(output, {
        "format", "case_id", "source_digest", "implementation", "execution",
        "raw_observations", "candidate_field", "trajectory", "dynamics_witness",
        "verification", "not_established",
    }, "PRODUCER_OUTPUT_FIELDS")
    require(output["format"] == "scicert-e2e-producer-output/0.1",
            "PRODUCER_OUTPUT_FORMAT")
    require(output["case_id"] == source["case_id"], "CASE_IDENTITY")
    expected_source_digest = digest({
        "format": "scicert-e2e-producer-source/0.1", "source": source,
    })
    require(output["source_digest"] == expected_source_digest, "SOURCE_IDENTITY")
    require(output["implementation"] in _E2E_IMPLEMENTATIONS, "PRODUCER_IMPLEMENTATION")

    witness = output["dynamics_witness"]
    require(canonical(witness["models"]) == canonical(source["model"]) and
            canonical(witness["domain"]) == canonical(source["domain"]) and
            canonical(witness["gronwall"]) == canonical(source["gronwall"]),
            "SOURCE_MODEL_BINDING")
    initial = _fields(source["initial_state"], {"slow", "fast"}, "INITIAL_STATE_FIELDS")
    initial_time = rational(source["initial_time"])
    final_time = rational(source["final_time"])
    require(initial_time < final_time, "TIME_INTERVAL")
    require(witness["initial_time"] == source["initial_time"] and
            witness["initial_slow"] == initial["slow"] and
            witness["initial_fast"] == initial["fast"], "INITIAL_STATE_BINDING")
    macro_steps, steps, micro_steps = _e2e_stage_schedule(source, initial_time, final_time)
    require(len(witness["stages"]) == macro_steps and outcome["final_time"] == final_time,
            "SOURCE_TRAJECTORY_BINDING")
    start = initial_time
    for stage, step, ratio in zip(witness["stages"], steps, micro_steps, strict=True):
        end = start + step
        require(stage["micro_steps"] == ratio and
                rational(stage["start"]) == start and rational(stage["end"]) == end,
                "SOURCE_TRAJECTORY_BINDING")
        start = end

    times, linear, offset, fields, trajectory, observations = _e2e_readout(source, witness)
    require(canonical(output["candidate_field"]) == canonical(fields),
            "CANDIDATE_FIELD_BINDING")
    require(canonical(output["trajectory"]) == canonical(trajectory),
            "TRAJECTORY_BINDING")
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
    return times, linear, offset, fields


def verify_e2e_producer_output(source: Any, output: Any) -> dict[str, Any]:
    """Verify a registered producer's declared affine witness and raw readouts."""
    require(type(output) is dict and "dynamics_witness" in output, "PRODUCER_OUTPUT_FIELDS")
    outcome = verify_multirate_coupling(output["dynamics_witness"])
    _e2e_producer_binding(source, output, outcome)
    return output["verification"].copy()


def verify_forced_multirate_history(value: Any) -> dict[str, Any]:
    """Propagate a stage forcing enclosure through the verified coupled history.

    The forcing interval is an additive derivative enclosure about the producer's
    affine offset. Its radius is transported by the same checked max-norm
    Grönwall recurrence as the continuous defect. Output intervals also include
    the producer's accumulated numerical error. ``output_tolerance`` is the
    maximum permitted output half-width, not a full-interval width.
    """
    value = _fields(value, {
        "format", "history_digest", "source", "producer_output",
        "forcing_enclosure", "output_tolerance",
    }, "FORCED_HISTORY_FIELDS")
    require(value["format"] == FORCED_MULTIRATE_FORMAT, "FORCED_HISTORY_FORMAT")
    output = value["producer_output"]
    require(type(output) is dict and "dynamics_witness" in output,
            "PRODUCER_OUTPUT_FIELDS")
    # Preserve the existing exact source/stage/state rejection semantics before
    # checking the composite identity or any forcing-only fields.
    outcome = verify_multirate_coupling(output["dynamics_witness"])
    times, linear, offset, fields = _e2e_producer_binding(
        value["source"], output, outcome)
    history_digest = _digest(value["history_digest"], "FORCED_HISTORY_IDENTITY")
    require(history_digest == forced_multirate_history_digest(value),
            "FORCED_HISTORY_IDENTITY")
    output_tolerance = _nonnegative(value["output_tolerance"], "OUTPUT_TOLERANCE")
    require(output_tolerance > 0, "OUTPUT_TOLERANCE")

    forcing = _fields(value["forcing_enclosure"], {
        "format", "source_digest", "component", "stages",
    }, "FORCING_ENCLOSURE_FIELDS")
    require(forcing["format"] == FORCING_ENCLOSURE_FORMAT, "FORCING_ENCLOSURE_FORMAT")
    forcing_source_digest = _digest(forcing["source_digest"], "FORCING_SOURCE_IDENTITY")
    component = forcing["component"]
    require(component in {"slow", "fast"}, "FORCING_COMPONENT")
    witness = output["dynamics_witness"]
    nominal_offset = rational(witness["models"][component]["offset"])
    forcing_stages = forcing["stages"]
    require(type(forcing_stages) is list and
            len(forcing_stages) == len(witness["stages"]), "FORCING_STAGE_COVERAGE")

    lipschitz = outcome["domain_lipschitz"]
    forcing_error = Fraction(0)
    initial_error = rational(witness["initial_error"])
    stage_bounds = []
    for stage, checked, enclosure in zip(
            witness["stages"], outcome["stage_bounds"], forcing_stages):
        enclosure = _fields(enclosure, {
            "stage_digest", "exchange_lag", "lower", "upper",
        }, "FORCING_STAGE_FIELDS")
        require(_digest(enclosure["stage_digest"], "FORCING_STAGE_IDENTITY") ==
                stage["stage_digest"], "FORCING_STAGE_IDENTITY")
        start, end = rational(stage["start"]), rational(stage["end"])
        exchange_lag = _nonnegative(enclosure["exchange_lag"], "EXCHANGE_LAG")
        # The implemented frozen-slow exchange holds the macro-start state for
        # the whole stage; its maximum staleness is therefore exactly one step.
        require(exchange_lag == end - start, "EXCHANGE_LAG")
        lower, upper = rational(enclosure["lower"]), rational(enclosure["upper"])
        require(lower <= upper, "FORCING_INTERVAL")
        require(lower + upper == 2 * nominal_offset, "FORCING_MODEL_BINDING")
        radius = (upper - lower) / 2
        step = end - start
        amplification = checked["gronwall_amplification"]
        integrated_growth = (step if lipschitz == 0 else
                             (amplification - 1) / lipschitz)
        forcing_error = forcing_error * amplification + radius * integrated_growth
        total_error = checked["accumulated_error"] + forcing_error
        stage_bounds.append({
            "end_time": end, "exchange_lag": exchange_lag,
            "forcing_lower": lower, "forcing_upper": upper,
            "forcing_radius": radius, "forcing_error": forcing_error,
            "numerical_error": checked["accumulated_error"],
            "total_state_error": total_error,
        })

    output_bounds = []
    centered_outputs = []
    for time, field in zip(times, fields):
        _, stage_index = _multirate_candidate_at(witness, time)
        state_error = (initial_error if stage_index is None else
                       stage_bounds[stage_index]["total_state_error"])
        state = [rational(field["slow"]), rational(field["fast"])]
        values = []
        centered = []
        for row in range(2):
            center = offset[row] + sum(linear[row][j] * state[j] for j in range(2))
            radius = sum((abs(coefficient) for coefficient in linear[row]),
                         Fraction(0)) * state_error
            values.append({
                "center": center, "lower": center - radius, "upper": center + radius,
                "radius": radius,
            })
            centered.append(center)
        centered_outputs.append(tuple(centered))
        output_bounds.append({"time": time, "values": values})

    max_output_radius = max(entry["radius"] for row in output_bounds
                            for entry in row["values"])
    unresolved = list(outcome["unresolved"])
    if len(set(centered_outputs)) < 2:
        unresolved.append("nonconstant_output")
    if not any(entry["radius"] > 0 for row in output_bounds for entry in row["values"]):
        unresolved.append("nonvacuous_output_bounds")
    if max_output_radius > output_tolerance:
        unresolved.append("useful_output_tolerance")
    return {
        "status": "OPEN" if unresolved else "BOUND_VERIFIED",
        "scheme": "forced-two-component-affine-multirate-history/v1",
        "source_digest": output["source_digest"],
        "history_digest": history_digest,
        "forcing_source_digest": forcing_source_digest,
        "forcing_component": component,
        "dynamics_status": outcome["status"],
        "final_time": outcome["final_time"],
        "growth_enclosure": outcome["growth_enclosure"],
        "numerical_trajectory_error": outcome["trajectory_error"],
        "forcing_error": forcing_error,
        "total_trajectory_error": stage_bounds[-1]["total_state_error"],
        "stage_bounds": stage_bounds,
        "output_bounds": output_bounds,
        "max_output_radius": max_output_radius,
        "output_tolerance": output_tolerance,
        "unresolved": unresolved,
        "native_replay": {
            "status": "OBLIGATION_RETAINED", "established": False,
            "required": "original-byte forced affine multirate history and output propagation",
            "reason": "Existing native dynamics replay covers bounded vector-quadratic RK2 fixtures, not this profile.",
        },
        "not_established": outcome["not_established"] + [
            "upstream_forcing_certificate_replay",
            "native_original_byte_forced_multirate_replay",
            "complete_e2e_pipeline",
        ],
        "resource_profile": outcome["resource_profile"],
    }
