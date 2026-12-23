"""Horizon-specific observable averages and threshold-event enclosures.

Nested affine-reduction or vector-quadratic certificates are fully reverified.
Their realized stage endpoints and accumulated errors, rather than supplied event
witnesses, determine time-average enclosures and event classifications.
"""
from __future__ import annotations

from collections.abc import Mapping
from fractions import Fraction
from typing import Any

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.types import unit_type
from ..core.verifier import json_values
from .dynamics_certificates import _digest, _fields, _nonnegative, verify_dynamics
from .model_reduction import REDUCED_MODEL_FORMAT, _apply, verify_model_reduction
from .rational import format_q, rational
from .vector_trajectory import _check_vector_trajectory


LONG_HORIZON_FORMAT = "scicert-long-horizon-dynamics/0.1"
NONLINEAR_HORIZON_FORMAT = "scicert-long-horizon-dynamics/0.2"
VECTOR_QUADRATIC_FORMAT = "scicert-dynamics-certificate/0.6"
VECTOR_POLYNOMIAL_FORMAT = "scicert-dynamics-certificate/0.7"
_MAX_EVENTS = 64
_MAX_OBSERVABLE_DIMENSION = 8


def _observable(value: Any, state_dimension: int) -> tuple[
        list[list[Fraction]], int, Fraction, Fraction]:
    value = _fields(value, {"dimension", "linear", "lipschitz_bound"}, "OBSERVABLE_FIELDS")
    dimension = value["dimension"]
    require(type(dimension) is int and 1 <= dimension <= _MAX_OBSERVABLE_DIMENSION,
            "OBSERVABLE_DIMENSION")
    linear = value["linear"]
    require(type(linear) is list and len(linear) == dimension, "OBSERVABLE_FIELDS")
    matrix = []
    for row in linear:
        require(type(row) is list and len(row) == state_dimension, "OBSERVABLE_FIELDS")
        matrix.append([rational(entry) for entry in row])
    declared = _nonnegative(value["lipschitz_bound"], "OBSERVABLE_LIPSCHITZ")
    actual = max(sum((abs(entry) for entry in row), Fraction(0)) for row in matrix)
    require(actual <= declared, "OBSERVABLE_LIPSCHITZ")
    return matrix, dimension, declared, actual


def _reduction_segments(trajectory: dict[str, Any], result: dict[str, Any]) -> tuple[
        Fraction, int, Fraction, list[dict[str, Any]]]:
    initial_time = rational(trajectory["initial_time"])
    observable = trajectory["observable"]
    observable_dimension = observable["dimension"]
    observable_linear = [[rational(entry) for entry in row] for row in observable["linear"]]
    prolongation = [[rational(entry) for entry in row] for row in trajectory["prolongation"]]
    initial_reduced = [rational(entry) for entry in trajectory["initial_reduced"]]
    previous_observable = _apply(observable_linear, _apply(prolongation, initial_reduced))
    previous_error = result["observable_lipschitz"] * _nonnegative(
        trajectory["initial_error"], "INITIAL_ERROR")
    previous_time = initial_time
    segments = []
    for stage in result["stage_bounds"]:
        current_observable = stage["reduced_observable"]
        current_error = stage["output_error_bound"]
        require(previous_error <= current_error, "LONG_HORIZON_ERROR_MONOTONICITY")
        segments.append({
            "start": previous_time, "end": stage["end_time"],
            "candidate_start": previous_observable, "candidate_end": current_observable,
            "left_error": previous_error, "right_error": current_error,
        })
        previous_time = stage["end_time"]
        previous_observable = current_observable
        previous_error = current_error
    return initial_time, observable_dimension, previous_error, segments


def _vector_segments(trajectory: dict[str, Any], result: dict[str, Any],
                     observable: Any) -> tuple[Fraction, int, Fraction, list[dict[str, Any]]]:
    state_dimension = trajectory["model"]["dimension"]
    matrix, observable_dimension, observable_bound, _ = _observable(observable, state_dimension)
    initial_time = rational(trajectory["initial_time"])
    initial_state = [rational(entry) for entry in trajectory["initial_state"]]
    previous_observable = _apply(matrix, initial_state)
    previous_error = observable_bound * _nonnegative(
        trajectory["initial_error"], "INITIAL_ERROR")
    previous_time = initial_time
    segments = []
    for raw_stage, stage in zip(trajectory["steps"], result["stage_bounds"]):
        start = rational(raw_stage["start"])
        end = stage["end_time"]
        require(start == previous_time and start < end, "LONG_HORIZON_INTERVAL")
        half = (end - start) / 2
        midpoint_time = start + half
        midpoint_observable = _apply(matrix, stage["midpoint"])
        current_observable = _apply(matrix, stage["state"])
        # The vector profile exposes a macro-end Grönwall bound. Reuse it for
        # both half-stages; this is conservative at the initial and midpoint.
        current_error = observable_bound * stage["accumulated_error"]
        require(previous_error <= current_error, "LONG_HORIZON_ERROR_MONOTONICITY")
        segments.append({
            "start": start, "end": midpoint_time,
            "candidate_start": previous_observable, "candidate_end": midpoint_observable,
            "left_error": previous_error, "right_error": current_error,
        })
        segments.append({
            "start": midpoint_time, "end": end,
            "candidate_start": midpoint_observable, "candidate_end": current_observable,
            "left_error": current_error, "right_error": current_error,
        })
        previous_time = end
        previous_observable = current_observable
        previous_error = current_error
    return initial_time, observable_dimension, previous_error, segments


def _elapsed_at_or_above(endpoints: list[Fraction], width: Fraction,
                         threshold: Fraction, budget: Budget) -> Fraction:
    """Measure the superlevel set of the affine interpolation on one stage."""
    low, high = sorted(endpoints)
    if low >= threshold:
        return width
    if high <= threshold:
        return Fraction(0)
    return budget.fraction(width * (high - threshold) / (high - low))


def verify_long_horizon_dynamics(value: Any) -> dict[str, Any]:
    return _horizon_outcome(value)


def _horizon_outcome(value, checked_vector=None):
    require(type(value) is dict and value.get("format") in {
        LONG_HORIZON_FORMAT, NONLINEAR_HORIZON_FORMAT,
    }, "LONG_HORIZON_FORMAT")
    nonlinear = value["format"] == NONLINEAR_HORIZON_FORMAT
    required = {"format", "trajectory", "statistic_accuracy_bound", "events"}
    if nonlinear:
        required.add("observable")
    value = _fields(value, required, "LONG_HORIZON_FIELDS")
    trajectory = value["trajectory"]
    if nonlinear:
        require(type(trajectory) is dict and trajectory.get("format") in {
            VECTOR_QUADRATIC_FORMAT, VECTOR_POLYNOMIAL_FORMAT,
        }, "LONG_HORIZON_TRAJECTORY_FORMAT")
        result = verify_dynamics(trajectory) if checked_vector is None else checked_vector
        initial_time, observable_dimension, _, segments = _vector_segments(
            trajectory, result, value["observable"])
        polynomial = trajectory["format"] == VECTOR_POLYNOMIAL_FORMAT
        trajectory_profile = "dynamics/v7" if polynomial else "dynamics/v6"
        scheme = ("nested-vector-sparse-polynomial-half-stage-time-average-and-threshold-events/v1"
                  if polynomial else
                  "nested-vector-quadratic-half-stage-time-average-and-threshold-events/v1")
    else:
        require(type(trajectory) is dict and trajectory.get("format") == REDUCED_MODEL_FORMAT,
                "LONG_HORIZON_TRAJECTORY_FORMAT")
        result = verify_model_reduction(trajectory)
        initial_time, observable_dimension, _, segments = _reduction_segments(trajectory, result)
        trajectory_profile = "reduction/v1"
        scheme = "nested-affine-reduction-time-average-and-threshold-events/v1"
    accuracy = _nonnegative(value["statistic_accuracy_bound"], "STATISTIC_ACCURACY_BOUND")
    final_time = result["final_time"]
    horizon = final_time - initial_time
    require(horizon > 0 and segments and segments[-1]["end"] == final_time,
            "LONG_HORIZON_INTERVAL")

    average_numerator = [Fraction(0) for _ in range(observable_dimension)]
    error_numerator = Fraction(0)
    stage_statistics = []
    for segment in segments:
        step = segment["end"] - segment["start"]
        require(step > 0, "LONG_HORIZON_INTERVAL")
        left = segment["candidate_start"]
        right = segment["candidate_end"]
        left_error = segment["left_error"]
        right_error = segment["right_error"]
        require(left_error <= right_error, "LONG_HORIZON_ERROR_MONOTONICITY")
        candidate_average = [(a + b) / 2 for a, b in zip(left, right)]
        for index, entry in enumerate(candidate_average):
            average_numerator[index] += step * entry
        error_numerator += step * right_error
        stage = {
            "start": segment["start"], "end": segment["end"],
            "candidate_average": candidate_average,
            "left_error_bound": left_error, "stage_error_bound": right_error,
            "candidate_start": left, "candidate_end": right,
            "end_enclosure": [
                {"lower": entry - right_error, "upper": entry + right_error} for entry in right
            ],
        }
        if not nonlinear:
            stage.update({
                "reduced_average": candidate_average,
                "reduced_start": left, "reduced_end": right,
            })
        stage_statistics.append(stage)

    candidate_average = [entry / horizon for entry in average_numerator]
    average_error = error_numerator / horizon
    statistic_enclosure = [
        {"lower": entry - average_error, "upper": entry + average_error}
        for entry in candidate_average
    ]
    unresolved = [] if average_error <= accuracy else ["statistic_accuracy_after_growth"]

    events = value["events"]
    require(type(events) is list and len(events) <= _MAX_EVENTS,
            "RESOURCE_LIMIT" if type(events) is list and len(events) > _MAX_EVENTS
            else "LONG_HORIZON_EVENTS")
    event_ids = set()
    event_bounds = []
    duration_budget = Budget()
    for event in events:
        event_fields = {"event_id", "observable_index", "threshold"}
        duration_requested = type(event) is dict and "maximum_elapsed_fraction_width" in event
        if duration_requested:
            event_fields.add("maximum_elapsed_fraction_width")
        event = _fields(event, event_fields, "LONG_HORIZON_EVENT_FIELDS")
        event_id = event["event_id"]
        require(type(event_id) is str and event_id and event_id not in event_ids,
                "LONG_HORIZON_EVENT_IDENTITY")
        event_ids.add(event_id)
        index = event["observable_index"]
        require(type(index) is int and 0 <= index < observable_dimension,
                "EVENT_OBSERVABLE_INDEX")
        threshold = rational(event["threshold"])
        if duration_requested:
            maximum_width = _nonnegative(event["maximum_elapsed_fraction_width"],
                                         "ELAPSED_FRACTION_WIDTH")
            require(maximum_width <= 1, "ELAPSED_FRACTION_WIDTH")
            elapsed_lower = elapsed_upper = Fraction(0)
        stage_classifications = []
        for stage in stage_statistics:
            # Presence only needs one actual endpoint and uses its own error.
            # Exclusion/throughout use the conservative right bound at both ends;
            # the affine candidate then has extremal enclosures at the endpoints.
            left_error = stage["left_error_bound"]
            right_error = stage["stage_error_bound"]
            left = stage["candidate_start"][index]
            right = stage["candidate_end"][index]
            presence_lower = [left - left_error, right - right_error]
            throughout_lower = [left - right_error, right - right_error]
            upper_endpoints = [left + right_error, right + right_error]
            if duration_requested:
                width = stage["end"] - stage["start"]
                elapsed_lower = duration_budget.fraction(elapsed_lower + _elapsed_at_or_above(
                    throughout_lower, width, threshold, duration_budget))
                elapsed_upper = duration_budget.fraction(elapsed_upper + _elapsed_at_or_above(
                    upper_endpoints, width, threshold, duration_budget))
            guaranteed = min(throughout_lower) >= threshold
            if max(presence_lower) >= threshold:
                classification = "PRESENT"
            elif max(upper_endpoints) < threshold:
                classification = "EXCLUDED"
            else:
                classification = "INDETERMINATE"
            stage_classifications.append({
                "start": stage["start"], "end": stage["end"],
                "classification": classification,
                "guaranteed_throughout": guaranteed,
                "presence_lower_endpoints": presence_lower,
                "throughout_lower_endpoints": throughout_lower,
                "upper_endpoints": upper_endpoints,
            })
        classifications = {entry["classification"] for entry in stage_classifications}
        if "PRESENT" in classifications:
            horizon_status = "PRESENT"
        elif "INDETERMINATE" in classifications:
            horizon_status = "INDETERMINATE"
        else:
            horizon_status = "EXCLUDED"
        if horizon_status == "INDETERMINATE":
            unresolved.append("event_indeterminate:" + event_id)
        bounds = {
            "event_id": event_id, "observable_index": index, "threshold": threshold,
            "horizon_status": horizon_status,
            "present_stage_count": sum(
                entry["classification"] == "PRESENT" for entry in stage_classifications),
            "excluded_stage_count": sum(
                entry["classification"] == "EXCLUDED" for entry in stage_classifications),
            "indeterminate_stage_count": sum(
                entry["classification"] == "INDETERMINATE" for entry in stage_classifications),
            "stage_classifications": stage_classifications,
        }
        if duration_requested:
            lower = duration_budget.fraction(elapsed_lower / horizon)
            upper = duration_budget.fraction(elapsed_upper / horizon)
            bounds["elapsed_fraction_at_or_above"] = {
                "lower": lower, "upper": upper, "maximum_width": maximum_width,
            }
            if duration_budget.fraction(upper - lower) > maximum_width:
                unresolved.append("event_elapsed_fraction_accuracy:" + event_id)
        event_bounds.append(bounds)

    not_established = [
        "asymptotic_or_infinite_horizon_convergence", "event_probability_or_frequency",
        "chaotic_predictability", "empirical_or_physical_validation", "production_admission",
    ]
    not_established.append(
        ("general_nonpolynomial_or_stiff_dynamics" if trajectory_profile == "dynamics/v7"
         else "nonquadratic_general_nonlinear_or_stiff_dynamics") if nonlinear
        else "general_nonlinear_or_stiff_dynamics")
    outcome = {
        "status": "OPEN" if unresolved else "BOUND_VERIFIED",
        "scheme": scheme, "trajectory_profile": trajectory_profile,
        "statistic_theorem": "SciCert.Nonlinear.affine_stage_average_enclosure",
        "event_exclusion_theorem": "SciCert.Nonlinear.affine_threshold_exclusion",
        "initial_time": initial_time, "final_time": final_time, "horizon": horizon,
        "stage_count": len(stage_statistics),
        "candidate_time_average": candidate_average,
        "statistic_error_bound": average_error,
        "statistic_accuracy_bound": accuracy,
        "statistic_enclosure": statistic_enclosure,
        "stage_statistics": stage_statistics,
        "event_bounds": event_bounds, "event_count": len(event_bounds),
        "unresolved": unresolved, "not_established": not_established,
        "resource_profile": {
            "maximum_stages": result["resource_profile"]["maximum_stages"],
            "maximum_dimension": result["resource_profile"]["maximum_dimension"],
            "maximum_events": _MAX_EVENTS, "rational_input_max_bits": 4096,
        },
    }
    if not nonlinear:
        outcome["reduced_time_average"] = candidate_average
    return outcome


REGIME_WINDOW_REQUEST = "scicert-regime-window-request/1"
REGIME_WINDOW_PACKET = "scicert-regime-window-report/1"
REGIME_WINDOW_RESULT = "scicert-regime-window-result/1"
_REGIME_CONTEXT = {"clock_digest", "response_digest"}
_REGIME_FIELDS = {"origin_seconds", "support_end_seconds", "center", "scale", "initial_radius", "margin"}
_REGIME_TARGET_FIELDS = {
    "mean": {"before", "after"},
    "point": {"time_seconds", "law_digest", "bias_digest"},
    "jump": {"time_seconds", "left_limit_digest", "right_limit_digest"},
}


def _regime_number(text, budget):
    return budget.fraction(rational(text, budget.limits.input_integer_bits))


def _regime_model(digest, original, budget):
    law = original(digest, "scicert-regime-decay-law/1", _REGIME_CONTEXT | _REGIME_FIELDS)
    model = {key: _regime_number(law[key], budget) for key in _REGIME_FIELDS}
    require(model["origin_seconds"] < model["support_end_seconds"] and model["scale"] > 0
            and model["margin"] > 0 and model["initial_radius"] >= 0,
            "REGIME_WINDOW_LAW")
    return model


def _regime_supported(law, start, end):
    require(law["origin_seconds"] <= start <= end <= law["support_end_seconds"],
            "REGIME_WINDOW_SUPPORT")


def _regime_bias(digest, binding, bias_format, original, budget):
    record = original(digest, bias_format, _REGIME_CONTEXT | set(binding) | {"absolute_error"})
    require(canonical({key: record[key] for key in binding}, budget.limits)
            == canonical(binding, budget.limits), "REGIME_WINDOW_EVIDENCE_BINDING")
    bound = _regime_number(record["absolute_error"], budget)
    require(bound >= 0, "REGIME_WINDOW_BIAS")
    return bound


def _regime_transient(law, elapsed, budget):
    spinup = budget.fraction(1 + law["margin"] * elapsed)
    return budget.fraction(law["scale"] * law["initial_radius"] / spinup)


def _regime_mean(target, original, budget):
    windows = []
    for side in ("before", "after"):
        row = _fields(target[side], {"law_digest", "bias_digest", "support_seconds"},
                      "REGIME_WINDOW_MEAN_FIELDS")
        support = row["support_seconds"]
        require(type(support) is list and len(support) == 2, "REGIME_WINDOW_SUPPORT")
        start, end = (_regime_number(value, budget) for value in support)
        require(start < end, "REGIME_WINDOW_SUPPORT")
        law = _regime_model(row["law_digest"], original, budget)
        _regime_supported(law, start, end)
        if side == "after":
            require(windows[0]["end"] == start == law["origin_seconds"], "REGIME_WINDOW_TRANSITION")
        duration = budget.fraction(end - start)
        elapsed = budget.fraction(start - law["origin_seconds"])
        averaging = min(1, budget.fraction(1 / (law["margin"] * duration)))
        transient = budget.fraction(_regime_transient(law, elapsed, budget) * averaging)
        bias = _regime_bias(row["bias_digest"],
                            {"law_digest": row["law_digest"], "support_seconds": support},
                            "scicert-regime-mean-bias/1", original, budget)
        windows.append({"start": start, "end": end, "duration": duration,
                        "center": law["center"], "transient": transient, "bias": bias})

    left, right = windows
    width = budget.fraction(right["end"] - left["start"])
    center, transient, bias = (
        budget.fraction((left["duration"] * left[key] + right["duration"] * right[key]) / width)
        for key in ("center", "transient", "bias")
    )
    return (
        {"kind": "mean", "center": format_q(center), "transient": format_q(transient),
         "discretization": format_q(bias)},
        center, budget.fraction(transient + bias),
    )


def _regime_point(target, time, original, budget):
    law = _regime_model(target["law_digest"], original, budget)
    _regime_supported(law, time, time)
    bias = _regime_bias(target["bias_digest"],
                        {"law_digest": target["law_digest"], "time_seconds": target["time_seconds"]},
                        "scicert-regime-point-bias/1", original, budget)
    elapsed = budget.fraction(time - law["origin_seconds"])
    return law["center"], budget.fraction(_regime_transient(law, elapsed, budget) + bias)


def _regime_jump(target, time, original, budget):
    limits = []
    for side in ("left", "right"):
        record = original(target[f"{side}_limit_digest"], "scicert-regime-one-sided-limit/1",
                          _REGIME_CONTEXT | {"side", "law_digest", "time_seconds", "center", "radius"})
        require(record["side"] == side and record["time_seconds"] == target["time_seconds"],
                "REGIME_WINDOW_LIMIT_BINDING")
        law = _regime_model(record["law_digest"], original, budget)
        _regime_supported(law, time, time)
        if side == "left":
            require(law["origin_seconds"] < time, "REGIME_WINDOW_TRANSITION")
        else:
            require(law["origin_seconds"] == time < law["support_end_seconds"],
                    "REGIME_WINDOW_TRANSITION")
        center = _regime_number(record["center"], budget)
        radius = _regime_number(record["radius"], budget)
        require(radius >= 0, "REGIME_WINDOW_LIMIT_RADIUS")
        limits.append((center, radius))

    (left_center, left_radius), (right_center, right_radius) = limits
    return budget.fraction(right_center - left_center), budget.fraction(left_radius + right_radius)


def verify_regime_window(request_raw: bytes, packet_raw: bytes, *, adopted_digest: str,
                         attachments: Mapping[str, bytes], limits: Limits | None = None) -> dict:
    """Verify conditional two-regime arithmetic on independently selected originals.

    Clock and response originals define the scope. The attached local laws,
    bias bounds and one-sided limit bounds are scientific premises that require
    independent evidence before physical or native qualification.
    """
    budget = Budget(limits)
    limits = budget.limits
    require(type(request_raw) is bytes and type(packet_raw) is bytes, "BYTE_INPUT_REQUIRED")
    require(isinstance(attachments, Mapping), "REGIME_WINDOW_ATTACHMENTS")
    remaining_bytes = limits.bytes - len(request_raw) - len(packet_raw)
    require(remaining_bytes >= 0, "BYTE_LIMIT")
    require(raw_digest(request_raw) == adopted_digest, "REGIME_WINDOW_REQUEST_PIN")
    request = _fields(decode(request_raw, limits),
                      {"format", "target", "maximum_absolute_error"} | _REGIME_CONTEXT,
                      "REGIME_WINDOW_REQUEST")
    packet = _fields(decode(packet_raw, limits), {"format", "request_digest", "report"},
                     "REGIME_WINDOW_PACKET")
    require(request["format"] == REGIME_WINDOW_REQUEST and packet["format"] == REGIME_WINDOW_PACKET,
            "REGIME_WINDOW_FORMAT")
    require(packet["request_digest"] == adopted_digest, "REGIME_WINDOW_TARGET_BINDING")

    target = request["target"]
    require(type(target) is dict and type(target.get("kind")) is str, "REGIME_WINDOW_TARGET")
    kind = target["kind"]
    require(kind in _REGIME_TARGET_FIELDS, "REGIME_WINDOW_TARGET")
    _fields(target, {"kind"} | _REGIME_TARGET_FIELDS[kind], "REGIME_WINDOW_TARGET")
    maximum = _regime_number(request["maximum_absolute_error"], budget)
    require(maximum >= 0, "REGIME_WINDOW_ACCURACY")

    context = {key: request[key] for key in _REGIME_CONTEXT}
    consumed = {}

    def original(digest, document_format, keys):
        nonlocal remaining_bytes
        _digest(digest, "REGIME_WINDOW_DIGEST")
        if digest not in consumed:
            raw = attachments.get(digest)
            require(type(raw) is bytes, "REGIME_WINDOW_ATTACHMENT", digest)
            remaining_bytes -= len(raw)
            require(remaining_bytes >= 0, "BYTE_LIMIT")
            require(raw_digest(raw) == digest, "REGIME_WINDOW_ATTACHMENT_PIN", digest)
            consumed[digest] = decode(raw, limits)
        record = _fields(consumed[digest], {"format"} | keys, "REGIME_WINDOW_ATTACHMENT_FIELDS")
        require(record["format"] == document_format, "REGIME_WINDOW_ATTACHMENT_FORMAT")
        require(all(record[key] == context[key] for key in keys & _REGIME_CONTEXT),
                "REGIME_WINDOW_EVIDENCE_BINDING")
        return record

    clock = original(context["clock_digest"], "scicert-regime-window-clock/1", {"unit", "datum"})
    require(clock["unit"] == "s" and type(clock["datum"]) is str and bool(clock["datum"]),
            "REGIME_WINDOW_CLOCK")
    response = original(context["response_digest"], "scicert-regime-window-response/1", {"quantity", "unit"})
    require(type(response["quantity"]) is str and bool(response["quantity"]), "REGIME_WINDOW_RESPONSE")
    unit_type(response["unit"])

    if kind == "mean":
        expected, center, radius = _regime_mean(target, original, budget)
    else:
        time = _regime_number(target["time_seconds"], budget)
        evaluate = _regime_point if kind == "point" else _regime_jump
        center, radius = evaluate(target, time, original, budget)
        expected = {"kind": kind, "center": format_q(center), "radius": format_q(radius)}
    require(canonical(packet["report"], limits) == canonical(expected, limits),
            "REGIME_WINDOW_REPORT_MISMATCH")
    require(radius <= maximum, "REGIME_WINDOW_ACCURACY")
    return {
        "format": REGIME_WINDOW_RESULT,
        "status": "CONDITIONAL_HOST_ENCLOSURE",
        "request_digest": adopted_digest,
        "packet_digest": raw_digest(packet_raw),
        "input_digests": sorted(consumed),
        **context,
        "quantity": response["quantity"],
        "unit": response["unit"],
        "target": target,
        "report": expected,
        "enclosure": {
            "lower": format_q(budget.fraction(center - radius)),
            "upper": format_q(budget.fraction(center + radius)),
        },
        "maximum_absolute_error": request["maximum_absolute_error"],
        "native_kernel_checked": False,
        "physical_qualification_established": False,
    }


VECTOR_READOUT_REQUEST = "scicert-vector-trajectory-readout-request/1"
VECTOR_READOUT_RESULT = "scicert-vector-trajectory-readout-result/1"


def verify_vector_trajectory_readout(readout_raw: bytes, demand_raw: bytes, solver_raw: bytes, *,
                                    adopted_digest: str, limits: Limits | None = None) -> dict:
    """Evaluate adopted observable and threshold targets on the exact checked trajectory."""
    limits = limits or Limits()
    require(all(type(raw) is bytes for raw in (readout_raw, demand_raw, solver_raw)), "BYTE_INPUT_REQUIRED")
    require(len(readout_raw) + len(demand_raw) + len(solver_raw) <= limits.bytes, "BYTE_LIMIT")
    require(raw_digest(readout_raw) == adopted_digest, "VECTOR_READOUT_REQUEST_PIN")
    readout = _fields(decode(readout_raw, limits), {
        "format", "trajectory_request_digest", "solver_digest", "observable", "statistic_accuracy_bound", "events",
    }, "VECTOR_READOUT_REQUEST")
    require(readout["format"] == VECTOR_READOUT_REQUEST, "VECTOR_READOUT_REQUEST")
    solver_digest = raw_digest(solver_raw)
    require(readout["solver_digest"] == solver_digest, "VECTOR_READOUT_SOLVER_PIN")
    _, solver, checked = _check_vector_trajectory(
        demand_raw, solver_raw, readout["trajectory_request_digest"], limits,
    )

    events = readout["events"]
    require(type(events) is list and len(events) <= _MAX_EVENTS,
            "RESOURCE_LIMIT" if type(events) is list else "LONG_HORIZON_EVENTS")
    event_targets, required_statuses = [], []
    for event in events:
        require(type(event) is dict, "LONG_HORIZON_EVENT_FIELDS")
        required_status = event.get("required_status")
        if "required_status" in event:
            require(required_status in ("PRESENT", "EXCLUDED"), "VECTOR_READOUT_EVENT_STATUS")
        required_statuses.append(required_status)
        event_targets.append({key: value for key, value in event.items() if key != "required_status"})

    result = _horizon_outcome({
        "format": NONLINEAR_HORIZON_FORMAT, "trajectory": solver,
        "observable": readout["observable"],
        "statistic_accuracy_bound": readout["statistic_accuracy_bound"],
        "events": event_targets,
    }, checked_vector=checked)
    if checked["status"] != "BOUND_VERIFIED":
        result["unresolved"].append("upstream_trajectory_accuracy")
    for required_status, reported in zip(required_statuses, result["event_bounds"], strict=True):
        if required_status is not None and reported["horizon_status"] != required_status:
            result["unresolved"].append("event_required_status_unmet:" + reported["event_id"])
    result["status"] = "OPEN" if result["unresolved"] else "BOUND_VERIFIED"
    return {
        "format": VECTOR_READOUT_RESULT, "status": result["status"],
        "request_digest": adopted_digest,
        "trajectory_request_digest": readout["trajectory_request_digest"], "solver_digest": solver_digest,
        "trajectory_error": format_q(checked["trajectory_error"]),
        "readout": json_values(result),
        "native_kernel_checked": False,
        "in_box_solution_established": False,
        "physical_qualification_established": False,
    }
