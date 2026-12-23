"""Geometric-series solver for the admitted affine split-step contract."""
from __future__ import annotations

from fractions import Fraction
from typing import Any

from ..core.codec import digest
from ..core.errors import require
from .multirate_coupling import (
    E2E_CLOSED_FORM_IMPLEMENTATION, MULTIRATE_FORMAT, _e2e_readout, _e2e_stage_schedule,
    _e2e_validate_source_fields, _fields, _model, multirate_model_digest,
    multirate_stage_digest, multirate_state_digest, verify_multirate_coupling,
)
from .rational import format_q, rational


IMPLEMENTATION = E2E_CLOSED_FORM_IMPLEMENTATION
SCHEME = "frozen-slow-fast-micro-slow-macro/v1"


def _fast_states(initial: Fraction, gain: Fraction, bias: Fraction, count: int) -> list[Fraction]:
    """Evaluate each affine iterate directly, including the unit-gain limit."""
    if gain == 1:
        return [initial + index * bias for index in range(count + 1)]
    fixed_point = bias / (1 - gain)
    return [fixed_point + gain**index * (initial - fixed_point)
            for index in range(count + 1)]


def _endpoint_defect(slow_model, fast_model, start_slow, end_slow, fast, step):
    # The contract checks a reconstructed affine residual on each aligned
    # fast/slow segment. Its absolute maximum is attained at an endpoint.
    slow_self, slow_other, slow_offset = slow_model
    fast_self, fast_other, fast_offset = fast_model
    slow_derivative = (end_slow - start_slow) / step
    micro_step = step / (len(fast) - 1)
    defect = Fraction(0)
    for left, right in zip(fast, fast[1:]):
        fast_derivative = (right - left) / micro_step
        for slow_state, fast_state in ((start_slow, left), (end_slow, right)):
            slow_residual = slow_derivative - slow_self * slow_state - slow_other * fast_state - slow_offset
            fast_residual = fast_derivative - fast_self * fast_state - fast_other * slow_state - fast_offset
            defect = max(defect, abs(slow_residual), abs(fast_residual))
    return defect


def execute_producer(source: Any) -> dict[str, Any]:
    """Solve each stage from source and emit the existing multirate witness."""
    _e2e_validate_source_fields(source)
    require(source["format"] == "scicert-e2e-affine-source/0.1", "SOURCE_FORMAT")
    require(type(source["case_id"]) is str and source["case_id"], "CASE_IDENTITY")
    initial = _fields(source["initial_state"], {"slow", "fast"}, "INITIAL_STATE_FIELDS")
    previous_slow, previous_fast = rational(initial["slow"]), rational(initial["fast"])
    initial_time, final_time = rational(source["initial_time"]), rational(source["final_time"])
    require(initial_time < final_time, "TIME_INTERVAL")
    _, durations, ratios = _e2e_stage_schedule(source, initial_time, final_time)
    models = _fields(source["model"], {"slow", "fast"}, "MULTIRATE_MODEL_FIELDS")
    slow_model, fast_model = _model(models["slow"]), _model(models["fast"])
    slow_self, slow_other, slow_offset = slow_model
    fast_self, fast_other, fast_offset = fast_model
    model_digest = multirate_model_digest(SCHEME, models)
    start = initial_time
    stages = []
    for step, count in zip(durations, ratios, strict=True):
        micro_step = step / count
        gain = 1 + micro_step * fast_self
        bias = micro_step * (fast_other * previous_slow + fast_offset)
        fast = _fast_states(previous_fast, gain, bias, count)
        slow = (1 + step * slow_self) * previous_slow + step * (slow_other * fast[-1] + slow_offset)
        defect = _endpoint_defect(slow_model, fast_model, previous_slow, slow, fast, step)
        end = start + step
        stage = {
            "start": format_q(start), "end": format_q(end), "micro_steps": count,
            "slow_state": format_q(slow), "fast_states": [format_q(state) for state in fast],
            "defect_bound": format_q(defect), "roundoff_bound": "0/1",
        }
        stage["state_digest"] = multirate_state_digest(stage)
        stage["stage_digest"] = multirate_stage_digest(model_digest, stage)
        stages.append(stage)
        start, previous_slow, previous_fast = end, slow, fast[-1]
    witness = {
        "format": MULTIRATE_FORMAT, "model_digest": model_digest, "scheme": SCHEME,
        "models": models, "domain": source["domain"], "gronwall": source["gronwall"],
        "initial_time": source["initial_time"], "initial_slow": initial["slow"],
        "initial_fast": initial["fast"], "initial_error": "0/1", "events": [], "stages": stages,
    }
    checked = verify_multirate_coupling(witness)
    _, _, _, fields, trajectory, observations = _e2e_readout(source, witness)
    return {
        "format": "scicert-e2e-producer-output/0.1",
        "case_id": source["case_id"],
        "source_digest": digest({"format": "scicert-e2e-producer-source/0.1", "source": source}),
        "implementation": IMPLEMENTATION, "execution": {"status": "COMPLETED"},
        "raw_observations": observations, "candidate_field": fields, "trajectory": trajectory,
        "dynamics_witness": witness,
        "verification": {"status": checked["status"], "final_time": format_q(checked["final_time"]),
                         "trajectory_error": format_q(checked["trajectory_error"])},
        "not_established": ["real_observation_validation", "physical_model_qualification",
                            "complete_e2e_pipeline", "production_admission"],
    }
