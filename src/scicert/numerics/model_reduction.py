"""Certified affine projection/reduced-model trajectory error contracts.

The reduced state evolves under P(AQz+b).  The resolved-minus-prolonged error
satisfies e'=Ae+(I-QP)(AQz+b), whose piecewise-linear defect is recomputed.
"""
from __future__ import annotations

from collections.abc import Mapping
from fractions import Fraction
from typing import Any

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from .dynamics_certificates import _digest, _exp_upper, _fields, _nonnegative
from .rational import format_q, rational


REDUCED_MODEL_FORMAT = "scicert-model-reduction/0.1"
_MAX_DIMENSION = 8
_MAX_STAGES = 512
_MAX_EXP_DEGREE = 256


def _vector(value: Any, dimension: int, code: str) -> list[Fraction]:
    require(type(value) is list and len(value) == dimension, code)
    return [rational(entry) for entry in value]


def _matrix(value: Any, rows: int, columns: int, code: str) -> list[list[Fraction]]:
    require(type(value) is list and len(value) == rows, code)
    return [_vector(row, columns, code) for row in value]


def _apply(matrix: list[list[Fraction]], vector: list[Fraction]) -> list[Fraction]:
    return [sum((entry * vector[index] for index, entry in enumerate(row)), Fraction(0))
            for row in matrix]


def _add(left: list[Fraction], right: list[Fraction]) -> list[Fraction]:
    return [a + b for a, b in zip(left, right)]


def _subtract(left: list[Fraction], right: list[Fraction]) -> list[Fraction]:
    return [a - b for a, b in zip(left, right)]


def _scale(scale: Fraction, vector: list[Fraction]) -> list[Fraction]:
    return [scale * entry for entry in vector]


def _matmul(left: list[list[Fraction]], right: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[sum((left[i][k] * right[k][j] for k in range(len(right))), Fraction(0))
             for j in range(len(right[0]))] for i in range(len(left))]


def verify_model_reduction(value: Any) -> dict[str, Any]:
    value = _fields(value, {
        "format", "model_digest", "resolved", "projection", "prolongation", "observable",
        "domain", "initial_time", "initial_resolved", "initial_reduced", "initial_error",
        "stages", "events", "gronwall",
    }, "REDUCTION_FIELDS")
    require(value["format"] == REDUCED_MODEL_FORMAT, "REDUCTION_FORMAT")
    _digest(value["model_digest"], "CONTINUOUS_MODEL_IDENTITY")
    resolved = _fields(value["resolved"], {"dimension", "linear", "offset"}, "RESOLVED_MODEL_FIELDS")
    dimension = resolved["dimension"]
    require(type(dimension) is int and 1 <= dimension <= _MAX_DIMENSION, "RESOLVED_DIMENSION")
    linear = _matrix(resolved["linear"], dimension, dimension, "RESOLVED_MODEL_FIELDS")
    offset = _vector(resolved["offset"], dimension, "RESOLVED_MODEL_FIELDS")
    projection = value["projection"]
    prolongation = value["prolongation"]
    require(type(projection) is list and projection and type(projection[0]) is list and projection[0],
            "REDUCED_DIMENSION")
    reduced_dimension = len(projection)
    require(reduced_dimension <= _MAX_DIMENSION, "REDUCED_DIMENSION")
    projection = _matrix(projection, reduced_dimension, dimension, "PROJECTION_SHAPE")
    prolongation = _matrix(prolongation, dimension, reduced_dimension, "PROLONGATION_SHAPE")
    identity = _matmul(projection, prolongation)
    for i in range(reduced_dimension):
        for j in range(reduced_dimension):
            require(identity[i][j] == (1 if i == j else 0), "PROJECTION_PROLONGATION_IDENTITY")
    reduced_linear = _matmul(_matmul(projection, linear), prolongation)
    reduced_offset = _apply(projection, offset)

    observable = _fields(value["observable"], {"dimension", "linear", "lipschitz_bound"},
                         "OBSERVABLE_FIELDS")
    observable_dimension = observable["dimension"]
    require(type(observable_dimension) is int and 1 <= observable_dimension <= _MAX_DIMENSION,
            "OBSERVABLE_DIMENSION")
    observable_linear = _matrix(observable["linear"], observable_dimension, dimension,
                                "OBSERVABLE_FIELDS")
    observable_bound = _nonnegative(observable["lipschitz_bound"], "OBSERVABLE_LIPSCHITZ")
    actual_observable_bound = max(sum((abs(entry) for entry in row), Fraction(0))
                                  for row in observable_linear)
    require(actual_observable_bound <= observable_bound, "OBSERVABLE_LIPSCHITZ")
    lipschitz = max(sum((abs(entry) for entry in row), Fraction(0)) for row in linear)

    domain = _fields(value["domain"], {
        "resolved_lower", "resolved_upper", "reduced_lower", "reduced_upper",
    }, "REDUCTION_DOMAIN")
    resolved_lower = _vector(domain["resolved_lower"], dimension, "REDUCTION_DOMAIN")
    resolved_upper = _vector(domain["resolved_upper"], dimension, "REDUCTION_DOMAIN")
    reduced_lower = _vector(domain["reduced_lower"], reduced_dimension, "REDUCTION_DOMAIN")
    reduced_upper = _vector(domain["reduced_upper"], reduced_dimension, "REDUCTION_DOMAIN")
    require(all(a <= b for a, b in zip(resolved_lower, resolved_upper)), "REDUCTION_DOMAIN")
    require(all(a <= b for a, b in zip(reduced_lower, reduced_upper)), "REDUCTION_DOMAIN")

    initial_time = rational(value["initial_time"])
    initial_resolved = _vector(value["initial_resolved"], dimension, "INITIAL_STATE_DOMAIN")
    initial_reduced = _vector(value["initial_reduced"], reduced_dimension, "INITIAL_STATE_DOMAIN")
    require(all(a <= x <= b for a, x, b in zip(resolved_lower, initial_resolved, resolved_upper)),
            "INITIAL_STATE_DOMAIN")
    require(all(a <= x <= b for a, x, b in zip(reduced_lower, initial_reduced, reduced_upper)),
            "INITIAL_STATE_DOMAIN")
    error = _nonnegative(value["initial_error"], "INITIAL_ERROR")
    initial_error_vector = _subtract(initial_resolved, _apply(prolongation, initial_reduced))
    require(max(abs(entry) for entry in initial_error_vector) <= error, "INITIAL_ERROR")
    stages = value["stages"]
    require(type(stages) is list and 0 < len(stages) <= _MAX_STAGES,
            "RESOURCE_LIMIT" if type(stages) is list and len(stages) > _MAX_STAGES else "DYNAMICS_STAGES")
    gronwall = _fields(value["gronwall"], {"series_degree", "growth_bound", "accuracy_bound"},
                       "GRONWALL_FIELDS")
    degree = gronwall["series_degree"]
    require(type(degree) is int and 0 <= degree <= _MAX_EXP_DEGREE,
            "RESOURCE_LIMIT", "Grönwall series degree exceeds the reduction profile")
    growth_bound = _nonnegative(gronwall["growth_bound"], "GROWTH_ENCLOSURE")
    accuracy_bound = _nonnegative(gronwall["accuracy_bound"], "ACCURACY_BOUND")

    previous_time = initial_time
    previous_resolved, previous_reduced = initial_resolved, initial_reduced
    growth = Fraction(1)
    stage_bounds = []
    for stage in stages:
        stage = _fields(stage, {
            "stage_digest", "state_digest", "start", "end", "resolved_state", "reduced_state",
            "defect_bound", "roundoff_bound",
        }, "REDUCTION_STAGE_FIELDS")
        _digest(stage["stage_digest"], "ACTUAL_STAGE_IDENTITY")
        _digest(stage["state_digest"], "REALIZED_STATE_IDENTITY")
        start, end = rational(stage["start"]), rational(stage["end"])
        require(start == previous_time and start < end, "TIME_INTERVAL_COVERAGE")
        step = end - start
        resolved_state = _vector(stage["resolved_state"], dimension, "STAGE_STATE_DOMAIN")
        reduced_state = _vector(stage["reduced_state"], reduced_dimension, "STAGE_STATE_DOMAIN")
        require(all(a <= x <= b for a, x, b in zip(resolved_lower, resolved_state, resolved_upper)),
                "STAGE_STATE_DOMAIN")
        require(all(a <= x <= b for a, x, b in zip(reduced_lower, reduced_state, reduced_upper)),
                "STAGE_STATE_DOMAIN")
        resolved_target = _add(previous_resolved, _scale(step, _add(
            _apply(linear, previous_resolved), offset)))
        reduced_target = _add(previous_reduced, _scale(step, _add(
            _apply(reduced_linear, previous_reduced), reduced_offset)))
        resolved_residuals = [abs(a - b) for a, b in zip(resolved_state, resolved_target)]
        reduced_residuals = [abs(a - b) for a, b in zip(reduced_state, reduced_target)]
        require(all(entry == 0 for entry in resolved_residuals), "RESOLVED_STAGE_EQUATION")
        require(all(entry == 0 for entry in reduced_residuals), "REDUCED_STAGE_EQUATION")

        previous_prolonged = _apply(prolongation, previous_reduced)
        next_prolonged = _apply(prolongation, reduced_state)
        error_left = _subtract(previous_resolved, previous_prolonged)
        error_right = _subtract(resolved_state, next_prolonged)
        error_derivative = _scale(1 / step, _subtract(error_right, error_left))

        def reduced_field(point: list[Fraction]) -> list[Fraction]:
            return _add(_apply(linear, _apply(prolongation, point)), offset)

        previous_closure = _subtract(reduced_field(previous_reduced),
                                     _apply(prolongation, _apply(projection,
                                                                reduced_field(previous_reduced))))
        next_closure = _subtract(reduced_field(reduced_state),
                                 _apply(prolongation, _apply(projection,
                                                            reduced_field(reduced_state))))
        endpoint_defects = []
        for tau, error_point, closure in (
                (Fraction(0), error_left, previous_closure),
                (Fraction(1), error_right, next_closure)):
            residual = _subtract(error_derivative, _add(_apply(linear, error_point), closure))
            endpoint_defects.append((tau, residual))
        component_defects = [max(abs(endpoint[1][i]) for endpoint in endpoint_defects)
                             for i in range(dimension)]
        actual_defect = max(component_defects)
        defect = _nonnegative(stage["defect_bound"], "DEFECT_BOUND")
        require(actual_defect <= defect, "STAGE_DEFECT_BOUND")
        roundoff = _nonnegative(stage["roundoff_bound"], "STEP_ROUNDOFF")
        amplification = _exp_upper(lipschitz * step, degree)
        integrated_growth = step if lipschitz == 0 else (amplification - 1) / lipschitz
        error = error * amplification + defect * integrated_growth + roundoff
        growth *= amplification
        reduced_observable = _apply(observable_linear, next_prolonged)
        resolved_observable = _apply(observable_linear, resolved_state)
        actual_output_error = max(abs(a - b) for a, b in zip(
            resolved_observable, reduced_observable))
        output_error = observable_bound * error
        require(actual_output_error <= output_error, "OUTPUT_ERROR_BOUND")
        stage_bounds.append({
            "end_time": end, "resolved_state": resolved_state, "reduced_state": reduced_state,
            "resolved_equation_residuals": resolved_residuals,
            "reduced_equation_residuals": reduced_residuals,
            "closure_at_start": previous_closure, "closure_at_end": next_closure,
            "component_defects": component_defects, "actual_defect": actual_defect,
            "actual_output_error": actual_output_error, "output_error_bound": output_error,
            "resolved_observable": resolved_observable, "reduced_observable": reduced_observable,
            "observable_enclosure": [{"lower": value - output_error, "upper": value + output_error}
                                     for value in reduced_observable],
            "gronwall_amplification": amplification, "accumulated_error": error,
        })
        previous_time, previous_resolved, previous_reduced = end, resolved_state, reduced_state

    events = value["events"]
    require(type(events) is list, "EVENT_COVERAGE")
    for event in events:
        event = _fields(event, {"start", "end", "witness_digest"}, "EVENT_FIELDS")
        start, end = rational(event["start"]), rational(event["end"])
        require(initial_time <= start <= end <= previous_time, "EVENT_INTERVAL")
        _digest(event["witness_digest"], "EVENT_WITNESS")
    require(growth <= growth_bound, "GROWTH_ENCLOSURE")
    unresolved = [] if stage_bounds[-1]["output_error_bound"] <= accuracy_bound else ["reduced_observable_accuracy"]
    return {
        "status": "OPEN" if unresolved else "BOUND_VERIFIED",
        "scheme": "affine-projection-explicit-euler-closure-error/v1",
        "error_dynamics_theorem": "SciCert.Nonlinear.projection_error_dynamics",
        "defect_theorem": "SciCert.Nonlinear.affine_stage_defect_le_endpoint_max",
        "reduced_linear": reduced_linear, "reduced_offset": reduced_offset,
        "domain_lipschitz": lipschitz, "observable_lipschitz": observable_bound,
        "final_time": previous_time, "trajectory_error": error,
        "output_error_bound": stage_bounds[-1]["output_error_bound"],
        "growth_enclosure": growth, "accuracy_bound": accuracy_bound,
        "stage_count": len(stages), "stage_bounds": stage_bounds,
        "event_count": len(events), "unresolved": unresolved,
        "not_established": [
            "projection_error_at_intermediate_refinements", "unresolved_memory_or_nonlinear_closure",
            "asymptotic_convergence_or_empirical_validation", "event_completeness",
            "physical_model_qualification", "production_admission",
        ],
        "resource_profile": {
            "maximum_dimension": _MAX_DIMENSION, "maximum_stages": _MAX_STAGES,
            "gronwall_series_degree": degree,
            "maximum_gronwall_series_degree": _MAX_EXP_DEGREE,
            "rational_input_max_bits": 4096,
        },
    }


QUADRATIC_REDUCTION_REQUEST = "scicert-quadratic-reaction-reduction-request/1"
QUADRATIC_REDUCTION_PACKET = "scicert-quadratic-reaction-reduction-report/1"
QUADRATIC_REDUCTION_RESULT = "scicert-quadratic-reaction-reduction-result/1"
_QUADRATIC_ORIGINALS = {
    "model": ("scicert-two-cell-quadratic-reaction/1", {"start", "finish", "volume", "rate"}),
    "prior_state": ("scicert-aggregate-reaction-prior/1", {"model_digest", "mobile", "product"}),
    "prior_spread": ("scicert-reaction-prior-spread/1", {"model_digest", "prior_state_digest", "spread_upper"}),
}
_QUADRATIC_DOMAIN = {"maximum_duration", "maximum_coefficient", "maximum_prior_mobile", "maximum_prior_spread"}


def verify_quadratic_reduction(request_raw: bytes, packet_raw: bytes, *, adopted_digest: str,
                               attachments: Mapping[str, bytes], limits: Limits | None = None) -> dict:
    """Check a uniform coarse enclosure for one homogeneous implicit reaction step.

    The selected spread and physical applicability of the common reaction are
    independent premises. The host checks the complete numerical report on the
    exact original request and provides no native or empirical certification.
    """
    budget = Budget(limits)
    limits = budget.limits
    require(type(request_raw) is bytes and type(packet_raw) is bytes, "BYTE_INPUT_REQUIRED")
    require(isinstance(attachments, Mapping), "QUADRATIC_REDUCTION_ATTACHMENTS")
    remaining = limits.bytes - len(request_raw) - len(packet_raw)
    require(remaining >= 0, "BYTE_LIMIT")
    require(raw_digest(request_raw) == adopted_digest, "QUADRATIC_REDUCTION_REQUEST_PIN")
    roles = {role + "_digest" for role in _QUADRATIC_ORIGINALS}
    request = _fields(decode(request_raw, limits), roles | {"format", "domain", "maximum_mean_error"},
                      "QUADRATIC_REDUCTION_REQUEST")
    packet = _fields(decode(packet_raw, limits), {"format", "request_digest", "state", "errors"},
                     "QUADRATIC_REDUCTION_PACKET")
    require(request["format"] == QUADRATIC_REDUCTION_REQUEST
            and packet["format"] == QUADRATIC_REDUCTION_PACKET, "QUADRATIC_REDUCTION_FORMAT")
    require(packet["request_digest"] == adopted_digest, "QUADRATIC_REDUCTION_BINDING")

    decoded = {}
    for role, (document_format, fields) in _QUADRATIC_ORIGINALS.items():
        pin = _digest(request[role + "_digest"], "QUADRATIC_REDUCTION_DIGEST")
        raw = attachments.get(pin)
        require(type(raw) is bytes, "QUADRATIC_REDUCTION_ORIGINAL", role)
        remaining -= len(raw)
        require(remaining >= 0, "BYTE_LIMIT")
        require(raw_digest(raw) == pin, "QUADRATIC_REDUCTION_ORIGINAL_PIN", role)
        record = _fields(decode(raw, limits), fields | {"format"}, "QUADRATIC_REDUCTION_ORIGINAL")
        require(record["format"] == document_format, "QUADRATIC_REDUCTION_ORIGINAL", role)
        decoded[role] = record
    model, prior, spread = (decoded[key] for key in ("model", "prior_state", "prior_spread"))
    require(prior["model_digest"] == spread["model_digest"] == request["model_digest"]
            and spread["prior_state_digest"] == request["prior_state_digest"], "QUADRATIC_REDUCTION_SPREAD_BINDING")

    def number(record, key):
        return budget.fraction(rational(record[key], limits.input_integer_bits))

    duration = budget.fraction(number(model, "finish") - number(model, "start"))
    volume, rate = number(model, "volume"), number(model, "rate")
    require(duration > 0 and volume > 0 and rate >= 0, "QUADRATIC_REDUCTION_DOMAIN")
    coefficient = budget.fraction(duration * rate / volume ** 2)
    before_mobile, before_product = number(prior, "mobile"), number(prior, "product")
    spread_upper = number(spread, "spread_upper")
    domain = _fields(request["domain"], _QUADRATIC_DOMAIN, "QUADRATIC_REDUCTION_DOMAIN")
    require(duration <= number(domain, "maximum_duration")
            and coefficient <= number(domain, "maximum_coefficient")
            and 0 <= before_mobile <= number(domain, "maximum_prior_mobile")
            and before_product >= 0 and 0 <= spread_upper <= number(domain, "maximum_prior_spread"),
            "QUADRATIC_REDUCTION_DOMAIN")

    state = _fields(packet["state"], {"mobile", "product", "concentration"}, "QUADRATIC_REDUCTION_STATE")
    mobile = number(state, "mobile")
    require(0 <= mobile <= before_mobile, "QUADRATIC_REDUCTION_STATE")
    product = budget.fraction(before_mobile + before_product - mobile)
    paired_volume = budget.fraction(2 * volume)
    concentration = budget.fraction(mobile / paired_volume)
    closure = budget.fraction(coefficient * spread_upper ** 2 / 4)
    residual = budget.fraction(abs(mobile + coefficient * mobile ** 2 / 2 + closure - before_mobile))
    mass_radius = budget.fraction(residual + closure)
    concentration_radius = budget.fraction(mass_radius / paired_volume)
    expected = {
        "state": {"mobile": format_q(mobile), "product": format_q(product),
                  "concentration": format_q(concentration)},
        "errors": {"closure_center": format_q(closure), "closure_radius": format_q(closure),
                   "solver_residual": format_q(residual), "mass_radius": format_q(mass_radius),
                   "concentration_radius": format_q(concentration_radius)},
    }
    require(canonical({key: packet[key] for key in expected}, limits) == canonical(expected, limits),
            "QUADRATIC_REDUCTION_REPORT_MISMATCH")
    require(concentration_radius <= number(request, "maximum_mean_error"),
            "QUADRATIC_REDUCTION_ACCURACY")
    return {
        "format": QUADRATIC_REDUCTION_RESULT,
        "status": "CONDITIONAL_HOST_REDUCTION",
        "request_digest": adopted_digest,
        "packet_digest": raw_digest(packet_raw),
        **{role: request[role] for role in sorted(roles)},
        "duration": format_q(duration),
        "effective_coefficient": format_q(coefficient),
        "checked_domain": domain,
        "maximum_mean_error": request["maximum_mean_error"],
        "retained_prior_spread": format_q(spread_upper),
        **expected,
        "native_kernel_checked": False,
        "physical_qualification_established": False,
    }
