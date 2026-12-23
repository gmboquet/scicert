"""Conditional risk bound for mean transition reward on a fixed time window.

Let P be the nominal transition matrix, r the nominal reward and h the
potential satisfying E_P[r(i, X') + h(X')] = m + h(i). The true conditional
next-state law at every step is within the adopted total-variation budget
of the corresponding row of P, even given the whole past. The true reward
differs from r by at most the adopted absolute error almost surely.

The sum of reward differences from m then splits into the telescoping
boundary h(X_start) - h(X_end), conditional drift from the transition error,
reward error, and a sum of martingale differences. Each difference has
conditional variance at most one quarter of the squared row span of r+h.
Orthogonality and Chebyshev give a finite-window risk bound for any starting
state law. The verifier checks the Poisson identity and arithmetic. The
transition and reward error envelopes are adopted scientific premises. All
clock coordinates and the step duration are in seconds on the pinned clock.
"""
from fractions import Fraction

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.types import unit_type
from ..evidence.vector_observations import _digest, _fields, _label
from .rational import format_q, rational


MODEL = "scicert-finite-state-window-model/1"
REQUEST = "scicert-finite-state-window-request/1"
RESULT = "scicert-finite-state-window-result/1"
ARGUMENTS = ("model_digest", "clock_digest", "quantity", "unit", "window", "risk", "maximum_absolute_error")
ZERO = Fraction(0)
ONE = Fraction(1)


def _bounds(value, max_bits, code):
    require(type(value) is list and len(value) == 2, code)
    start, end = (rational(item, max_bits) for item in value)
    require(start < end, code)
    return start, end


def _read_request(request, limits):
    _fields(request, ("format", *ARGUMENTS), "FINITE_STATE_WINDOW_REQUEST")
    require(request["format"] == REQUEST, "FINITE_STATE_WINDOW_REQUEST")
    _digest(request["model_digest"])
    _digest(request["clock_digest"])
    _label(request["quantity"])
    unit_type(request["unit"])
    max_bits = limits.input_integer_bits
    window = _bounds(request["window"], max_bits, "FINITE_STATE_WINDOW_TIME")
    risk = rational(request["risk"], max_bits)
    tolerance = rational(request["maximum_absolute_error"], max_bits)
    require(0 < risk < 1 and tolerance >= 0, "FINITE_STATE_WINDOW_TOLERANCE")
    return window, risk, tolerance


def check_arguments(value):
    _read_request({key: value[key] for key in ARGUMENTS} | {"format": REQUEST}, Limits())


def _vector(row, size, budget, code):
    require(type(row) is list and len(row) == size, code)
    return [rational(value, budget.limits.input_integer_bits) for value in row]


def _poisson_spans(model, budget):
    states = model["states"]
    require(type(states) is list and states, "FINITE_STATE_WINDOW_STATES")
    for state in states:
        _label(state)
    size = len(states)
    require(len(set(states)) == size, "FINITE_STATE_WINDOW_STATES")
    probabilities, rewards = model["transition"], model["reward"]
    require(all(type(matrix) is list and len(matrix) == size for matrix in (probabilities, rewards)),
            "FINITE_STATE_WINDOW_MATRIX")
    witness = model["poisson_witness"]
    _fields(witness, ("mean", "potential"), "FINITE_STATE_WINDOW_POISSON")
    mean = rational(witness["mean"], budget.limits.input_integer_bits)
    potential = _vector(witness["potential"], size, budget, "FINITE_STATE_WINDOW_POISSON")
    span = ZERO
    for i, (law, reward) in enumerate(zip(probabilities, rewards, strict=True)):
        law = _vector(law, size, budget, "FINITE_STATE_WINDOW_TRANSITION")
        reward = _vector(reward, size, budget, "FINITE_STATE_WINDOW_REWARD")
        total = expected = ZERO
        adjusted = []
        for probability, amount, next_potential in zip(law, reward, potential, strict=True):
            require(0 <= probability <= 1, "FINITE_STATE_WINDOW_TRANSITION")
            value = budget.fraction(amount + next_potential)
            adjusted.append(value)
            total = budget.fraction(total + probability)
            expected = budget.fraction(expected + probability * value)
        require(total == ONE, "FINITE_STATE_WINDOW_TRANSITION")
        require(expected == budget.fraction(mean + potential[i]), "FINITE_STATE_WINDOW_POISSON")
        span = max(span, budget.fraction(max(adjusted) - min(adjusted)))
    return mean, budget.fraction(max(potential) - min(potential)), span


def evaluate(request_raw, *, adopted_digest, model_raw, limits=None):
    """Check a statistically useful tolerance against the pinned originals."""
    budget = Budget(limits)
    limits = budget.limits
    require(type(request_raw) is bytes and type(model_raw) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(request_raw) + len(model_raw) <= limits.bytes, "BYTE_LIMIT")
    require(raw_digest(request_raw) == adopted_digest, "FINITE_STATE_WINDOW_REQUEST_PIN")
    request = decode(request_raw, limits)
    (start, end), risk, tolerance = _read_request(request, limits)
    require(raw_digest(model_raw) == request["model_digest"], "FINITE_STATE_WINDOW_MODEL_PIN")
    model = decode(model_raw, limits)
    _fields(model, ("format", "clock_digest", "quantity", "unit", "support_seconds", "step_seconds", "states",
                    "transition", "reward", "transition_tv_error", "reward_absolute_error", "poisson_witness"),
            "FINITE_STATE_WINDOW_MODEL")
    require(model["format"] == MODEL
            and all(canonical(model[key]) == canonical(request[key]) for key in ("clock_digest", "quantity", "unit")),
            "FINITE_STATE_WINDOW_MODEL_BINDING")
    max_bits = limits.input_integer_bits
    origin, stop = _bounds(model["support_seconds"], max_bits, "FINITE_STATE_WINDOW_TIME")
    step = rational(model["step_seconds"], max_bits)
    require(step > 0 and origin <= start < end <= stop, "FINITE_STATE_WINDOW_TIME")
    for knot in (start, end, stop):
        require(budget.fraction((knot - origin) / step).denominator == 1, "FINITE_STATE_WINDOW_GRID_ALIGNMENT")
    steps = budget.fraction((end - start) / step)
    tv = rational(model["transition_tv_error"], max_bits)
    reward_error = rational(model["reward_absolute_error"], max_bits)
    require(0 <= tv <= 1 and reward_error >= 0, "FINITE_STATE_WINDOW_MODEL_ERROR")
    mean, potential_span, row_span = _poisson_spans(model, budget)
    boundary = budget.fraction(potential_span / steps)
    transition_bias = budget.fraction(tv * row_span)
    deterministic = budget.fraction(boundary + transition_bias + reward_error)
    variance = budget.fraction(row_span ** 2 / (4 * steps))
    room = budget.fraction(tolerance - deterministic)
    if variance == 0 and room >= 0:
        failure_upper = ZERO
    elif room > 0:
        failure_upper = min(ONE, budget.fraction(variance / room ** 2))
    else:
        failure_upper = ONE
    verified = failure_upper <= risk
    interval = [format_q(budget.fraction(mean - tolerance)), format_q(budget.fraction(mean + tolerance))] if verified else None
    return {
        "format": RESULT, "request_digest": adopted_digest, **{key: request[key] for key in ARGUMENTS},
        "status": "BOUND_VERIFIED" if verified else "RISK_TOLERANCE_UNRESOLVED",
        "statistical_target": "realized-mean-transition-reward",
        "step_count": format_q(steps), "nominal_mean": format_q(mean),
        "boundary_error": format_q(boundary), "transition_bias": format_q(transition_bias),
        "reward_error": format_q(reward_error), "deterministic_error": format_q(deterministic),
        "martingale_mean_variance_upper": format_q(variance),
        "failure_probability_upper": format_q(failure_upper), "verified_interval": interval,
        "coverage_scope": "single-registered-regime-any-starting-law",
        "native_kernel_checked": False, "empirical_qualification_established": False,
    }


def evaluate_source(value, store, request_raw):
    request = decode(request_raw)
    require(type(request) is dict and all(canonical(request.get(key)) == canonical(value[key]) for key in ARGUMENTS),
            "SCIENTIFIC_FINITE_STATE_WINDOW_TARGET")
    return evaluate(request_raw, adopted_digest=raw_digest(request_raw), model_raw=store.get(value["model_digest"]))
