"""Validated stage accounting and typed small-gain coupling certificates.

The 0.2–0.4 profiles connect concrete scalar affine candidates to actual
implicit/explicit Euler or explicit midpoint RK2 stages, Grönwall-defect bounds
and domain checks. The 0.5 profile separately verifies scalar quadratic
explicit-midpoint stages with the exact interior continuous-defect supremum.
The 0.6 profile verifies fully coupled vector-quadratic midpoint stages under
the maximum norm with exact box Jacobian bounds and componentwise defects.
The 0.7 profile admits bounded sparse-polynomial vector fields and certifies
continuous defects with exact composition and Bernstein convex-hull bounds.
The 0.2 coupling profile retains its typed two-map small-gain correspondence.
Older 0.1 digest-only profiles remain available, but their limited status
accounting is not actual scheme correspondence.
"""
from __future__ import annotations

from fractions import Fraction
from math import comb
import re
from typing import Any

from ..core.budget import Budget
from ..core.errors import require
from .rational import rational


_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
DYNAMICS_FORMAT = "scicert-dynamics-certificate/0.2"
EULER_DYNAMICS_FORMAT = "scicert-dynamics-certificate/0.3"
MIDPOINT_DYNAMICS_FORMAT = "scicert-dynamics-certificate/0.4"
COUPLING_FORMAT = "scicert-coupling-certificate/0.2"
_MAX_STAGES = 4096
_MAX_EXP_DEGREE = 256


def _fields(value: Any, names: set[str], code: str = "DYNAMICS_FIELDS") -> dict[str, Any]:
    require(type(value) is dict and set(value) == names, code)
    return value


def _digest(value: Any, code: str) -> str:
    require(type(value) is str and _DIGEST.fullmatch(value) is not None, code)
    return value


def _nonnegative(value: Any, code: str) -> Fraction:
    result = rational(value)
    require(result >= 0, code)
    return result


def _unit(value: Any, code: str) -> list[int]:
    require(type(value) is list and len(value) == 7 and
            all(type(entry) is int for entry in value), code)
    return value


def _exp_upper(argument: Fraction, degree: int) -> Fraction:
    """Rational upper enclosure of exp(argument), with a checked Taylor tail.

    After term ``degree``, subsequent term ratios are at most
    ``argument/(degree+2)``.  Requiring that ratio below one bounds the tail by
    a geometric series.  No floating-point exponential enters a certificate.
    """
    require(argument >= 0, "GRONWALL_ARGUMENT")
    require(type(degree) is int and 0 <= degree <= _MAX_EXP_DEGREE,
            "RESOURCE_LIMIT", "Grönwall series degree exceeds the 0.2 profile")
    ratio = argument / (degree + 2)
    require(ratio < 1, "EXP_SERIES_TAIL")
    term = Fraction(1)
    total = Fraction(1)
    for index in range(1, degree + 1):
        term *= argument / index
        total += term
    next_term = term * argument / (degree + 1)
    return total + next_term / (1 - ratio)


def affine_taylor_enclosure(matrix, offset, initial, duration, degree, *,
                            initial_radius=0, forcing_radius=0, growth_degree=None,
                            budget: Budget | None = None):
    """Enclose x(t) for x' = A x + b + e(t) using a Taylor polynomial.

    The radii bound initial error and the additive perturbation e in the
    infinity norm. The latter can vary in time. The returned defect bounds
    the nominal polynomial residual throughout the interval. The radius
    includes both perturbations and propagation of that residual.
    """
    work = budget or Budget()
    checked = work.fraction

    def exact(x):
        require(type(x) in (int, Fraction), "AFFINE_EXACT_INPUT")
        q = Fraction(x)
        require(max(abs(q.numerator).bit_length(), q.denominator.bit_length())
                <= work.limits.input_integer_bits, "AFFINE_INPUT_BITS")
        return checked(q)

    require(type(matrix) in (tuple, list) and 1 <= len(matrix) <= 64, "AFFINE_SHAPE")
    n = len(matrix)

    def vector(row):
        require(type(row) in (tuple, list) and len(row) == n, "AFFINE_SHAPE")
        return tuple(exact(x) for x in row)

    a = tuple(vector(row) for row in matrix)
    b, center = vector(offset), vector(initial)
    t, r0, forcing = map(exact, (duration, initial_radius, forcing_radius))
    require(min(t, r0, forcing) >= 0, "AFFINE_DOMAIN")
    require(type(degree) is int and 1 <= degree <= _MAX_EXP_DEGREE + 1, "AFFINE_DEGREE")
    lip = checked(max(sum(map(abs, row)) for row in a))
    if growth_degree is None:
        growth_degree = min(degree, _MAX_EXP_DEGREE)
    growth = checked(_exp_upper(checked(lip * t), growth_degree))
    integral = checked((growth - 1) / lip) if lip else t

    def apply(state):
        result = []
        for row in a:
            value = Fraction()
            for coefficient, x in zip(row, state, strict=True):
                value = checked(value + checked(coefficient * x))
            result.append(value)
        return result

    term = center
    for order in range(1, degree + 1):
        v = apply(term)
        if order == 1:
            v = [checked(x + y) for x, y in zip(v, b, strict=True)]
        term = tuple(checked(x * t / order) for x in v)
        center = tuple(checked(x + y) for x, y in zip(center, term, strict=True))
    # All coefficients of p' - A p - b cancel except -A times the
    # highest-order term. Its norm attains its maximum at duration.
    defect = checked(max(map(abs, apply(term))))
    radius = checked(checked(r0 * growth) + checked(checked(forcing + defect) * integral))
    return {"center": center, "defect": defect, "radius": radius,
            "bounds": tuple((checked(x - radius), checked(x + radius)) for x in center)}


def _affine_defect(rate: Fraction, offset: Fraction, start_state: Fraction,
                   end_state: Fraction, step: Fraction) -> Fraction:
    """Exact supremum for a linear stage interpolant of an affine ODE.

    The derivative-minus-vector-field residual is affine in time, so its
    absolute maximum on the closed step occurs at one of the two endpoints.
    """
    derivative = (end_state - start_state) / step
    return max(abs(derivative - (rate * start_state + offset)),
               abs(derivative - (rate * end_state + offset)))


def _verify_affine_dynamics(value: Any) -> dict[str, Any]:
    extended = type(value) is dict and value.get("format") in {
        EULER_DYNAMICS_FORMAT, MIDPOINT_DYNAMICS_FORMAT,
    }
    required = {
        "format", "model_digest", "model", "domain", "initial_time",
        "initial_state", "initial_error", "steps", "events", "gronwall",
    }
    if extended:
        required.add("scheme")
    value = _fields(value, required)
    require(value["format"] in {
        DYNAMICS_FORMAT, EULER_DYNAMICS_FORMAT, MIDPOINT_DYNAMICS_FORMAT,
    }, "DYNAMICS_FORMAT")
    scheme = value["scheme"] if extended else "implicit_euler"
    allowed_schemes = {"implicit_euler", "explicit_euler"}
    if value["format"] == MIDPOINT_DYNAMICS_FORMAT:
        allowed_schemes.add("explicit_midpoint")
    require(scheme in allowed_schemes, "TIME_SCHEME")
    _digest(value["model_digest"], "CONTINUOUS_MODEL_IDENTITY")
    model = _fields(value["model"], {"rate", "offset", "lipschitz_bound"}, "MODEL_FIELDS")
    rate, offset = rational(model["rate"]), rational(model["offset"])
    lipschitz = _nonnegative(model["lipschitz_bound"], "LIPSCHITZ_BOUND")
    require(abs(rate) <= lipschitz, "LIPSCHITZ_BOUND")
    domain = _fields(value["domain"], {"lower", "upper"}, "CONTRACTION_DOMAIN")
    lower, upper = rational(domain["lower"]), rational(domain["upper"])
    require(lower <= upper, "CONTRACTION_DOMAIN")
    initial_time = rational(value["initial_time"])
    initial_state = rational(value["initial_state"])
    require(lower <= initial_state <= upper, "INITIAL_STATE_DOMAIN")
    error = _nonnegative(value["initial_error"], "INITIAL_ERROR")
    steps = value["steps"]
    require(type(steps) is list and 0 < len(steps) <= _MAX_STAGES,
            "RESOURCE_LIMIT" if type(steps) is list and len(steps) > _MAX_STAGES else "DYNAMICS_STAGES")
    gronwall = _fields(value["gronwall"], {"series_degree", "growth_bound", "accuracy_bound"},
                       "GRONWALL_FIELDS")
    degree = gronwall["series_degree"]
    require(type(degree) is int and 0 <= degree <= _MAX_EXP_DEGREE,
            "RESOURCE_LIMIT", "Grönwall series degree exceeds the profile")
    growth_bound = _nonnegative(gronwall["growth_bound"], "GROWTH_ENCLOSURE")
    accuracy_bound = _nonnegative(gronwall["accuracy_bound"], "ACCURACY_BOUND")

    previous_time, previous_state = initial_time, initial_state
    growth = Fraction(1)
    stage_bounds = []
    for stage in steps:
        stage_fields = {
            "stage_digest", "state_digest", "start", "end", "state",
            "defect_bound", "roundoff_bound",
        }
        if scheme == "explicit_midpoint":
            stage_fields.add("midpoint")
        stage = _fields(stage, stage_fields, "DYNAMICS_STAGE_FIELDS")
        _digest(stage["stage_digest"], "ACTUAL_STAGE_IDENTITY")
        _digest(stage["state_digest"], "REALIZED_STATE_IDENTITY")
        start, end = rational(stage["start"]), rational(stage["end"])
        require(start == previous_time and start < end, "TIME_INTERVAL_COVERAGE")
        step = end - start
        state = rational(stage["state"])
        require(lower <= state <= upper, "STAGE_STATE_DOMAIN")

        contraction = None
        nonlinear_error = None
        midpoint = None
        midpoint_residual = None
        next_residual = None
        first_half_defect = None
        second_half_defect = None
        if scheme == "implicit_euler":
            # T(y)=x_n+h*(rate*y+offset). Affine endpoint images establish
            # invariance of the whole interval before the posterior bound.
            contraction = abs(rate) * step
            require(contraction < 1, "STEP_STABILITY")

            def stage_map(point: Fraction) -> Fraction:
                return previous_state + step * (rate * point + offset)

            require(all(lower <= stage_map(point) <= upper for point in (lower, upper)),
                    "CONTRACTION_DOMAIN")
            residual = abs(state - stage_map(state))
            nonlinear_error = residual / (1 - contraction)
        elif scheme == "explicit_euler":
            target = previous_state + step * (rate * previous_state + offset)
            residual = abs(state - target)
            require(residual == 0, "EXPLICIT_STAGE_EQUATION")
        else:
            # Actual explicit midpoint RK2: midpoint=x_n+h*f(x_n)/2 and
            # next=x_n+h*f(midpoint). Both equations, not a defect label,
            # determine the realized stages. Each linear half-stage is checked.
            midpoint = rational(stage["midpoint"])
            require(lower <= midpoint <= upper, "MIDPOINT_STATE_DOMAIN")
            midpoint_target = previous_state + (step / 2) * (rate * previous_state + offset)
            next_target = previous_state + step * (rate * midpoint + offset)
            midpoint_residual = abs(midpoint - midpoint_target)
            next_residual = abs(state - next_target)
            require(midpoint_residual == 0, "MIDPOINT_STAGE_EQUATION")
            require(next_residual == 0, "MIDPOINT_NEXT_EQUATION")
            residual = max(midpoint_residual, next_residual)
            first_half_defect = _affine_defect(
                rate, offset, previous_state, midpoint, step / 2)
            second_half_defect = _affine_defect(
                rate, offset, midpoint, state, step / 2)
        actual_defect = (max(first_half_defect, second_half_defect)
                         if scheme == "explicit_midpoint" else
                         _affine_defect(rate, offset, previous_state, state, step))
        defect = _nonnegative(stage["defect_bound"], "DEFECT_BOUND")
        require(actual_defect <= defect, "STAGE_DEFECT_BOUND")
        roundoff = _nonnegative(stage["roundoff_bound"], "STEP_ROUNDOFF")

        amplification = _exp_upper(lipschitz * step, degree)
        integrated_growth = step if lipschitz == 0 else (amplification - 1) / lipschitz
        error = error * amplification + defect * integrated_growth + roundoff
        growth *= amplification
        stage_result = {
            "end_time": end,
            "state": state,
            "contraction_gain": contraction,
            "nonlinear_error": nonlinear_error,
            "actual_defect": actual_defect,
            "gronwall_amplification": amplification,
            "accumulated_error": error,
        }
        if scheme == "explicit_midpoint":
            stage_result.update({
                "midpoint": midpoint,
                "midpoint_equation_residual": midpoint_residual,
                "next_equation_residual": next_residual,
                "first_half_defect": first_half_defect,
                "second_half_defect": second_half_defect,
            })
        if extended:
            stage_result["stage_equation_residual"] = residual
        else:
            stage_result["implicit_residual"] = residual
        stage_bounds.append(stage_result)
        previous_time, previous_state = end, state

    events = value["events"]
    require(type(events) is list, "EVENT_COVERAGE")
    for event in events:
        event = _fields(event, {"start", "end", "witness_digest"}, "EVENT_FIELDS")
        start, end = rational(event["start"]), rational(event["end"])
        require(initial_time <= start <= end <= previous_time, "EVENT_INTERVAL")
        _digest(event["witness_digest"], "EVENT_WITNESS")
    require(growth <= growth_bound, "GROWTH_ENCLOSURE")
    unresolved = [] if error <= accuracy_bound else ["trajectory_accuracy_after_growth"]
    result = {
        "status": "OPEN" if unresolved else "BOUND_VERIFIED",
        "scheme": f"scalar-affine-{scheme.replace('_', '-')}-piecewise-linear/v1",
        "continuous_model": "x'(t)=rate*x(t)+offset",
        "nonlinear_theorem": ("SciCert.Nonlinear.interval_contraction_exists_unique"
                              if scheme == "implicit_euler" else None),
        "time_theorem": "SciCert.Nonlinear.ode_defect_bound",
        "final_time": previous_time,
        "trajectory_error": error,
        "growth_enclosure": growth,
        "accuracy_bound": accuracy_bound,
        "stage_count": len(steps),
        "stage_bounds": stage_bounds,
        "event_count": len(events),
        "unresolved": unresolved,
        "not_established": [
            "event_completeness", "general_nonlinear_or_chaotic_dynamics",
            "physical_model_qualification", "production_admission",
        ],
        "resource_profile": {
            "maximum_stages": _MAX_STAGES,
            "gronwall_series_degree": degree,
            "maximum_gronwall_series_degree": _MAX_EXP_DEGREE,
            "rational_input_max_bits": 4096,
        },
    }
    if extended:
        result["stage_correspondence"] = {
            "implicit_euler": "SciCert.Nonlinear.interval_contraction_posterior",
            "explicit_euler": "SciCert.Nonlinear.explicit_euler_residual_eq_zero_iff",
            "explicit_midpoint": "SciCert.Nonlinear.explicit_midpoint_residuals_eq_zero_iff",
        }[scheme]
        result["domain_theorem"] = "SciCert.Nonlinear.stage_interpolant_mem_Icc"
    return result


def _quadratic_field(quadratic: Fraction, linear: Fraction, offset: Fraction,
                     state: Fraction) -> Fraction:
    return quadratic * state * state + linear * state + offset


def _quadratic_defect(quadratic: Fraction, linear: Fraction, offset: Fraction,
                      start_state: Fraction, end_state: Fraction,
                      step: Fraction) -> tuple[Fraction, Fraction, Fraction]:
    """Exact linear-interpolant defect supremum for a quadratic vector field.

    The residual is quadratic in normalized stage time.  Its only possible
    interior absolute extremum is the vector-field critical point.  Including
    that point when it lies in [0,1], together with both endpoints, therefore
    recomputes the exact continuous supremum rather than an endpoint proxy.
    """
    derivative = (end_state - start_state) / step

    def residual(tau: Fraction) -> Fraction:
        state = start_state + (end_state - start_state) * tau
        return derivative - _quadratic_field(quadratic, linear, offset, state)

    denominator = 2 * quadratic * (end_state - start_state)
    critical_tau = (Fraction(0) if denominator == 0 else
                    -(2 * quadratic * start_state + linear) / denominator)
    critical_defect = residual(critical_tau)
    candidates = [abs(residual(Fraction(0))), abs(residual(Fraction(1)))]
    if 0 <= critical_tau <= 1:
        candidates.append(abs(critical_defect))
    return max(candidates), critical_tau, critical_defect


def _verify_quadratic_midpoint(value: Any) -> dict[str, Any]:
    """Verify actual scalar quadratic explicit-midpoint RK2 stages.

    This is deliberately separate from the retained affine profiles: the
    continuous residual has an interior critical point and the domain Lipschitz
    bound is the exact maximum of |2*a*x+b| on the declared interval.
    """
    value = _fields(value, {
        "format", "model_digest", "model", "domain", "initial_time",
        "initial_state", "initial_error", "steps", "events", "gronwall", "scheme",
    })
    require(value["format"] == "scicert-dynamics-certificate/0.5", "DYNAMICS_FORMAT")
    require(value["scheme"] == "explicit_midpoint", "TIME_SCHEME")
    _digest(value["model_digest"], "CONTINUOUS_MODEL_IDENTITY")
    model = _fields(value["model"], {
        "quadratic", "linear", "offset", "lipschitz_bound",
    }, "MODEL_FIELDS")
    quadratic = rational(model["quadratic"])
    linear = rational(model["linear"])
    offset = rational(model["offset"])
    lipschitz = _nonnegative(model["lipschitz_bound"], "LIPSCHITZ_BOUND")
    domain = _fields(value["domain"], {"lower", "upper"}, "CONTRACTION_DOMAIN")
    lower, upper = rational(domain["lower"]), rational(domain["upper"])
    require(lower <= upper, "CONTRACTION_DOMAIN")
    domain_lipschitz = max(abs(2 * quadratic * lower + linear),
                           abs(2 * quadratic * upper + linear))
    require(domain_lipschitz <= lipschitz, "LIPSCHITZ_BOUND")
    initial_time = rational(value["initial_time"])
    initial_state = rational(value["initial_state"])
    require(lower <= initial_state <= upper, "INITIAL_STATE_DOMAIN")
    error = _nonnegative(value["initial_error"], "INITIAL_ERROR")
    steps = value["steps"]
    require(type(steps) is list and 0 < len(steps) <= _MAX_STAGES,
            "RESOURCE_LIMIT" if type(steps) is list and len(steps) > _MAX_STAGES else "DYNAMICS_STAGES")
    gronwall = _fields(value["gronwall"], {
        "series_degree", "growth_bound", "accuracy_bound",
    }, "GRONWALL_FIELDS")
    degree = gronwall["series_degree"]
    require(type(degree) is int and 0 <= degree <= _MAX_EXP_DEGREE,
            "RESOURCE_LIMIT", "Grönwall series degree exceeds the 0.5 profile")
    growth_bound = _nonnegative(gronwall["growth_bound"], "GROWTH_ENCLOSURE")
    accuracy_bound = _nonnegative(gronwall["accuracy_bound"], "ACCURACY_BOUND")

    previous_time, previous_state = initial_time, initial_state
    growth = Fraction(1)
    stage_bounds = []
    for stage in steps:
        stage = _fields(stage, {
            "stage_digest", "state_digest", "start", "end", "state", "midpoint",
            "defect_bound", "roundoff_bound",
        }, "DYNAMICS_STAGE_FIELDS")
        _digest(stage["stage_digest"], "ACTUAL_STAGE_IDENTITY")
        _digest(stage["state_digest"], "REALIZED_STATE_IDENTITY")
        start, end = rational(stage["start"]), rational(stage["end"])
        require(start == previous_time and start < end, "TIME_INTERVAL_COVERAGE")
        step = end - start
        state = rational(stage["state"])
        midpoint = rational(stage["midpoint"])
        require(lower <= state <= upper, "STAGE_STATE_DOMAIN")
        require(lower <= midpoint <= upper, "MIDPOINT_STATE_DOMAIN")

        midpoint_target = previous_state + (step / 2) * _quadratic_field(
            quadratic, linear, offset, previous_state)
        next_target = previous_state + step * _quadratic_field(
            quadratic, linear, offset, midpoint)
        midpoint_residual = abs(midpoint - midpoint_target)
        next_residual = abs(state - next_target)
        require(midpoint_residual == 0, "MIDPOINT_STAGE_EQUATION")
        require(next_residual == 0, "MIDPOINT_NEXT_EQUATION")

        first_half_defect, first_critical_tau, first_critical_defect = _quadratic_defect(
            quadratic, linear, offset, previous_state, midpoint, step / 2)
        second_half_defect, second_critical_tau, second_critical_defect = _quadratic_defect(
            quadratic, linear, offset, midpoint, state, step / 2)
        actual_defect = max(first_half_defect, second_half_defect)
        defect = _nonnegative(stage["defect_bound"], "DEFECT_BOUND")
        require(actual_defect <= defect, "STAGE_DEFECT_BOUND")
        roundoff = _nonnegative(stage["roundoff_bound"], "STEP_ROUNDOFF")

        amplification = _exp_upper(lipschitz * step, degree)
        integrated_growth = step if lipschitz == 0 else (amplification - 1) / lipschitz
        error = error * amplification + defect * integrated_growth + roundoff
        growth *= amplification
        stage_bounds.append({
            "end_time": end,
            "state": state,
            "contraction_gain": None,
            "nonlinear_error": None,
            "actual_defect": actual_defect,
            "gronwall_amplification": amplification,
            "accumulated_error": error,
            "midpoint": midpoint,
            "midpoint_equation_residual": midpoint_residual,
            "next_equation_residual": next_residual,
            "first_half_defect": first_half_defect,
            "second_half_defect": second_half_defect,
            "first_critical_tau": first_critical_tau,
            "first_critical_defect": first_critical_defect,
            "second_critical_tau": second_critical_tau,
            "second_critical_defect": second_critical_defect,
            "stage_equation_residual": max(midpoint_residual, next_residual),
        })
        previous_time, previous_state = end, state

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
        "scheme": "scalar-quadratic-explicit-midpoint-piecewise-linear/v1",
        "continuous_model": "x'(t)=quadratic*x(t)^2+linear*x(t)+offset",
        "nonlinear_theorem": None,
        "time_theorem": "SciCert.Nonlinear.ode_defect_bound",
        "stage_correspondence": "SciCert.Nonlinear.quadratic_explicit_midpoint_residuals_eq_zero_iff",
        "defect_theorem": "SciCert.Nonlinear.quadratic_midpoint_defect_le",
        "domain_theorem": "SciCert.Nonlinear.stage_interpolant_mem_Icc",
        "lipschitz_theorem": "SciCert.Nonlinear.quadratic_field_lipschitz_on_Icc",
        "domain_lipschitz": domain_lipschitz,
        "final_time": previous_time,
        "trajectory_error": error,
        "growth_enclosure": growth,
        "accuracy_bound": accuracy_bound,
        "stage_count": len(steps),
        "stage_bounds": stage_bounds,
        "event_count": len(events),
        "unresolved": unresolved,
        "not_established": [
            "event_completeness", "vector_or_general_nonlinear_dynamics",
            "asymptotic_convergence_or_empirical_validation",
            "physical_model_qualification", "production_admission",
        ],
        "resource_profile": {
            "maximum_stages": _MAX_STAGES,
            "gronwall_series_degree": degree,
            "maximum_gronwall_series_degree": _MAX_EXP_DEGREE,
            "rational_input_max_bits": 4096,
        },
    }


def _vector(value: Any, dimension: int, code: str) -> list[Fraction]:
    require(type(value) is list and len(value) == dimension, code)
    return [rational(entry) for entry in value]


def _quadratic_vector_field(offset: list[Fraction], linear: list[list[Fraction]],
                            quadratic: list[list[list[Fraction]]],
                            state: list[Fraction]) -> list[Fraction]:
    """Evaluate a fully coupled quadratic polynomial, including mixed terms."""
    return [offset[i] + sum(linear[i][j] * state[j] for j in range(len(state))) +
            sum(quadratic[i][j][k] * state[j] * state[k]
                for j in range(len(state)) for k in range(len(state)))
            for i in range(len(state))]


def _affine_box_abs_bound(center: Fraction, radii: list[Fraction],
                          coefficients: list[Fraction]) -> Fraction:
    """Exact supremum of an affine absolute value over a centered rational box."""
    return abs(center) + sum((abs(coefficient) * radius
                             for coefficient, radius in zip(coefficients, radii)), Fraction(0))


def _quadratic_residual_bound(residual: Any) -> tuple[Fraction, Fraction, Fraction]:
    """Exact supremum of a scalar quadratic residual from three exact samples."""
    r0, rhalf, r1 = residual(Fraction(0)), residual(Fraction(1, 2)), residual(Fraction(1))
    second = 2 * r0 + 2 * r1 - 4 * rhalf
    first = r1 - r0 - second
    critical = Fraction(0) if second == 0 else -first / (2 * second)
    candidates = [abs(r0), abs(r1)]
    if 0 <= critical <= 1:
        candidates.append(abs(residual(critical)))
    return max(candidates), critical, residual(critical)


def _verify_vector_quadratic_midpoint(value: Any) -> dict[str, Any]:
    """Verify coupled quadratic vector RK2 stages under the maximum norm."""
    value = _fields(value, {
        "format", "model_digest", "model", "domain", "initial_time",
        "initial_state", "initial_error", "steps", "events", "gronwall", "scheme",
    })
    require(value["format"] == "scicert-dynamics-certificate/0.6", "DYNAMICS_FORMAT")
    require(value["scheme"] == "explicit_midpoint", "TIME_SCHEME")
    _digest(value["model_digest"], "CONTINUOUS_MODEL_IDENTITY")
    model = _fields(value["model"], {
        "dimension", "offset", "linear", "quadratic", "lipschitz_bound",
    }, "MODEL_FIELDS")
    dimension = model["dimension"]
    require(type(dimension) is int and 1 <= dimension <= 8, "VECTOR_DIMENSION")
    offset = _vector(model["offset"], dimension, "MODEL_FIELDS")
    require(type(model["linear"]) is list and len(model["linear"]) == dimension,
            "MODEL_FIELDS")
    linear = [_vector(row, dimension, "MODEL_FIELDS") for row in model["linear"]]
    require(type(model["quadratic"]) is list and len(model["quadratic"]) == dimension,
            "MODEL_FIELDS")
    quadratic = []
    for component in model["quadratic"]:
        require(type(component) is list and len(component) == dimension, "MODEL_FIELDS")
        quadratic.append([_vector(row, dimension, "MODEL_FIELDS") for row in component])
    lipschitz = _nonnegative(model["lipschitz_bound"], "LIPSCHITZ_BOUND")
    domain = _fields(value["domain"], {"lower", "upper"}, "CONTRACTION_DOMAIN")
    lower = _vector(domain["lower"], dimension, "CONTRACTION_DOMAIN")
    upper = _vector(domain["upper"], dimension, "CONTRACTION_DOMAIN")
    require(all(lower[i] <= upper[i] for i in range(dimension)), "CONTRACTION_DOMAIN")
    center = [(lower[i] + upper[i]) / 2 for i in range(dimension)]
    radii = [(upper[i] - lower[i]) / 2 for i in range(dimension)]
    row_bounds = []
    for i in range(dimension):
        entries = []
        for j in range(dimension):
            # d/dx_j f_i = linear[i][j] + sum_k (Q[i][j][k]+Q[i][k][j])*x_k.
            coefficients = [quadratic[i][j][k] + quadratic[i][k][j]
                            for k in range(dimension)]
            constant = linear[i][j] + sum(coefficients[k] * center[k]
                                         for k in range(dimension))
            entries.append(_affine_box_abs_bound(constant, radii, coefficients))
        row_bounds.append(sum(entries, Fraction(0)))
    domain_lipschitz = max(row_bounds)
    require(domain_lipschitz <= lipschitz, "LIPSCHITZ_BOUND")

    initial_time = rational(value["initial_time"])
    initial_state = _vector(value["initial_state"], dimension, "INITIAL_STATE_DOMAIN")
    require(all(lower[i] <= initial_state[i] <= upper[i] for i in range(dimension)),
            "INITIAL_STATE_DOMAIN")
    error = _nonnegative(value["initial_error"], "INITIAL_ERROR")
    steps = value["steps"]
    require(type(steps) is list and 0 < len(steps) <= _MAX_STAGES,
            "RESOURCE_LIMIT" if type(steps) is list and len(steps) > _MAX_STAGES else "DYNAMICS_STAGES")
    gronwall = _fields(value["gronwall"], {
        "series_degree", "growth_bound", "accuracy_bound",
    }, "GRONWALL_FIELDS")
    degree = gronwall["series_degree"]
    require(type(degree) is int and 0 <= degree <= _MAX_EXP_DEGREE,
            "RESOURCE_LIMIT", "Grönwall series degree exceeds the 0.6 profile")
    growth_bound = _nonnegative(gronwall["growth_bound"], "GROWTH_ENCLOSURE")
    accuracy_bound = _nonnegative(gronwall["accuracy_bound"], "ACCURACY_BOUND")

    previous_time, previous_state = initial_time, initial_state
    growth = Fraction(1)
    stage_bounds = []
    for stage in steps:
        stage = _fields(stage, {
            "stage_digest", "state_digest", "start", "end", "state", "midpoint",
            "defect_bound", "roundoff_bound",
        }, "DYNAMICS_STAGE_FIELDS")
        _digest(stage["stage_digest"], "ACTUAL_STAGE_IDENTITY")
        _digest(stage["state_digest"], "REALIZED_STATE_IDENTITY")
        start, end = rational(stage["start"]), rational(stage["end"])
        require(start == previous_time and start < end, "TIME_INTERVAL_COVERAGE")
        step = end - start
        state = _vector(stage["state"], dimension, "STAGE_STATE_DOMAIN")
        midpoint = _vector(stage["midpoint"], dimension, "MIDPOINT_STATE_DOMAIN")
        require(all(lower[i] <= state[i] <= upper[i] for i in range(dimension)),
                "STAGE_STATE_DOMAIN")
        require(all(lower[i] <= midpoint[i] <= upper[i] for i in range(dimension)),
                "MIDPOINT_STATE_DOMAIN")
        previous_field = _quadratic_vector_field(offset, linear, quadratic, previous_state)
        midpoint_field = _quadratic_vector_field(offset, linear, quadratic, midpoint)
        midpoint_target = [previous_state[i] + step * previous_field[i] / 2
                           for i in range(dimension)]
        next_target = [previous_state[i] + step * midpoint_field[i]
                       for i in range(dimension)]
        midpoint_residuals = [abs(midpoint[i] - midpoint_target[i]) for i in range(dimension)]
        next_residuals = [abs(state[i] - next_target[i]) for i in range(dimension)]
        require(all(residual == 0 for residual in midpoint_residuals), "MIDPOINT_STAGE_EQUATION")
        require(all(residual == 0 for residual in next_residuals), "MIDPOINT_NEXT_EQUATION")

        component_defects = []
        for i in range(dimension):
            halves = []
            for left, right in ((previous_state, midpoint), (midpoint, state)):
                derivative = (right[i] - left[i]) / (step / 2)

                def residual(tau: Fraction, left=left, right=right, derivative=derivative) -> Fraction:
                    point = [left[j] + (right[j] - left[j]) * tau for j in range(dimension)]
                    return derivative - _quadratic_vector_field(
                        offset, linear, quadratic, point)[i]

                halves.append(_quadratic_residual_bound(residual))
            component_defects.append(halves)
        actual_defect = max(half[0] for component in component_defects for half in component)
        defect = _nonnegative(stage["defect_bound"], "DEFECT_BOUND")
        require(actual_defect <= defect, "STAGE_DEFECT_BOUND")
        roundoff = _nonnegative(stage["roundoff_bound"], "STEP_ROUNDOFF")
        amplification = _exp_upper(lipschitz * step, degree)
        integrated_growth = step if lipschitz == 0 else (amplification - 1) / lipschitz
        error = error * amplification + defect * integrated_growth + roundoff
        growth *= amplification
        stage_bounds.append({
            "end_time": end, "state": state, "midpoint": midpoint,
            "midpoint_equation_residuals": midpoint_residuals,
            "next_equation_residuals": next_residuals,
            "component_half_defects": component_defects,
            "actual_defect": actual_defect,
            "gronwall_amplification": amplification, "accumulated_error": error,
        })
        previous_time, previous_state = end, state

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
        "scheme": "vector-quadratic-explicit-midpoint-piecewise-linear-max-norm/v1",
        "continuous_model": "x'_i=offset_i+sum_j linear_ij*x_j+sum_jk quadratic_ijk*x_j*x_k",
        "stage_correspondence": "SciCert.Nonlinear.vector_quadratic_midpoint_residuals_eq_zero_iff",
        "defect_theorem": "SciCert.Nonlinear.quadratic_stage_defect_le",
        "domain_lipschitz": domain_lipschitz,
        "jacobian_row_bounds": row_bounds,
        "final_time": previous_time, "trajectory_error": error,
        "growth_enclosure": growth, "accuracy_bound": accuracy_bound,
        "stage_count": len(steps), "stage_bounds": stage_bounds,
        "event_count": len(events), "unresolved": unresolved,
        "not_established": [
            "general_nonvector_or_nonquadratic_dynamics", "event_completeness",
            "asymptotic_convergence_or_empirical_validation",
            "physical_model_qualification", "production_admission",
        ],
        "resource_profile": {
            "maximum_dimension": 8, "maximum_stages": _MAX_STAGES,
            "gronwall_series_degree": degree,
            "maximum_gronwall_series_degree": _MAX_EXP_DEGREE,
            "rational_input_max_bits": 4096,
        },
    }


_MAX_POLYNOMIAL_DEGREE = 8
_MAX_POLYNOMIAL_TERMS = 256


def _polynomial_components(value: Any, dimension: int, *, input_integer_bits: int = 4096) -> tuple[
        list[dict[tuple[int, ...], Fraction]], int]:
    """Decode unique sparse vector-polynomial terms with a global term bound."""
    require(type(value) is list and len(value) == dimension, "MODEL_FIELDS")
    components = []
    term_count = 0
    maximum_degree = 0
    for component in value:
        require(type(component) is list, "POLYNOMIAL_COMPONENT")
        coefficients = {}
        for entry in component:
            entry = _fields(entry, {"exponents", "coefficient"}, "POLYNOMIAL_TERM_FIELDS")
            raw_exponents = entry["exponents"]
            require(type(raw_exponents) is list and len(raw_exponents) == dimension and
                    all(type(exponent) is int and exponent >= 0 for exponent in raw_exponents),
                    "POLYNOMIAL_EXPONENTS")
            exponents = tuple(raw_exponents)
            degree = sum(exponents)
            require(degree <= _MAX_POLYNOMIAL_DEGREE, "POLYNOMIAL_DEGREE")
            require(exponents not in coefficients, "POLYNOMIAL_DUPLICATE")
            coefficient = rational(entry["coefficient"], input_integer_bits)
            require(coefficient != 0, "POLYNOMIAL_COEFFICIENT")
            coefficients[exponents] = coefficient
            maximum_degree = max(maximum_degree, degree)
        term_count += len(coefficients)
        require(term_count <= _MAX_POLYNOMIAL_TERMS, "RESOURCE_LIMIT",
                "Sparse polynomial term count exceeds the 0.7 profile")
        components.append(coefficients)
    return components, maximum_degree


def _polynomial_vector_field(components: list[dict[tuple[int, ...], Fraction]],
                             state: list[Fraction]) -> list[Fraction]:
    """Evaluate every sparse component using exact rational monomials."""
    result = []
    for coefficients in components:
        value = Fraction(0)
        for exponents, coefficient in coefficients.items():
            term = coefficient
            for base, exponent in zip(state, exponents):
                term *= base ** exponent
            value += term
        result.append(value)
    return result


def _polynomial_box_abs_bound(coefficients: dict[tuple[int, ...], Fraction],
                              center: list[Fraction], radii: list[Fraction]) -> Fraction:
    """Bound a centered sparse polynomial by exact nonnegative box evaluation."""
    bound = Fraction(0)
    for exponents, coefficient in coefficients.items():
        term = abs(coefficient)
        for midpoint, radius, exponent in zip(center, radii, exponents):
            term *= (abs(midpoint) + radius) ** exponent
        bound += term
    return bound


def _polynomial_residual_bound(
        coefficients: dict[tuple[int, ...], Fraction], left: list[Fraction],
        right: list[Fraction], component: int, step: Fraction,
) -> tuple[Fraction, list[Fraction]]:
    """Bernstein-enclose one component's exact continuous half-stage residual.

    Composition with the linear interpolant is expanded in the power basis.
    Conversion to the same-degree Bernstein basis gives a convex-hull enclosure
    of the residual on normalized time [0,1], including interior extrema.
    """
    power = [Fraction(0) for _ in range(_MAX_POLYNOMIAL_DEGREE + 1)]
    power[0] = (right[component] - left[component]) / step
    for exponents, coefficient in coefficients.items():
        term = [-coefficient] + [Fraction(0)] * sum(exponents)
        for axis, exponent in enumerate(exponents):
            delta = right[axis] - left[axis]
            factor = [comb(exponent, degree) * left[axis] ** (exponent - degree) *
                      delta ** degree for degree in range(exponent + 1)]
            product = [Fraction(0) for _ in range(len(term) + exponent)]
            for left_degree, left_coefficient in enumerate(term):
                for right_degree, right_coefficient in enumerate(factor):
                    product[left_degree + right_degree] += left_coefficient * right_coefficient
            term = product
        for degree, coefficient_at_degree in enumerate(term):
            power[degree] += coefficient_at_degree
    while len(power) > 1 and power[-1] == 0:
        power.pop()
    degree = len(power) - 1
    bernstein = [sum((power[k] * comb(index, k) / comb(degree, k)
                      for k in range(index + 1)), Fraction(0))
                 for index in range(degree + 1)]
    return max(abs(entry) for entry in bernstein), bernstein


def _verify_vector_polynomial_midpoint(value: Any) -> dict[str, Any]:
    """Verify bounded coupled sparse-polynomial RK2 under the maximum norm."""
    value = _fields(value, {
        "format", "model_digest", "model", "domain", "initial_time",
        "initial_state", "initial_error", "steps", "events", "gronwall", "scheme",
    })
    require(value["format"] == "scicert-dynamics-certificate/0.7", "DYNAMICS_FORMAT")
    require(value["scheme"] == "explicit_midpoint", "TIME_SCHEME")
    _digest(value["model_digest"], "CONTINUOUS_MODEL_IDENTITY")
    model = _fields(value["model"], {
        "dimension", "components", "lipschitz_bound",
    }, "MODEL_FIELDS")
    dimension = model["dimension"]
    require(type(dimension) is int and 1 <= dimension <= 8, "VECTOR_DIMENSION")
    components, polynomial_degree = _polynomial_components(model["components"], dimension)
    lipschitz = _nonnegative(model["lipschitz_bound"], "LIPSCHITZ_BOUND")
    domain = _fields(value["domain"], {"lower", "upper"}, "CONTRACTION_DOMAIN")
    lower = _vector(domain["lower"], dimension, "CONTRACTION_DOMAIN")
    upper = _vector(domain["upper"], dimension, "CONTRACTION_DOMAIN")
    require(all(lower[i] <= upper[i] for i in range(dimension)), "CONTRACTION_DOMAIN")
    center = [(lower[i] + upper[i]) / 2 for i in range(dimension)]
    radii = [(upper[i] - lower[i]) / 2 for i in range(dimension)]
    jacobian = [[{} for _ in range(dimension)] for _ in range(dimension)]
    for i, coefficients in enumerate(components):
        for exponents, coefficient in coefficients.items():
            for j, exponent in enumerate(exponents):
                if exponent:
                    derivative_exponents = list(exponents)
                    derivative_exponents[j] -= 1
                    derivative_exponents = tuple(derivative_exponents)
                    key = derivative_exponents
                    jacobian[i][j][key] = (jacobian[i][j].get(key, Fraction(0)) +
                                           coefficient * exponent)
    row_bounds = [sum((_polynomial_box_abs_bound(entry, center, radii)
                       for entry in row), Fraction(0)) for row in jacobian]
    domain_lipschitz = max(row_bounds)
    require(domain_lipschitz <= lipschitz, "LIPSCHITZ_BOUND")

    initial_time = rational(value["initial_time"])
    initial_state = _vector(value["initial_state"], dimension, "INITIAL_STATE_DOMAIN")
    require(all(lower[i] <= initial_state[i] <= upper[i] for i in range(dimension)),
            "INITIAL_STATE_DOMAIN")
    error = _nonnegative(value["initial_error"], "INITIAL_ERROR")
    steps = value["steps"]
    require(type(steps) is list and 0 < len(steps) <= _MAX_STAGES,
            "RESOURCE_LIMIT" if type(steps) is list and len(steps) > _MAX_STAGES else "DYNAMICS_STAGES")
    gronwall = _fields(value["gronwall"], {
        "series_degree", "growth_bound", "accuracy_bound",
    }, "GRONWALL_FIELDS")
    degree = gronwall["series_degree"]
    require(type(degree) is int and 0 <= degree <= _MAX_EXP_DEGREE,
            "RESOURCE_LIMIT", "Grönwall series degree exceeds the 0.7 profile")
    growth_bound = _nonnegative(gronwall["growth_bound"], "GROWTH_ENCLOSURE")
    accuracy_bound = _nonnegative(gronwall["accuracy_bound"], "ACCURACY_BOUND")

    previous_time, previous_state = initial_time, initial_state
    growth = Fraction(1)
    stage_bounds = []
    for stage in steps:
        stage = _fields(stage, {
            "stage_digest", "state_digest", "start", "end", "state", "midpoint",
            "defect_bound", "roundoff_bound",
        }, "DYNAMICS_STAGE_FIELDS")
        _digest(stage["stage_digest"], "ACTUAL_STAGE_IDENTITY")
        _digest(stage["state_digest"], "REALIZED_STATE_IDENTITY")
        start, end = rational(stage["start"]), rational(stage["end"])
        require(start == previous_time and start < end, "TIME_INTERVAL_COVERAGE")
        step = end - start
        state = _vector(stage["state"], dimension, "STAGE_STATE_DOMAIN")
        midpoint = _vector(stage["midpoint"], dimension, "MIDPOINT_STATE_DOMAIN")
        require(all(lower[i] <= state[i] <= upper[i] for i in range(dimension)),
                "STAGE_STATE_DOMAIN")
        require(all(lower[i] <= midpoint[i] <= upper[i] for i in range(dimension)),
                "MIDPOINT_STATE_DOMAIN")
        previous_field = _polynomial_vector_field(components, previous_state)
        midpoint_field = _polynomial_vector_field(components, midpoint)
        midpoint_target = [previous_state[i] + step * previous_field[i] / 2
                           for i in range(dimension)]
        next_target = [previous_state[i] + step * midpoint_field[i]
                       for i in range(dimension)]
        midpoint_residuals = [abs(midpoint[i] - midpoint_target[i]) for i in range(dimension)]
        next_residuals = [abs(state[i] - next_target[i]) for i in range(dimension)]
        require(all(residual == 0 for residual in midpoint_residuals), "MIDPOINT_STAGE_EQUATION")
        require(all(residual == 0 for residual in next_residuals), "MIDPOINT_NEXT_EQUATION")

        component_defects = []
        for i, coefficients in enumerate(components):
            halves = []
            for left, right in ((previous_state, midpoint), (midpoint, state)):
                bound, bernstein = _polynomial_residual_bound(
                    coefficients, left, right, i, step / 2)
                halves.append({"bound": bound, "bernstein_coefficients": bernstein})
            component_defects.append(halves)
        actual_defect = max(half["bound"] for component in component_defects for half in component)
        defect = _nonnegative(stage["defect_bound"], "DEFECT_BOUND")
        require(actual_defect <= defect, "STAGE_DEFECT_BOUND")
        roundoff = _nonnegative(stage["roundoff_bound"], "STEP_ROUNDOFF")
        amplification = _exp_upper(lipschitz * step, degree)
        integrated_growth = step if lipschitz == 0 else (amplification - 1) / lipschitz
        error = error * amplification + defect * integrated_growth + roundoff
        growth *= amplification
        stage_bounds.append({
            "end_time": end, "state": state, "midpoint": midpoint,
            "midpoint_equation_residuals": midpoint_residuals,
            "next_equation_residuals": next_residuals,
            "component_half_defects": component_defects,
            "actual_defect": actual_defect,
            "gronwall_amplification": amplification, "accumulated_error": error,
        })
        previous_time, previous_state = end, state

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
        "scheme": "vector-sparse-polynomial-explicit-midpoint-piecewise-linear-max-norm/v1",
        "continuous_model": "x'_i=sum_alpha coefficient_i_alpha*product_j x_j^alpha_ij",
        "stage_correspondence": None,
        "defect_theorem": None,
        "host_defect_basis": "exact-power-composition-and-bernstein-convex-hull/v1",
        "domain_lipschitz": domain_lipschitz,
        "jacobian_row_bounds": row_bounds,
        "polynomial_degree": polynomial_degree,
        "polynomial_term_count": sum(len(component) for component in components),
        "final_time": previous_time, "trajectory_error": error,
        "growth_enclosure": growth, "accuracy_bound": accuracy_bound,
        "stage_count": len(steps), "stage_bounds": stage_bounds,
        "event_count": len(events), "unresolved": unresolved,
        "not_established": [
            "general_nonpolynomial_or_stiff_dynamics", "event_completeness",
            "asymptotic_convergence_or_empirical_validation", "native_profile_replay",
            "physical_model_qualification", "production_admission",
        ],
        "resource_profile": {
            "maximum_dimension": 8, "maximum_stages": _MAX_STAGES,
            "maximum_polynomial_degree": _MAX_POLYNOMIAL_DEGREE,
            "maximum_polynomial_terms": _MAX_POLYNOMIAL_TERMS,
            "gronwall_series_degree": degree,
            "maximum_gronwall_series_degree": _MAX_EXP_DEGREE,
            "rational_input_max_bits": 4096,
        },
    }


def _verify_affine_coupling(value: Any) -> dict[str, Any]:
    value = _fields(value, {
        "format", "model_digest", "components", "transfers", "candidate", "accuracy_bound",
    }, "COUPLING_FIELDS")
    require(value["format"] == COUPLING_FORMAT, "COUPLING_FORMAT")
    _digest(value["model_digest"], "COUPLED_MODEL_IDENTITY")
    components = value["components"]
    require(type(components) is list and len(components) == 2, "COUPLING_COMPONENTS")
    by_id = {}
    for component in components:
        component = _fields(component, {"id", "unit", "frame", "dimension"}, "COUPLING_COMPONENT_FIELDS")
        identifier = component["id"]
        require(type(identifier) is str and identifier and identifier not in by_id,
                "COUPLING_COMPONENT_IDENTITY")
        _unit(component["unit"], "COUPLING_UNIT")
        require(type(component["frame"]) is str and component["frame"], "COUPLING_FRAME")
        require(component["dimension"] == 1 and type(component["dimension"]) is int,
                "COUPLING_DIMENSION")
        by_id[identifier] = component
    identifiers = set(by_id)
    candidate = _fields(value["candidate"], identifiers, "COUPLING_CANDIDATE")
    candidate = {identifier: rational(candidate[identifier]) for identifier in identifiers}
    first_id, second_id = [component["id"] for component in components]
    require(by_id[first_id]["unit"] == by_id[second_id]["unit"] and
            by_id[first_id]["frame"] == by_id[second_id]["frame"], "INTERFACE_TYPE")

    transfers = value["transfers"]
    require(type(transfers) is list and len(transfers) == 2, "INTERFACE_COVERAGE")
    oriented = {}
    for transfer in transfers:
        transfer = _fields(transfer, {
            "source", "destination", "slope", "offset", "gain_bound", "unit", "frame",
        }, "INTERFACE_FIELDS")
        source, destination = transfer["source"], transfer["destination"]
        require(source in by_id and destination in by_id and source != destination,
                "INTERFACE_IDENTITY")
        require((source, destination) not in oriented, "INTERFACE_COVERAGE")
        source_component, destination_component = by_id[source], by_id[destination]
        _unit(transfer["unit"], "COUPLING_UNIT")
        require(transfer["unit"] == source_component["unit"] and
                transfer["unit"] == destination_component["unit"] and
                transfer["frame"] == source_component["frame"] and
                transfer["frame"] == destination_component["frame"], "INTERFACE_TYPE")
        slope, offset = rational(transfer["slope"]), rational(transfer["offset"])
        gain = _nonnegative(transfer["gain_bound"], "COUPLING_GAIN")
        require(abs(slope) <= gain, "COUPLING_GAIN_WITNESS")
        oriented[(source, destination)] = (slope, offset, gain)
    require(set(oriented) == {(first_id, second_id), (second_id, first_id)},
            "INTERFACE_COVERAGE")

    # Match x=T1(y), y=T2(x) in SciCert.Coupling.small_gain_bounds.
    first_map = oriented[(second_id, first_id)]
    second_map = oriented[(first_id, second_id)]
    first_gain, second_gain = first_map[2], second_map[2]
    gain_product = first_gain * second_gain
    require(gain_product < 1, "SMALL_GAIN")
    first_residual = abs(candidate[first_id] -
                         (first_map[0] * candidate[second_id] + first_map[1]))
    second_residual = abs(candidate[second_id] -
                          (second_map[0] * candidate[first_id] + second_map[1]))
    denominator = 1 - gain_product
    component_errors = {
        first_id: (first_residual + first_gain * second_residual) / denominator,
        second_id: (second_residual + second_gain * first_residual) / denominator,
    }
    interface_errors = []
    for (source, destination), (slope, offset, gain) in sorted(oriented.items()):
        residual = abs(candidate[destination] - (slope * candidate[source] + offset))
        interface_errors.append({
            "source": source,
            "destination": destination,
            "compatibility_residual": residual,
            "transfer_error_bound": residual + gain * component_errors[source],
        })
    coupled_error = sum(component_errors.values(), Fraction(0)) + sum(
        (entry["transfer_error_bound"] for entry in interface_errors), Fraction(0))
    accuracy_bound = _nonnegative(value["accuracy_bound"], "ACCURACY_BOUND")
    unresolved = [] if coupled_error <= accuracy_bound else ["coupled_accuracy_after_amplification"]
    return {
        "status": "OPEN" if unresolved else "BOUND_VERIFIED",
        "scheme": "two-scalar-affine-transfers/v1",
        "coupling_theorem": "SciCert.Coupling.small_gain_bounds",
        "existence_theorem": "SciCert.Coupling.coupled_exists_unique",
        "component_errors": component_errors,
        "interface_errors": interface_errors,
        "coupled_error": coupled_error,
        "gain_product": gain_product,
        "accuracy_bound": accuracy_bound,
        "unresolved": unresolved,
        "conservation": "NOT_CLAIMED_AFFINE_OFFSETS",
        "not_established": ["physical_model_qualification", "production_admission"],
    }


def verify_dynamics(value: Any, *, budget: Budget | None = None) -> dict[str, Any]:
    if type(value) is dict and value.get("format") == "scicert-dynamics-certificate/0.7":
        return _verify_vector_polynomial_midpoint(value)
    if type(value) is dict and value.get("format") == "scicert-dynamics-certificate/0.6":
        return _verify_vector_quadratic_midpoint(value)
    if type(value) is dict and value.get("format") == "scicert-dynamics-certificate/0.5":
        return _verify_quadratic_midpoint(value)
    if type(value) is dict and value.get("format") in {
            DYNAMICS_FORMAT, EULER_DYNAMICS_FORMAT, MIDPOINT_DYNAMICS_FORMAT}:
        return _verify_affine_dynamics(value)
    value = _fields(value, {"format", "model_digest", "initial_error", "lipschitz", "nonlinear_witness", "steps", "events"})
    require(value["format"] == "scicert-dynamics-certificate/0.1", "DYNAMICS_FORMAT")
    budget = budget or Budget()
    _digest(value["model_digest"], "CONTINUOUS_MODEL_IDENTITY")
    lipschitz = _nonnegative(value["lipschitz"], "LIPSCHITZ_BOUND")
    error = _nonnegative(value["initial_error"], "INITIAL_ERROR")
    witness = _fields(value["nonlinear_witness"], {"status", "domain_digest"})
    require(witness["status"] in ("verified", "unresolved"), "NONLINEAR_WITNESS")
    if witness["status"] == "verified":
        _digest(witness["domain_digest"], "CONTRACTION_DOMAIN_IDENTITY")
    else:
        require(witness["domain_digest"] is None, "CONTRACTION_DOMAIN_IDENTITY")
    require(type(value["steps"]) is list and value["steps"], "DYNAMICS_STAGES")
    previous_end = None
    for stage in value["steps"]:
        stage = _fields(stage, {"stage_digest", "state_digest", "start", "end", "defect", "roundoff"})
        _digest(stage["stage_digest"], "ACTUAL_STAGE_IDENTITY")
        _digest(stage["state_digest"], "REALIZED_STATE_IDENTITY")
        start, end = rational(stage["start"]), rational(stage["end"])
        require(start < end and (previous_end is None or start == previous_end), "TIME_INTERVAL_COVERAGE")
        previous_end = end
        local = lipschitz * (end - start)
        require(local < 1, "STEP_STABILITY")
        defect = _nonnegative(stage["defect"], "DEFECT_BOUND")
        roundoff = _nonnegative(stage["roundoff"], "STEP_ROUNDOFF")
        # The local stability factor applies to the incoming error and new contributions.
        error = budget.fraction((error + defect + roundoff) / (1 - local))
    events = value["events"]
    require(type(events) is list, "EVENT_COVERAGE")
    for event in events:
        event = _fields(event, {"start", "end", "witness_digest"})
        require(rational(event["start"]) <= rational(event["end"]), "EVENT_INTERVAL")
        _digest(event["witness_digest"], "EVENT_WITNESS")
    return {
        "status": "BOUND_VERIFIED" if witness["status"] == "verified" else "OPEN",
        "final_time": value["steps"][-1]["end"],
        "trajectory_error": error,
        "stage_count": len(value["steps"]),
        "event_count": len(events),
        "unresolved": [] if witness["status"] == "verified" else ["existence_or_uniqueness"],
    }


def verify_coupling(value: Any) -> dict[str, Any]:
    if type(value) is dict and value.get("format") == COUPLING_FORMAT:
        return _verify_affine_coupling(value)
    value = _fields(value, {"format", "components", "interfaces", "gains"})
    require(value["format"] == "scicert-coupling-certificate/0.1", "COUPLING_FORMAT")
    components = value["components"]
    require(type(components) is list and components, "COUPLING_COMPONENTS")
    identifiers = set()
    total = Fraction(0)
    for component in components:
        component = _fields(component, {"id", "unit", "dimension", "error"})
        require(type(component["id"]) is str and component["id"] not in identifiers, "COUPLING_COMPONENT_IDENTITY")
        identifiers.add(component["id"])
        require(type(component["unit"]) is list and len(component["unit"]) == 7, "COUPLING_UNIT")
        require(type(component["dimension"]) is int and component["dimension"] > 0, "COUPLING_DIMENSION")
        total += _nonnegative(component["error"], "COMPONENT_ERROR")
    interfaces = value["interfaces"]
    require(type(interfaces) is list and len(interfaces) == len(components) - 1, "INTERFACE_COVERAGE")
    by_id = {component["id"]: component for component in components}
    for interface in interfaces:
        interface = _fields(interface, {"source", "destination", "error"})
        require(interface["source"] in by_id and interface["destination"] in by_id, "INTERFACE_IDENTITY")
        source, destination = by_id[interface["source"]], by_id[interface["destination"]]
        require(source["unit"] == destination["unit"] and source["dimension"] == destination["dimension"], "INTERFACE_TYPE")
        total += _nonnegative(interface["error"], "INTERFACE_ERROR")
    gains = [_nonnegative(gain, "COUPLING_GAIN") for gain in value["gains"]]
    require(len(gains) == len(interfaces), "COUPLING_GAIN_COVERAGE")
    gain_product = Fraction(1)
    for gain in gains:
        gain_product *= gain
    require(gain_product < 1, "SMALL_GAIN")
    return {"status": "BOUND_VERIFIED", "coupled_error": total / (1 - gain_product), "gain_product": gain_product}
