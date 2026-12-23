"""Accumulate scoped state-error witnesses without converting open terms to zero."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require


@dataclass(frozen=True)
class StateErrorStep:
    """Same-norm transition gain and one-step state errors on the admitted domain."""

    start: Fraction
    end: Fraction
    gain: Fraction | None
    defects: tuple[tuple[str, Fraction | None], ...]


@dataclass(frozen=True)
class StateErrorTrace:
    states: tuple[tuple[Fraction, Fraction | None], ...]
    open_terms: tuple[tuple[Fraction, str], ...]


def _valid(value: Fraction | None) -> bool:
    return value is None or type(value) is Fraction and value >= 0


def accumulate_state_error(initial: Fraction | None, steps: tuple[StateErrorStep, ...],
                           required: frozenset[str], budget: Budget | None = None) -> StateErrorTrace:
    """Compute E_next = gain*E + sum(defects) on one contiguous trajectory.

    The values must already bound same-norm state errors. This arithmetic
    neither proves a supplied gain nor derives local errors from residuals.
    """
    budget = budget or Budget()
    require(bool(steps) and bool(required) and _valid(initial), "TRAJECTORY_BOUND_SCOPE")
    prev_end = steps[0].start
    states = [(prev_end, initial)]
    error = initial
    pending = [] if initial is not None else [(prev_end, "initial_projection")]
    for step in steps:
        require(type(step.start) is Fraction and type(step.end) is Fraction
                and prev_end == step.start and step.start < step.end, "TRAJECTORY_BOUND_SUPPORT")
        defects = dict(step.defects)
        require(defects.keys() == required and len(defects) == len(step.defects),
                "TRAJECTORY_BOUND_DEFECT_ROSTER")
        require(_valid(step.gain) and all(_valid(q) for q in defects.values()), "TRAJECTORY_BOUND_DOMAIN")
        if step.gain is None:
            pending.append((step.end, "stability"))
        pending.extend((step.end, name) for name, value in defects.items() if value is None)
        if error is None or step.gain is None or any(q is None for q in defects.values()):
            error = None
        else:
            error = budget.fraction(budget.fraction(step.gain * error) + sum(defects.values()))
        states.append((step.end, error))
        prev_end = step.end
    return StateErrorTrace(tuple(states), tuple(pending))


def projected_error(gain: Fraction, temporal_weights: tuple[Fraction, ...],
                    state_radii: tuple[Fraction | None, ...], support_error: Fraction | None,
                    budget: Budget | None = None) -> Fraction | None:
    """Apply a proved Lipschitz observation map to a weighted state history."""
    budget = budget or Budget()
    require(type(gain) is Fraction and gain >= 0 and _valid(support_error)
            and bool(temporal_weights) and len(temporal_weights) == len(state_radii)
            and all(type(q) is Fraction for q in temporal_weights)
            and all(_valid(q) for q in state_radii), "TRAJECTORY_OBSERVATION_SCOPE")
    if support_error is None:
        return None
    total = Fraction(0)
    for w, error in zip(temporal_weights, state_radii, strict=True):
        if not w:
            continue
        if error is None:
            return None
        total = budget.fraction(total + budget.fraction(abs(w) * error))
    return budget.fraction(gain * total + support_error)


SignedErrorInterval = tuple[Fraction, Fraction]


def additive_error_bound(opening: SignedErrorInterval | None, increment: SignedErrorInterval | None,
                         endpoint: SignedErrorInterval | None, budget: Budget | None = None) -> SignedErrorInterval | None:
    """Bound the closing error for a checked additive recurrence on one coordinate.

    The increment bounds the signed difference between the two actual
    increments in the balance. The endpoint, if known, is an independent bound
    on the same closing error. A missing increment or opening supplies no
    propagated bound. A disjoint endpoint and propagated bound is a contradiction.
    """
    budget = budget or Budget()
    for interval in (opening, increment, endpoint):
        if interval is not None:
            require(type(interval) is tuple and len(interval) == 2 and
                    all(type(edge) is Fraction for edge in interval) and interval[0] <= interval[1],
                    "SIGNED_ERROR_INTERVAL")
            for edge in interval:
                budget.fraction(edge)
    if opening is None or increment is None:
        return endpoint
    propagated = (budget.fraction(opening[0] + increment[0]), budget.fraction(opening[1] + increment[1]))
    if endpoint is None:
        return propagated
    intersection = max(propagated[0], endpoint[0]), min(propagated[1], endpoint[1])
    require(intersection[0] <= intersection[1], "SIGNED_ERROR_CONTRADICTION")
    return intersection


def dissipative_discrepancy_bound(
    opening: SignedErrorInterval, forcing: SignedErrorInterval,
    rate: SignedErrorInterval, elapsed: SignedErrorInterval,
    budget: Budget | None = None,
) -> SignedErrorInterval:
    """Enclose the signed solution of E' = -kE + w for a constant positive k.

    The rate interval bounds the held k, forcing bounds w throughout the
    support, and elapsed bounds the nonnegative observation time. The
    result assumes the two paths satisfy the stated discrepancy law.
    """
    budget = budget or Budget()
    for interval in (opening, forcing, rate, elapsed):
        require(type(interval) is tuple and len(interval) == 2
                and all(type(edge) is Fraction for edge in interval)
                and interval[0] <= interval[1], "DISSIPATIVE_DISCREPANCY_INTERVAL")
        for edge in interval:
            budget.fraction(edge)
    rate_lo, rate_hi = rate
    first, last = elapsed
    require(rate_lo > 0 and first >= 0, "DISSIPATIVE_DISCREPANCY_DOMAIN")

    # Bound exp(-kt) with its tangent and the reciprocal tangent of exp(kt).
    one = Fraction(1)
    zero = Fraction(0)
    lower_exponent = budget.fraction(rate_lo * first)
    upper_exponent = budget.fraction(rate_hi * last)
    survival = max(zero, one - upper_exponent), budget.fraction(one / (one + lower_exponent))
    # Integrate the lower tangent to first, and the positive upper bounds
    # given by unit height and by the kernel integrated over all time.
    tangent_integral = budget.fraction(first * (one - budget.fraction(rate_hi * first) / 2))
    weight = (
        max(zero, tangent_integral),
        min(last, budget.fraction(one / rate_lo)),
    )
    retained = tuple(budget.fraction(factor * edge) for factor in survival for edge in opening)
    integrated = tuple(budget.fraction(factor * edge) for factor in weight for edge in forcing)
    return (budget.fraction(min(retained) + min(integrated)),
            budget.fraction(max(retained) + max(integrated)))


@dataclass(frozen=True)
class ComponentErrorScope:
    """Content identities of one model, component norm, and admissible branch."""

    model_sha256: str
    norm_sha256: str
    branch_sha256: str
    coordinates: tuple[str, ...]


@dataclass(frozen=True)
class ComponentErrorStep:
    """One contiguous transition in the scope's ordered coordinates.

    Gains are indexed by output then input. Each defect has one same-norm
    state error per output coordinate. An exact zero gain means the stated
    model bounds that dependence by zero. None leaves the gain or defect open.
    """

    scope: ComponentErrorScope
    start: Fraction
    end: Fraction
    gains: tuple[tuple[Fraction | None, ...], ...]
    defects: tuple[tuple[str, tuple[Fraction | None, ...]], ...]


@dataclass(frozen=True)
class ComponentErrorTrace:
    scope: ComponentErrorScope
    states: tuple[tuple[Fraction, tuple[Fraction | None, ...]], ...]
    open_terms: tuple[tuple[Fraction, str, str], ...]


@dataclass(frozen=True)
class ComponentObservation:
    """A bounded observation operator on explicitly named trajectory times.

    Weights are indexed in the same coordinate order as the state scope.
    Signed weights are bounded by their magnitudes. The support allowance
    covers the operator error beyond the weighted state radius.
    """

    scope: ComponentErrorScope
    operator_sha256: str
    weights: tuple[tuple[Fraction, tuple[Fraction | None, ...]], ...]
    support_error: Fraction | None


@dataclass(frozen=True)
class ComponentObservationBound:
    scope: ComponentErrorScope
    operator_sha256: str
    radius: Fraction | None
    open_terms: tuple[tuple[Fraction | None, str], ...]


def _digest(value: object) -> bool:
    return (type(value) is str and len(value) == 71 and value.startswith("sha256:")
            and all(c in "0123456789abcdef" for c in value[7:]))


def _component_dimension(scope: ComponentErrorScope) -> int:
    require(type(scope) is ComponentErrorScope and
            all(_digest(pin) for pin in (scope.model_sha256, scope.norm_sha256, scope.branch_sha256))
            and type(scope.coordinates) is tuple and bool(scope.coordinates)
            and all(type(name) is str and bool(name.strip()) for name in scope.coordinates)
            and len(set(scope.coordinates)) == len(scope.coordinates), "COMPONENT_BOUND_SCOPE")
    return len(scope.coordinates)


def _component_vector(values: tuple[Fraction | None, ...], dimension: int,
                      budget: Budget, *, signed: bool = False) -> None:
    require(type(values) is tuple and len(values) == dimension, "COMPONENT_BOUND_DIMENSION")
    for value in values:
        require(value is None or type(value) is Fraction and (signed or value >= 0),
                "COMPONENT_BOUND_DOMAIN")
        if value is None:
            budget.tick()
        else:
            budget.fraction(value)


def _component_products(weights: tuple[Fraction | None, ...], errors: tuple[Fraction | None, ...],
                        coordinates: tuple[str, ...], budget: Budget) -> tuple[Fraction, list[tuple[str, str]]]:
    weighted = Fraction(0)
    missing = []
    for weight, error, coordinate in zip(weights, errors, coordinates, strict=True):
        if weight is None:
            missing.append(("gain", coordinate))
        elif weight == 0:
            # This dependency has a checked zero coefficient even if its input is open.
            continue
        elif error is None:
            missing.append(("incoming", coordinate))
        else:
            weighted = budget.fraction(weighted + budget.fraction(abs(weight) * error))
    return weighted, missing


def accumulate_component_error(scope: ComponentErrorScope, initial: tuple[Fraction | None, ...],
                               steps: tuple[ComponentErrorStep, ...], required: frozenset[str],
                               budget: Budget | None = None) -> ComponentErrorTrace:
    """Accumulate E'_i <= sum_j G_ij E_j + sum_k B_ki in each checked block norm.

    The caller supplies the original proofs relating each gain and defect to
    the common model, norm and branch. This function verifies scope and
    arithmetic. Positive gains propagate open inputs only to their dependent
    outputs. Every required missing gain or defect leaves its output open.
    """
    budget = budget or Budget()
    dimension = _component_dimension(scope)
    names = scope.coordinates
    require(type(steps) is tuple and bool(steps) and type(required) is frozenset
            and all(type(name) is str and bool(name.strip()) for name in required),
            "COMPONENT_BOUND_ROSTER")
    _component_vector(initial, dimension, budget)
    require(type(steps[0]) is ComponentErrorStep and type(steps[0].start) is Fraction, "COMPONENT_BOUND_SUPPORT")
    at = budget.fraction(steps[0].start)
    states = [(at, initial)]
    pending = [(at, name, "initial_projection") for name, error in zip(names, initial, strict=True) if error is None]
    before = initial
    for step in steps:
        require(type(step) is ComponentErrorStep and step.scope == scope, "COMPONENT_BOUND_SCOPE_MISMATCH")
        require(type(step.start) is Fraction and type(step.end) is Fraction and at == step.start < step.end,
                "COMPONENT_BOUND_SUPPORT")
        at = budget.fraction(step.end)
        require(type(step.gains) is tuple and len(step.gains) == dimension, "COMPONENT_BOUND_DIMENSION")
        require(type(step.defects) is tuple and all(type(row) is tuple and len(row) == 2
                and type(row[0]) is str for row in step.defects), "COMPONENT_BOUND_DEFECT_ROSTER")
        defects = dict(step.defects)
        require(defects.keys() == required and len(defects) == len(step.defects),
                "COMPONENT_BOUND_DEFECT_ROSTER")
        for row in (*step.gains, *defects.values()):
            _component_vector(row, dimension, budget)
        after = []
        for index, name in enumerate(names):
            radius, missing = _component_products(step.gains[index], before, names, budget)
            pending.extend((at, name, f"{term}/{source}") for term, source in missing)
            for key in sorted(defects):
                defect = defects[key][index]
                if defect is None:
                    missing.append(("defect", key))
                    pending.append((at, name, f"defect/{key}"))
                else:
                    radius = budget.fraction(radius + defect)
            after.append(None if missing else radius)
        before = tuple(after)
        states.append((at, before))
    return ComponentErrorTrace(scope, tuple(states), tuple(pending))


def projected_component_error(trace: ComponentErrorTrace, observation: ComponentObservation,
                              budget: Budget | None = None) -> ComponentObservationBound:
    """Apply proved operator weights to explicit states in a common trajectory.

    Continuous observations require a support allowance for the difference
    between the actual observation and the weighted state operator.
    """
    budget = budget or Budget()
    require(type(trace) is ComponentErrorTrace and type(observation) is ComponentObservation
            and trace.scope == observation.scope and _digest(observation.operator_sha256),
            "COMPONENT_OBSERVATION_SCOPE")
    dimension = _component_dimension(trace.scope)
    require(_valid(observation.support_error) and type(observation.weights) is tuple and bool(observation.weights)
            and all(type(row) is tuple and len(row) == 2 and type(row[0]) is Fraction
                    for row in observation.weights), "COMPONENT_OBSERVATION_WEIGHTS")
    states = dict(trace.states)
    require(len(states) == len(trace.states), "COMPONENT_OBSERVATION_STATE_SUPPORT")
    sample_times = tuple(at for at, _ in observation.weights)
    require(tuple(sorted(set(sample_times))) == sample_times and set(sample_times) <= states.keys(),
            "COMPONENT_OBSERVATION_STATE_SUPPORT")
    total = Fraction(0) if observation.support_error is None else budget.fraction(observation.support_error)
    pending = [(None, "support_error")] if observation.support_error is None else []
    for at, weights in observation.weights:
        _component_vector(weights, dimension, budget, signed=True)
        error = states[at]
        _component_vector(error, dimension, budget)
        radius, missing = _component_products(weights, error, trace.scope.coordinates, budget)
        total = budget.fraction(total + radius)
        pending.extend((at, f"{term}/{coordinate}") for term, coordinate in missing)
    return ComponentObservationBound(trace.scope, observation.operator_sha256,
                                     None if pending else total, tuple(pending))
