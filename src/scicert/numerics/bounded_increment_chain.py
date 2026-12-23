"""Exact feasibility for a scalar state with successive bounded increments."""

from dataclasses import dataclass
from fractions import Fraction
from typing import cast

from ..core.budget import Budget
from ..core.errors import require

Interval = tuple[Fraction, Fraction]
State = tuple[Fraction, Fraction | None]


@dataclass(frozen=True)
class ChainConflict:
    node: int
    lower: Fraction
    upper: Fraction
    lower_from: int
    upper_from: int


@dataclass(frozen=True)
class IncrementChain:
    path: tuple[Fraction, ...] | None
    conflict: ChainConflict | None
    marginals: tuple[State, ...] | None = None


@dataclass(frozen=True)
class IncrementProjection:
    path: tuple[Fraction, ...] | None
    conflict: ChainConflict | None
    state_marginals: tuple[Interval, ...] | None = None
    increment_marginals: tuple[Interval, ...] | None = None


def _validate_increments(increments, budget):
    for change in increments:
        require(type(change) is tuple and len(change) == 2 and all(type(q) is Fraction for q in change)
                and change[0] <= change[1], "INCREMENT_CHAIN_CHANGE")
        for q in change:
            budget.fraction(q)


def _marginals(reachable, increments, budget):
    """Project complete feasible paths to each state after the forward pass."""
    result = [reachable[-1]]
    for (floor, ceiling), (inc_lo, inc_hi) in zip(reversed(reachable[:-1]), reversed(increments), strict=True):
        budget.tick()
        following_lo, following_hi = result[-1]
        floor = max(floor, budget.fraction(following_lo - inc_hi))
        if following_hi is not None:
            cutoff = budget.fraction(following_hi - inc_lo)
            ceiling = cutoff if ceiling is None else min(ceiling, cutoff)
        result.append((floor, ceiling))
    return tuple(reversed(result))


def bounded_increment_chain(states: tuple[State, ...], increments: tuple[Interval, ...],
                            *, budget: Budget | None = None, retain_marginals: bool = False) -> IncrementChain:
    """Find a path, or incompatible propagated bounds with their source nodes.

    State bounds are closed. An upper endpoint of None denotes no upper bound.
    The inputs describe independent state and increment interval constraints.
    Marginals, when requested, are the exact attainable range of each state
    among complete paths. A finite upper bound can propagate backward.
    """
    budget = budget or Budget()
    require(len(states) == len(increments) + 1, "INCREMENT_CHAIN_SHAPE")
    for state in states:
        require(type(state) is tuple and len(state) == 2 and type(state[0]) is Fraction
                and (state[1] is None or type(state[1]) is Fraction), "INCREMENT_CHAIN_STATE")
        budget.fraction(state[0])
        if state[1] is not None:
            budget.fraction(state[1])
    _validate_increments(increments, budget)
    return _solve_chain(states, increments, budget, retain_marginals=retain_marginals)


def _solve_chain(states, increments, budget, *, retain_marginals):
    lower, upper = states[0]
    low_origin = high_origin = 0
    reachable = []
    for i, (floor, ceiling) in enumerate(states):
        budget.tick()
        if i:
            inc_lo, inc_hi = increments[i - 1]
            lower = budget.fraction(lower + inc_lo)
            if upper is not None:
                upper = budget.fraction(upper + inc_hi)
            if lower < floor:
                lower, low_origin = floor, i
            if ceiling is not None and (upper is None or ceiling < upper):
                upper, high_origin = ceiling, i
        if upper is not None and upper < lower:
            return IncrementChain(None, ChainConflict(i, lower, upper, low_origin, high_origin))
        reachable.append((lower, upper))

    path = [lower]
    for (lo, _), (_, inc_hi) in zip(reversed(reachable[:-1]), reversed(increments), strict=True):
        budget.tick()
        path.append(max(lo, budget.fraction(path[-1] - inc_hi)))
    marginals = _marginals(reachable, increments, budget) if retain_marginals else None
    return IncrementChain(tuple(reversed(path)), None, marginals)


def _anchored_face_bands(states, increments, anchor, budget):
    """Use finite intervals implied by the original anchor for missing endpoints."""
    fixed = cast(Interval, states[anchor])
    implied = [fixed] * len(states)
    for i in range(anchor - 1, -1, -1):
        lo, hi = implied[i + 1]
        inc_lo, inc_hi = increments[i]
        implied[i] = budget.fraction(lo - inc_hi), budget.fraction(hi - inc_lo)
    for i in range(anchor, len(increments)):
        lo, hi = implied[i]
        inc_lo, inc_hi = increments[i]
        implied[i + 1] = budget.fraction(lo + inc_lo), budget.fraction(hi + inc_hi)
    return tuple(
        inferred if observed is None else (observed[0], inferred[1] if observed[1] is None else observed[1])
        for observed, inferred in zip(states, implied, strict=True)
    )


def project_bounded_increment_chain(states: tuple[State | None, ...], increments: tuple[Interval, ...],
                                    *, budget: Budget | None = None) -> IncrementProjection:
    """Find exact face and adjacent-increment marginals of a single feasible chain.

    A None state has no supplied bounds. A state with an open upper endpoint
    has no supplied upper bound. At least one observed state must have both
    finite endpoints. Bounds inferred from that anchor are conditional on all
    increment premises and do not become independent observations.
    """
    work = budget or Budget()
    require(type(states) in (tuple, list) and type(increments) in (tuple, list)
            and len(states) == len(increments) + 1, "INCREMENT_CHAIN_SHAPE")
    require(len(states) + len(increments) <= work.limits.objects, "RESOURCE_LIMIT", "Increment chain has too many operands")
    anchor = None
    for i, state in enumerate(states):
        work.tick()
        if state is None:
            continue
        require(type(state) is tuple and len(state) == 2 and type(state[0]) is Fraction
                and (state[1] is None or type(state[1]) is Fraction), "INCREMENT_CHAIN_STATE")
        work.fraction(state[0])
        if state[1] is not None:
            work.fraction(state[1])
            if anchor is None:
                anchor = i
    require(anchor is not None, "INCREMENT_CHAIN_FINITE_ANCHOR")
    _validate_increments(increments, work)
    faces = _anchored_face_bands(states, increments, anchor, work)
    solved = _solve_chain(faces, increments, work, retain_marginals=True)
    if solved.conflict is not None:
        conflict = solved.conflict
        low_origin = anchor if states[conflict.lower_from] is None else conflict.lower_from
        upper_state = states[conflict.upper_from]
        high_origin = anchor if upper_state is None or upper_state[1] is None else conflict.upper_from
        return IncrementProjection(
            None, ChainConflict(conflict.node, conflict.lower, conflict.upper, low_origin, high_origin),
        )

    # The finite anchor and the finite local increments guarantee finite
    # state marginals even for original faces with missing bounds.
    state_bands = cast(tuple[Interval, ...], solved.marginals)
    step_bands = []
    for left, right, change in zip(state_bands[:-1], state_bands[1:], increments, strict=True):
        minimum = work.fraction(right[0] - left[1])
        maximum = work.fraction(right[1] - left[0])
        step_bands.append((max(change[0], minimum), min(change[1], maximum)))
    return IncrementProjection(solved.path, None, state_bands, tuple(step_bands))
