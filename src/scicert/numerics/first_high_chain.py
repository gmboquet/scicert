"""Exact first-hit projection for finite scalar bounds with adjacent increments."""

from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require
from .bounded_increment_chain import ChainConflict, bounded_increment_chain

Interval = tuple[Fraction, Fraction]


@dataclass(frozen=True)
class FirstHighChain:
    possible_first: tuple[int, ...]
    nonattainment_possible: bool
    conflict: ChainConflict | None = None


def first_high_chain(states: tuple[Interval, ...], increments: tuple[Interval, ...],
                     threshold: Fraction, *, budget: Budget | None = None) -> FirstHighChain:
    """Project complete chains onto their first sample at or above the threshold.

    A chain with incompatible premises has a conflict. Its empty hit set and
    false nonattainment flag describe an empty feasible family.
    """
    work = budget or Budget()
    require(type(threshold) is Fraction, "FIRST_HIGH_CHAIN_THRESHOLD")
    require(all(type(state) is tuple and len(state) == 2 and type(state[1]) is Fraction
                for state in states), "FIRST_HIGH_CHAIN_FINITE")
    threshold = work.fraction(threshold)
    feasible = bounded_increment_chain(states, increments, budget=work, retain_marginals=True)
    if feasible.conflict is not None:
        return FirstHighChain((), False, feasible.conflict)

    possible = []
    lower, upper = feasible.marginals[0]
    upper_closed = True
    for i, (floor, ceiling) in enumerate(feasible.marginals):
        work.tick()
        if i:
            inc_lo, inc_hi = increments[i - 1]
            lower = max(floor, work.fraction(lower + inc_lo))
            upper = work.fraction(upper + inc_hi)
            if ceiling < upper:
                upper, upper_closed = ceiling, True
        if lower > upper or (lower == upper and not upper_closed):
            return FirstHighChain(tuple(possible), False)
        # A low prefix reaching this state can use any complete-path suffix
        # through the same value. An inclusive high can occur at this label.
        if threshold < upper or (threshold == upper and upper_closed):
            possible.append(i)
        if threshold <= lower:
            return FirstHighChain(tuple(possible), False)
        if threshold <= upper:
            upper, upper_closed = threshold, False
    return FirstHighChain(tuple(possible), True)
