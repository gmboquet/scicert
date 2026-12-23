"""Exact sign-bracketing arithmetic for interval-valued residual evaluations."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Callable

from ..core.budget import Budget
from ..core.errors import require

Interval = tuple[Fraction, Fraction]


@dataclass(frozen=True)
class RootBracket:
    interval: Interval
    lower_residual: Interval
    upper_residual: Interval
    status: str
    evaluations: int


def _is_exact_interval(value: object) -> bool:
    return (type(value) is tuple and len(value) == 2 and all(type(endpoint) is Fraction for endpoint in value)
            and value[0] <= value[1])


def _negate(interval: Interval) -> Interval:
    return -interval[1], -interval[0]


def decreasing_zero(evaluate: Callable[[Fraction], Interval], domain: Interval,
                    tolerance: Fraction, *, budget: Budget | None = None, clamp_left: bool = False) -> RootBracket:
    """Enclose a zero conditional on continuous, strictly decreasing residuals.

    Evaluate must enclose values for the same residual at the supplied point.
    A definite endpoint sign is retained whenever the interval is shortened.
    A straddling residual by itself supplies no sign. In that case evaluate the
    two quarter points, and retain the last certified bracket if they fail to
    narrow it. An unsupported initial bracket is reported separately.
    With clamp_left, a residual already nonpositive at the lower domain
    boundary selects that boundary. An unresolved residual there leaves
    the boundary as a valid lower bound on the constrained solution.
    """
    budget = budget or Budget()
    require(_is_exact_interval(domain) and domain[0] < domain[1] and type(tolerance) is Fraction and tolerance > 0,
            'MONOTONE_BRACKET_DOMAIN')
    lo, hi = domain
    n = 0

    def sample(x):
        nonlocal n
        budget.fraction(x)
        result = evaluate(x)
        require(_is_exact_interval(result), 'MONOTONE_BRACKET_EVALUATION')
        n += 1
        return tuple(budget.fraction(v) for v in result)

    low, high = sample(lo), sample(hi)
    if (not clamp_left and low[0] < 0) or high[1] > 0:
        return RootBracket(domain, low, high, 'ENDPOINT_SIGN_UNRESOLVED', n)
    if low[1] == 0 or (clamp_left and low[1] < 0):
        return RootBracket((lo, lo), low, low, 'ENCLOSED', n)
    if high[0] == 0:
        return RootBracket((hi, hi), high, high, 'ENCLOSED', n)

    while budget.fraction(hi - lo) > tolerance:
        mid = budget.fraction((lo + hi) / 2)
        middle = sample(mid)
        if middle[0] == middle[1] == 0:
            return RootBracket((mid, mid), middle, middle, 'ENCLOSED', n)
        if middle[0] >= 0:
            lo, low = mid, middle
        elif middle[1] <= 0:
            hi, high = mid, middle
        else:
            old = lo, hi
            for x in ((lo + mid) / 2, (mid + hi) / 2):
                band = sample(x)
                if band[0] == band[1] == 0:
                    return RootBracket((x, x), band, band, 'ENCLOSED', n)
                if band[0] >= 0 and x > lo:
                    lo, low = x, band
                if band[1] <= 0 and x < hi:
                    hi, high = x, band
            require(lo <= hi, 'MONOTONE_BRACKET_CONTRADICTORY_EVALUATIONS')
            if old == (lo, hi):
                return RootBracket(old, low, high, 'INTERIOR_SIGN_UNRESOLVED', n)
    return RootBracket((lo, hi), low, high, 'ENCLOSED', n)


def increasing_zero(
    evaluate: Callable[[Fraction], Interval], domain: Interval, tolerance: Fraction, *,
    budget: Budget | None = None, clamp_left: bool = False,
) -> RootBracket:
    """Enclose a zero conditional on continuous, strictly increasing residuals.

    Endpoint residuals retain the evaluator's increasing sign convention.
    With clamp_left, a definitely nonnegative left residual selects the
    left boundary. The sign-resolution statuses and evaluation count
    follow decreasing_zero applied to the negated residual.
    """
    def reflected(x: Fraction) -> Interval:
        sample = evaluate(x)
        require(_is_exact_interval(sample), 'MONOTONE_BRACKET_EVALUATION')
        return _negate(sample)

    bracket = decreasing_zero(reflected, domain, tolerance, budget=budget, clamp_left=clamp_left)
    return RootBracket(bracket.interval, _negate(bracket.lower_residual), _negate(bracket.upper_residual),
                       bracket.status, bracket.evaluations)


def midpoint_witness_domain(
    root_interval: Interval, domain: Interval, tolerance: Fraction, *, budget: Budget | None = None,
) -> Interval:
    """Bound deterministic approximate midpoints of certified point-root brackets.

    Supply an ideal root interval inside the search domain. Each midpoint
    must come from a bracket in that domain that contains its corresponding
    ideal root and has width at most the given tolerance. Its distance from
    the root is at most half that tolerance. The returned exact padded band
    is intersected with the search domain.
    """
    require(_is_exact_interval(root_interval) and _is_exact_interval(domain)
            and domain[0] <= root_interval[0] <= root_interval[1] <= domain[1]
            and type(tolerance) is Fraction and tolerance >= 0, 'MONOTONE_MIDPOINT_DOMAIN')
    work = budget if budget is not None else Budget()
    domain_lo, domain_hi = map(work.fraction, domain)
    root_lo, root_hi = map(work.fraction, root_interval)
    pad = work.fraction(work.fraction(tolerance) / 2)
    return max(domain_lo, work.fraction(root_lo - pad)), min(domain_hi, work.fraction(root_hi + pad))
