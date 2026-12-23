"""Exact consequences of signed uniform geometric gap bounds."""

import re
from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require
from .tail_front import tail_crossing_enclosure

Exact = int | Fraction
Interval = tuple[Fraction, Fraction]
CONDITIONAL = "CONDITIONAL_ON_UNIFORM_GEOMETRIC_GAPS"


@dataclass(frozen=True)
class UniformGeometricGap:
    """Caller-supplied premise and digest of its independent warrant.

    At every cut of the common physical support, the gap from level k
    to level k+1 lies in ratio**k times first_gap, for every k >= 0.
    Level zero denotes the supplied baseline. The caller binds the
    asserted bound and support to the warrant, and verifies its authority.
    A finite refinement history alone cannot witness this condition.
    """

    first_gap: tuple[Exact, Exact]
    ratio: Exact
    warrant_sha256: str


@dataclass(frozen=True)
class TailLimitBand:
    status: str
    signed_remainder: Interval
    position_interval: Interval
    warrant_sha256: str


def geometric_signed_remainder(
    first_gap: tuple[Exact, Exact], ratio: Exact, *, budget: Budget | None = None
) -> Interval:
    """Sum the assumed signed geometric envelopes from the first omitted gap.

    For every k >= 0 the k-th omitted term must lie in ratio**k times
    first_gap. The return value is conditional arithmetic for that
    assumption. It is independent of a regression or a sample of gaps.
    """
    work = budget if budget is not None else Budget()
    require(type(first_gap) is tuple and len(first_gap) == 2,
            "GEOMETRIC_TAIL_GAP", "Expected a closed signed gap interval")
    supplied = (*first_gap, ratio)
    require(all(type(value) in (int, Fraction) for value in supplied),
            "GEOMETRIC_TAIL_RATIONAL", "Expected exact interval endpoints and ratio")
    require(all(max(value.numerator.bit_length(), value.denominator.bit_length())
                <= work.limits.input_integer_bits for value in supplied),
            "INTEGER_LIMIT", "A geometric-tail input exceeds the integer input limit")
    lower, upper, ratio = map(work.fraction, map(Fraction, supplied))
    require(lower <= upper, "GEOMETRIC_TAIL_GAP", "Signed gap interval is reversed")
    require(0 <= ratio < 1, "GEOMETRIC_TAIL_RATIO", "Expected a nonnegative ratio below one")
    denominator = work.fraction(1 - ratio)
    return work.fraction(lower / denominator), work.fraction(upper / denominator)


def limit_tail_crossing_band(
    cells, threshold: Exact, *, uniform_gap: UniformGeometricGap, budget: Budget | None = None
) -> TailLimitBand:
    """Enclose the first threshold crossing of the conditional uniform tail limit.

    The baseline cells give nonnegative piecewise-constant line densities
    on the common support. The digest records the caller's independent
    warrant for every omitted gap on that support. This function evaluates
    its consequence and carries the premise's identity. Identifying the limit
    with a physical continuum solution requires its own evidence.
    """
    require(type(uniform_gap) is UniformGeometricGap and type(uniform_gap.warrant_sha256) is str
            and len(uniform_gap.warrant_sha256) == 71
            and re.fullmatch(r"sha256:[0-9a-f]{64}", uniform_gap.warrant_sha256) is not None,
            "GEOMETRIC_TAIL_WARRANT", "Expected a uniform-gap premise with a SHA-256 witness reference")
    work = budget if budget is not None else Budget()
    remainder = geometric_signed_remainder(uniform_gap.first_gap, uniform_gap.ratio, budget=work)
    interval = tail_crossing_enclosure(cells, threshold, remainder, budget=work)
    return TailLimitBand(CONDITIONAL, remainder, interval, uniform_gap.warrant_sha256)
