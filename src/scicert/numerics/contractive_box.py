"""Exact residual bounds for self-maps of a closed rational box."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require

Interval = tuple[Fraction, Fraction]


@dataclass(frozen=True)
class ContractiveEnclosure:
    """A sup-norm enclosure for each fixed point in the supplied map family."""

    gain: Fraction
    residual_upper: Fraction
    radius: Fraction
    enclosure: tuple[Interval, ...]


def enclose_contractive_box(
    domain: tuple[Interval, ...],
    image: tuple[Interval, ...],
    coordinate_gains: tuple[Fraction, ...],
    candidate: tuple[Fraction, ...],
    candidate_image: tuple[Interval, ...],
    *,
    budget: Budget | None = None,
) -> ContractiveEnclosure:
    """Use supplied uniform image and coordinate Lipschitz bounds.

    The caller establishes that the boxes enclose evaluations of the same
    maps and that each gain bounds its coordinate in the sup norm. All
    maps must share the domain. This operation checks the box inclusions,
    contraction, and exact a posteriori arithmetic.
    """
    budget = budget or Budget()
    n = len(domain)
    require(n > 0 and n == len(image) == len(coordinate_gains) == len(candidate) == len(candidate_image),
            "CONTRACTIVE_BOX_SHAPE")
    residuals = []
    rows = zip(domain, image, coordinate_gains, candidate, candidate_image, strict=True)
    for allowed, image_band, gain, trial, mapped in rows:
        budget.tick()
        require(all(type(band) is tuple and len(band) == 2
                    and all(type(value) is Fraction for value in band) and band[0] <= band[1]
                    for band in (allowed, image_band, mapped))
                and type(trial) is Fraction and type(gain) is Fraction and gain >= 0,
                "CONTRACTIVE_BOX_INTERVAL")
        require(allowed[0] <= image_band[0] <= image_band[1] <= allowed[1], "OPEN_GUARD", "box is not a self-map")
        require(allowed[0] <= trial <= allowed[1] and image_band[0] <= mapped[0] <= mapped[1] <= image_band[1],
                "CONTRACTIVE_BOX_EVALUATION_SCOPE")
        for value in (*allowed, *image_band, gain, trial, *mapped):
            budget.fraction(value)
        residuals.append(max(abs(budget.fraction(trial - mapped[0])), abs(budget.fraction(trial - mapped[1]))))
    gain = max(coordinate_gains)
    require(gain < 1, "OPEN_GUARD", "box contraction bound is at least one")
    residual = max(residuals)
    radius = budget.fraction(residual / (1 - gain))
    enclosure = tuple((max(lo, budget.fraction(x - radius)), min(hi, budget.fraction(x + radius)))
                      for x, (lo, hi) in zip(candidate, domain, strict=True))
    return ContractiveEnclosure(gain, residual, radius, enclosure)
