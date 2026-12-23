"""Exact envelopes for monotone piecewise affine laws with uncertain ordinates."""

from bisect import bisect_right
from dataclasses import dataclass
from fractions import Fraction
from itertools import accumulate

from ..core.budget import Budget
from ..core.errors import require

Interval = tuple[Fraction, Fraction]


@dataclass(frozen=True)
class MonotoneAffineFamily:
    """All nondecreasing linear interpolants through the allowed knot ordinates.

    Knots share exact, strictly increasing abscissae. Each ordinates pair is a
    closed bound on one knot. No interpolation across an unsupported domain
    or assertion about the physical law between knots is implied.
    """

    abscissae: tuple[Fraction, ...]
    ordinates: tuple[Interval, ...]

    def __post_init__(self):
        require(type(self.abscissae) is tuple and type(self.ordinates) is tuple
                and len(self.abscissae) == len(self.ordinates) >= 2
                and all(type(x) is Fraction for x in self.abscissae)
                and all(a < b for a, b in zip(self.abscissae, self.abscissae[1:])),
                "MONOTONE_AFFINE_ABSCISSAE")
        require(all(type(band) is tuple and len(band) == 2
                    and all(type(edge) is Fraction for edge in band) and band[0] <= band[1]
                    for band in self.ordinates), "MONOTONE_AFFINE_ORDINATES")
        lower = tuple(accumulate((band[0] for band in self.ordinates), max))
        upper = tuple(accumulate((band[1] for band in reversed(self.ordinates)), min))[::-1]
        ordered = tuple(zip(lower, upper, strict=True))
        require(all(lo <= hi for lo, hi in ordered), "MONOTONE_AFFINE_EMPTY_FAMILY")
        object.__setattr__(self, "ordinates", ordered)

    def _value(self, x: Fraction, budget: Budget) -> Interval:
        left = min(bisect_right(self.abscissae, x) - 1, len(self.abscissae) - 2)
        lo, hi = self.abscissae[left:left + 2]
        ratio = budget.fraction((x - lo) / (hi - lo))
        a, b = self.ordinates[left:left + 2]
        return tuple(budget.fraction((1 - ratio) * start + ratio * stop)
                     for start, stop in zip(a, b, strict=True))

    def image(self, support: Interval, budget: Budget | None = None) -> tuple[Interval, Fraction]:
        """Return the exact monotone value hull and a uniform Lipschitz bound."""
        require(type(support) is tuple and len(support) == 2
                and all(type(edge) is Fraction for edge in support)
                and self.abscissae[0] <= support[0] <= support[1] <= self.abscissae[-1],
                "MONOTONE_AFFINE_SUPPORT")
        budget = budget or Budget()
        first, last = (budget.fraction(edge) for edge in support)
        lower = self._value(first, budget)[0]
        upper = self._value(last, budget)[1]
        gains = []
        for i, (left, right) in enumerate(zip(self.abscissae, self.abscissae[1:])):
            if left <= last and first <= right:
                gain = (self.ordinates[i + 1][1] - self.ordinates[i][0]) / (right - left)
                gains.append(budget.fraction(gain))
        return (lower, upper), max(gains)
