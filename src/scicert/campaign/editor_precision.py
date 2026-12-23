"""Exact pre-enrollment design and simultaneous editor bounds. No experiment execution."""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from math import comb

from ..core.errors import require
from .resources import address, identity, natural

ALPHA = Fraction(1, 480)       # 0.05 / 24
POWER = Fraction(119, 120)     # 1 - 0.20 / 24
NULL = Fraction(11, 20)
ALTERNATIVE = Fraction(3, 4)


def _ratio(q):
    return f"{q.numerator}/{q.denominator}"


def _numbers(n, p):
    require(type(n) is int and 1 <= n <= 512 and type(p) is Fraction and 0 <= p <= 1, "EDITOR_EXACT")
    return p.numerator, p.denominator - p.numerator, p.denominator ** n


def tail(n, k, p):
    """Inclusive binomial upper tail using integer arithmetic even at p=0 and p=1."""
    a, b, denominator = _numbers(n, p)
    require(type(k) is int and 0 <= k <= n, "EDITOR_COUNT")
    if k == 0 or b == 0:
        return Fraction(1)
    if a == 0:
        return Fraction(0)
    term = comb(n, k) * a ** k * b ** (n - k)
    total = term
    for i in range(k, n):
        term = term * (n - i) * a // ((i + 1) * b)
        total += term
    return Fraction(total, denominator)


def critical(n, *, null=NULL, alpha=ALPHA):
    """Smallest k with strictly sub-alpha tail. Equality is insufficient."""
    a, b, denominator = _numbers(n, null)
    require(type(alpha) is Fraction and 0 < alpha < 1 and 0 < null < 1, "EDITOR_EXACT")
    term, cumulative, answer = a ** n, 0, None
    for k in range(n, 0, -1):
        cumulative += term
        if cumulative * alpha.denominator >= alpha.numerator * denominator:
            break
        answer = k
        term = term * k * b // ((n - k + 1) * a)
    return answer


def enrollment(*, maximum=512, null=NULL, alternative=ALTERNATIVE, alpha=ALPHA, power=POWER):
    """Produce the entire search prefix, including n with no achievable critical count."""
    require(type(maximum) is int and 1 <= maximum <= 512 and type(alternative) is Fraction
            and type(null) is Fraction and 0 < null < alternative < 1
            and type(power) is Fraction and 0 < power <= 1, "EDITOR_DESIGN")
    rows = []
    for n in range(1, maximum + 1):
        k = critical(n, null=null, alpha=alpha)
        attained = None if k is None else tail(n, k, alternative)
        rows.append({"n": n, "critical": k, "power": _ratio(attained) if k else None})
        if attained is not None and attained >= power:
            return n, rows
    return None, rows


def lower_bound(n, k, *, alpha=ALPHA, null=NULL, bits=48):
    """Enclose the inverted tail on a dyadic grid. Decide against the exact null tail."""
    require(type(bits) is int and 1 <= bits <= 96 and type(alpha) is Fraction and 0 < alpha < 1
            and type(null) is Fraction and 0 < null < 1, "EDITOR_PRECISION")
    prob = tail(n, k, null)
    lo, hi = 0, (1 << bits) if k else 0
    scale = 1 << bits
    while hi - lo > 1:
        mid = (lo + hi) // 2
        q = tail(n, k, Fraction(mid, scale))
        if q == alpha:
            lo = hi = mid
        elif q > alpha:
            hi = mid
        else:
            lo = mid
    return {"n": n, "k": k, "lower": _ratio(Fraction(lo, scale)), "upper": _ratio(Fraction(hi, scale)),
            "null": _ratio(null), "alpha": _ratio(alpha), "tail": _ratio(prob), "exceeds": prob < alpha}


@dataclass(frozen=True)
class Registration:
    """Custodian adopts this identity as the frame sampling field before development."""

    population: str
    randomization: str
    independence_review: str
    independent_draws: bool
    harm_rule: str
    prices: str
    maximum_loss_count: int
    maximum_credits: int
    credits_per_block: int

    def __post_init__(self):
        require(all(map(address, (self.population, self.randomization, self.independence_review,
                                  self.harm_rule, self.prices))) and type(self.independent_draws) is bool
                and all(map(natural, (self.maximum_loss_count, self.maximum_credits, self.credits_per_block)))
                and self.credits_per_block > 0, "EDITOR_REGISTRATION")

    def record(self):
        n, rows = enrollment()
        return {"format": "scicert-paired-editor-precision/1", **vars(self), "contrasts": 24,
                "alpha": _ratio(ALPHA), "power": _ratio(POWER), "null": _ratio(NULL),
                "alternative": _ratio(ALTERNATIVE), "maximum": 512,
                "blocks_per_family": n, "search": rows,
                "projected_credits": None if n is None else 2 * n * self.credits_per_block}

    @property
    def identity(self):
        return identity(self.record())
