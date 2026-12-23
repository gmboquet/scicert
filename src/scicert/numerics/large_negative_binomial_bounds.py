"""Outward-rounded normalized negative-binomial count enclosures.

The input shape ``tau`` and success parameter ``nu`` define the recurrence
P(k+1)/P(k) = (k+tau)(1-nu)/(k+1). A positive geometric majorant closes the
omitted right tail. This is a bounded host arithmetic routine, not a formal
GeoLean or full SciCert scientific certificate.
"""

from fractions import Fraction

from ..core.errors import require

SCALE = 10**50
SHAPE_MAX = 1000
COUNT_MAX = 5000
TERM_MAX = 100_000
RELATIVE_TAIL_LIMIT = Fraction(1, 10**20)


def _ceildiv(numerator: int, denominator: int) -> int:
    return -(-numerator // denominator)


def _multiply(lower: int, upper: int, factor: Fraction) -> tuple[int, int]:
    require(factor >= 0, 'EARTH_NBD_RATIO')
    return (lower * factor.numerator // factor.denominator,
            _ceildiv(upper * factor.numerator, factor.denominator))


def count_probability_bounds(tau: Fraction, nu: Fraction, count: int, censor: str,
                             *, relative_tail_limit: Fraction = RELATIVE_TAIL_LIMIT
                             ) -> tuple[Fraction, Fraction]:
    """Enclose exact NBD point, inclusive-left, or inclusive-right probability.

    Every finite recurrence multiplication is rounded outward on a 50-digit
    integer grid. The positive omitted tail is bounded by its first term over
    ``1-q``, where ``q`` is an upper bound on every later recurrence ratio.
    The returned Fractions enclose the law for the supplied exact rational
    parameters; externally rounded or estimated parameter uncertainty is open.
    """
    require(type(tau) is Fraction and 0 < tau <= SHAPE_MAX and
            type(nu) is Fraction and Fraction(1, 100_000) <= nu < 1 and
            type(count) is int and 0 <= count <= COUNT_MAX and
            censor in {'none', 'left', 'right'} and
            type(relative_tail_limit) is Fraction and
            0 < relative_tail_limit <= Fraction(1, 100),
            'EARTH_NBD_SCOPE')
    p = 1 - nu

    def ratio(k: int) -> Fraction:
        return (k + tau) * p / (k + 1)

    mode = max(0, int((tau - 1) * p / nu)) if tau > 1 else 0
    require(mode <= TERM_MAX, 'RESOURCE_LIMIT', 'NBD mode exceeds term budget')
    weights = [(0, 0)] * mode + [(SCALE, SCALE)]
    for k in range(mode, 0, -1):
        weights[k - 1] = _multiply(*weights[k], 1 / ratio(k - 1))
    sum_lower = sum(item[0] for item in weights)
    sum_upper = sum(item[1] for item in weights)
    lower, upper = weights[-1]
    top = mode
    while True:
        current_ratio = ratio(top)
        next_upper = _ceildiv(upper * current_ratio.numerator,
                              current_ratio.denominator)
        # Ratios decrease to p when tau >= 1 and increase to p when tau < 1.
        q = max(current_ratio, p)
        require(q < 1, 'EARTH_NBD_TAIL_SCOPE')
        omitted_upper = _ceildiv(next_upper * q.denominator,
                                  q.denominator - q.numerator)
        if top >= count and omitted_upper <= relative_tail_limit * sum_lower:
            break
        require(top < TERM_MAX, 'RESOURCE_LIMIT', 'NBD tail did not close within term budget')
        lower, upper = _multiply(lower, upper, current_ratio)
        weights.append((lower, upper))
        sum_lower += lower
        sum_upper += upper
        top += 1
    require(sum_lower > 0, 'EARTH_NBD_NORMALIZER')
    denominator_lower = sum_lower
    denominator_upper = sum_upper + omitted_upper
    if censor == 'none':
        numerator_lower, numerator_upper = weights[count]
    elif censor == 'left':
        numerator_lower = sum(item[0] for item in weights[:count + 1])
        numerator_upper = sum(item[1] for item in weights[:count + 1])
    else:
        numerator_lower = sum(item[0] for item in weights[count:])
        numerator_upper = sum(item[1] for item in weights[count:]) + omitted_upper
    probability_lower = Fraction(numerator_lower, denominator_upper)
    probability_upper = min(Fraction(1), Fraction(numerator_upper, denominator_lower))
    require(0 <= probability_lower <= probability_upper <= 1,
            'EARTH_NBD_ENCLOSURE')
    return probability_lower, probability_upper
