"""Exact rational Poisson mass and tail enclosures for large-count studies.

The normalization constant exp(rate) cancels. We sum weights relative to the
mode and bound the unsummed positive right tail by a geometric series. All
arithmetic in the enclosure is rational; no floating-point tail decision is
used. This is a host numerical enclosure, not a formal GeoLean proof.
"""

from fractions import Fraction

from ..core.errors import require

RATE_MAX = 1000
COUNT_MAX = 5000
TERM_MAX = 8000
RELATIVE_TAIL_LIMIT = Fraction(1, 10**20)


def count_probability_bounds(rate: Fraction, count: int, censor: str,
                             *, relative_tail_limit: Fraction = RELATIVE_TAIL_LIMIT
                             ) -> tuple[Fraction, Fraction]:
    """Enclose P(X=count), P(X<=count), or P(X>=count) for a Poisson X.

    ``censor`` is respectively ``none``, ``left``, or ``right``. The returned
    rational endpoints contain the exact probability for the supplied rational
    rate. The rate itself must be a source-bound input enclosure if it came
    from a rounded published number.
    """
    require(type(rate) is Fraction and 0 <= rate <= RATE_MAX and
            type(count) is int and 0 <= count <= COUNT_MAX and
            censor in {'none', 'left', 'right'} and
            type(relative_tail_limit) is Fraction and
            0 < relative_tail_limit <= Fraction(1, 100),
            'EARTH_POISSON_SCOPE')
    if rate == 0:
        value = int(count == 0) if censor == 'none' else (1 if censor == 'left' else int(count == 0))
        return Fraction(value), Fraction(value)

    mode = rate.numerator // rate.denominator
    weights = [Fraction(0)] * (mode + 1)
    weights[mode] = Fraction(1)
    for k in range(mode, 0, -1):
        weights[k - 1] = weights[k] * k / rate
    finite_sum = sum(weights, Fraction(0))
    last = weights[-1]
    top = mode
    while True:
        first_omitted = last * rate / (top + 1)
        ratio_ceiling = rate / (top + 2)
        require(ratio_ceiling < 1, 'EARTH_POISSON_TAIL_SCOPE')
        omitted_upper = first_omitted / (1 - ratio_ceiling)
        if top >= count and omitted_upper <= relative_tail_limit * finite_sum:
            break
        require(top < TERM_MAX, 'RESOURCE_LIMIT', 'Poisson tail did not close within term budget')
        top += 1
        last = first_omitted
        weights.append(last)
        finite_sum += last

    denominator_lower = finite_sum
    denominator_upper = finite_sum + omitted_upper
    if censor == 'none':
        numerator_lower = numerator_upper = weights[count]
    elif censor == 'left':
        numerator_lower = numerator_upper = sum(weights[:count + 1], Fraction(0))
    else:
        numerator_lower = sum(weights[count:], Fraction(0))
        numerator_upper = numerator_lower + omitted_upper
    lower = numerator_lower / denominator_upper
    upper = numerator_upper / denominator_lower
    require(0 <= lower <= upper <= 1 + relative_tail_limit,
            'EARTH_POISSON_ENCLOSURE')
    return lower, min(Fraction(1), upper)
