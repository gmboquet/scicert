"""Exact binomial tail arithmetic and outward-rounded probability bounds."""
from fractions import Fraction


def binomial_tail_numerator(n, k, numerator, denominator):
    """Numerator of P(Bin(n, numerator/denominator) >= k) over denominator**n."""
    complement = denominator - numerator
    if k == 0 or complement == 0:
        return denominator**n
    if numerator == 0:
        return 0
    if k <= n - k + 1:
        term = complement**n
        subtotal = term
        for i in range(k - 1):
            term = term * (n - i) * numerator // ((i + 1) * complement)
            subtotal += term
        return denominator**n - subtotal
    term = numerator**n
    subtotal = term
    for i in range(n, k, -1):
        term = term * i * complement // ((n - i + 1) * numerator)
        subtotal += term
    return subtotal


def lower_binomial_probability(n, k, risk, bits):
    """Round the one-sided Clopper–Pearson lower limit down to a dyadic grid."""
    if k == 0:
        return Fraction(0)
    denominator = 1 << bits
    limit = risk.numerator * denominator**n
    lower, upper = 0, denominator
    # The upper tail increases with p. Find the greatest grid point whose
    # tail is within the allocated risk.
    while upper - lower > 1:
        mid = (lower + upper) // 2
        if binomial_tail_numerator(n, k, mid, denominator) * risk.denominator <= limit:
            lower = mid
        else:
            upper = mid
    return Fraction(lower, denominator)
