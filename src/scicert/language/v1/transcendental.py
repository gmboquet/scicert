"""Directed real enclosures for exact, dimensionless source arguments.

All recurrence endpoints are integers in units of 1 / scale. The caller
charges the series and range-reduction steps against the language budget.
"""
from fractions import Fraction


def _ceil(n, d):
    return -(-n // d)


def _log_unit(n, d, scale, step):
    """Bound log(n/d) for 1 <= n/d <= 2 using twice the atanh series."""
    if n == d:
        return 0, 0
    # z = (x-1)/(x+1) lies between zero and 1/3.
    num = (n - d) * scale
    lo, hi = num // (n + d), _ceil(num, n + d)
    z2_lo = lo * lo // scale
    z2_hi = _ceil(hi * hi, scale)
    left = right = 0
    odd = 1
    while True:
        step()
        left += 2 * lo // odd
        right += _ceil(2 * hi, odd)
        lo = lo * z2_lo // scale
        hi = _ceil(hi * z2_hi, scale)
        odd += 2
        # Factor out the next term and sum the geometric majorant 9/8.
        rest = _ceil(9 * hi, 4 * odd)
        if rest <= 1:
            return left, right + rest


def _log(x, scale, step):
    n, d = x.numerator, x.denominator
    k = n.bit_length() - d.bit_length()
    if k >= 0:
        d <<= k
    else:
        n <<= -k
    if n < d:
        n <<= 1
        k -= 1
    lo, hi = _log_unit(n, d, scale, step)
    if k:
        a, b = _log_unit(2, 1, scale, step)
        if k < 0:
            a, b = b, a
        lo += k * a
        hi += k * b
    return lo, hi


def _exp(x, scale, step):
    """Reduce to [0, 1/2], enclose the positive series, undo the reduction."""
    n, d = abs(x.numerator), x.denominator
    halves = 0
    while 2*n > d:
        step()
        d <<= 1
        halves += 1
    z_lo, z_hi = n * scale // d, _ceil(n * scale, d)
    left = right = lo = hi = scale
    k = 1
    while True:
        step()
        lo = lo * z_lo // (scale * k)
        hi = _ceil(hi * z_hi, scale * k)
        # All ratios after this term are at most 1/2.
        if hi <= 1:
            right += 2 * hi
            break
        left += lo
        right += hi
        k += 1
    if x < 0:
        left, right = scale * scale // right, _ceil(scale * scale, left)
    for _ in range(halves):
        step()
        left, right = left * left // scale, _ceil(right * right, scale)
    return left, right


def enclose(name, x, bits, max_bits, step, fail):
    """Absolute width <= 2^-bits or a source-local resource/domain error."""
    step()
    if bits < 0:
        fail("FUNCTION_PRECISION", "fractional bit count must be nonnegative")
    if bits + 3 > max_bits:
        fail("RESOURCE_LIMIT", "requested function enclosure exceeds the arithmetic budget")
    if name == "log_bounds":
        if x <= 0:
            fail("LOG_DOMAIN", "natural logarithm requires a strictly positive number")
        if x == 1:
            return Fraction(0), Fraction(0)
        growth = 0
    elif name == "exp_bounds":
        if not x:
            return Fraction(1), Fraction(1)
        if x <= -(bits + 2):
            # e > 2. Avoid range reduction on arbitrarily negative inputs.
            return Fraction(0), Fraction(1, 1 << (bits + 2))
        if x > max_bits:
            fail("RESOURCE_LIMIT", "exponential magnitude exceeds the arithmetic budget")
        # e < 4 gives a conservative bound for the final integral part.
        growth = 2 * max(0, _ceil(x.numerator, x.denominator))
    else:
        raise ValueError(name)

    width = bits + 2
    size = max(abs(x.numerator).bit_length(), x.denominator.bit_length())
    work = width + 12 + max(size, bits).bit_length() + growth
    while True:
        # Bound the initial division, intermediate products and final shift
        # before constructing any precision-dependent integer.
        if max(size + work + 4, 2*(work + growth + 4)) > max_bits:
            fail("RESOURCE_LIMIT", "insufficient arithmetic budget for directed function bounds")
        scale = 1 << work
        lo, hi = (_log if name == "log_bounds" else _exp)(x, scale, step)
        divisor = 1 << (work - width)
        lower, upper = lo // divisor, _ceil(hi, divisor)
        if upper - lower <= 4:
            return Fraction(lower, 1 << width), Fraction(upper, 1 << width)
        work += 16
