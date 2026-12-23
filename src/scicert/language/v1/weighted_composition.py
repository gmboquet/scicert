"""Exact unnormalized marginals of nonnegative weighted compositions.

Each shape gives (a)_k / k! for an increment k. Likelihoods index the
partial sums and are in increasing order, even for the backward message.
"""
from fractions import Fraction
from math import gcd


class _UseRationals(Exception):
    """An optional common integer representation would be too large."""


def weighted_composition(runner, node, shapes, likelihoods, target):
    def need(ok, reason):
        if not ok:
            runner.error("WEIGHTED_COMPOSITION", reason, node)

    def step():
        runner.tick(node)

    def bounded(value):
        return runner.bounded(value, node)

    def integer(value):
        if value.bit_length() > runner.limits.max_bits:
            raise _UseRationals
        return value

    m = len(shapes)
    need(m >= 2 and target.denominator == 1 and 0 < target < m,
         "select an interior position between two or more gaps")
    q = int(target)
    width, remainder = divmod(len(likelihoods), m-1)
    need(width > 0 and remainder == 0, "supply equally sized nonempty interior rows")
    n = width-1
    for a in shapes:
        step()
        need(a > 0, "gap shapes must be positive")
    rows = [None]
    for i in range(m-1):
        row = likelihoods[i*width:(i+1)*width]
        neutral = True
        for v in row:
            step()
            need(v >= 0, "likelihoods must be nonnegative")
            neutral = neutral and v == 1
        rows.append(None if neutral else row)
    rows.append(None)

    def segments(first, direction):
        # Sum shapes across invisible states. Never merge the queried
        # position, even when the queried likelihood is identically one.
        out = []
        pending = Fraction(0)
        for stop in range(first+direction, q+direction, direction):
            step()
            pending = bounded(pending + shapes[min(stop, stop-direction)])
            if stop == q or rows[stop] is not None:
                out.append((pending, None if stop == q else rows[stop]))
                pending = Fraction(0)
        return out

    forward, backward = segments(0, 1), segments(m, -1)
    active = len(forward) + len(backward) - 2
    products = active * width * (width+1) // 2
    start_steps = runner.steps

    def common(values):
        scale = 1
        for v in values:
            step()
            scale = integer(scale // gcd(scale, v.denominator) * v.denominator)
        return scale

    def coefficients(a, divisor):
        # A scaled kernel stores F_j K_a(j), F_j = D^j j!, using one D
        # for both sides. In rational mode store K_a(j) directly.
        values = [1 if divisor else Fraction(1)]
        if divisor:
            numerator = integer(a.numerator * (divisor // a.denominator))
        for j in range(n):
            step()
            if divisor:
                value = integer(values[-1] * integer(numerator + j*divisor))
            else:
                value = bounded(values[-1] * (a+j) / (j+1))
            values.append(value)
        return values

    def convolve(x, kernel, divisor):
        values = []
        for j in range(width):
            if divisor:
                # F_j / (F_k F_(j-k)) is the binomial coefficient.
                choose, total = 1, 0
                for k in range(j+1):
                    step()
                    term = integer(integer(x[j-k] * kernel[k]) * choose)
                    total = integer(total + term)
                    if k < j:
                        choose = integer(choose * (j-k) // (k+1))
            else:
                total = Fraction(0)
                for k in range(j+1):
                    step()
                    total = bounded(total + bounded(x[j-k] * kernel[k]))
            values.append(total)
        return values

    def multiply(values, weights, divisor, scale):
        if weights is None:
            return scale
        if divisor:
            den = common(weights)
            scale = integer(scale * den)
        for j in range(width):
            step()
            x = weights[j]
            if divisor:
                factor = integer(x.numerator * (den // x.denominator))
                values[j] = integer(values[j] * factor)
            else:
                values[j] = bounded(values[j] * x)
        return scale

    def message(parts, reverse, divisor):
        values, scale = None, 1
        for a, row in parts:
            kernel = coefficients(a, divisor)
            # From an endpoint all mass is at zero. Its convolution
            # is exactly the gap kernel, including its zeroth element.
            values = kernel if values is None else convolve(values, kernel, divisor)
            if row is not None:
                scale = multiply(values, row[::-1] if reverse else row, divisor, scale)
        return values, scale

    def solve(divisor):
        factor = 1
        if divisor:
            for j in range(1, width):
                step()
                factor = integer(factor * j * divisor)
        left, lp = message(forward, False, divisor)
        right, rp = message(backward, True, divisor)
        lp = multiply(left, rows[q], divisor, lp)
        result = []
        if divisor:
            den = integer(factor * integer(lp * rp))
            choose = 1
        for j in range(width):
            step()
            if divisor:
                num = integer(integer(left[j] * right[n-j]) * choose)
                value = Fraction(num, den)
                if j < n:
                    choose = integer(choose * (n-j) // (j+1))
            else:
                value = left[j] * right[n-j]
            result.append(bounded(value))
        return bounded(tuple(result))

    # A neutral chain is already linear. For real convolutions, avoid
    # a large gcd per summand by lifting the entire series to integers.
    # If an optional lift exceeds the bit limit, retain all charges and
    # restart once in the ordinary reduced-fraction representation.
    divisor = 0
    fallback = False
    try:
        if active and n:
            divisor = common(a for a, _ in forward + backward)
        result = solve(divisor)
    except _UseRationals:
        divisor = 0
        fallback = True
        result = solve(divisor)
    runner.event("weighted_composition", node, gaps=m, steps_total=n, target=q, active=active,
                 products=products, representation="factorial" if divisor else "rational",
                 retried=fallback, arithmetic_steps=runner.steps-start_steps)
    return result
