"""Finite mixture likelihoods and paired resampling on bounded exact data."""
from fractions import Fraction
from functools import cmp_to_key
from hashlib import sha256

from .transcendental import enclose


def log_mixture(values, weights, indices, mass, bits, max_bits, tick, bounded, fail):
    """Enclose log(sum(w*exp(x))/sum(w)) over the positive support."""
    if bits < 0:
        fail("FUNCTION_PRECISION", "fractional bit count must be nonnegative")
    if bits + 3 > max_bits:
        fail("RESOURCE_LIMIT", "requested mixture enclosure exceeds the arithmetic budget")
    tick()
    if len(indices) == 1:
        return values[indices[0]], values[indices[0]]

    width = Fraction(1, 1 << bits)
    precision = bits + len(indices).bit_length() + 5
    while True:
        pairs = []
        for i in indices:
            tick()
            # Incorporate the weight *before* shifting. The largest log
            # likelihood need not be the largest term if a weight is tiny.
            a, b = enclose("log_bounds", weights[i], precision, max_bits, tick, fail)
            pairs.append((bounded(values[i]+a), bounded(values[i]+b)))
        shift = max(right for _, right in pairs)
        left_sum = right_sum = Fraction(0)
        for a, b in pairs:
            tick()
            lower = enclose("exp_bounds", bounded(a-shift), precision, max_bits, tick, fail)[0]
            upper = enclose("exp_bounds", bounded(b-shift), precision, max_bits, tick, fail)[1]
            left_sum = bounded(left_sum+lower)
            right_sum = bounded(right_sum+upper)
        # The maximal summand has lower bound near one, even when all
        # original likelihoods would underflow on the probability scale.
        a = enclose("log_bounds", left_sum, precision, max_bits, tick, fail)[0]
        b = enclose("log_bounds", right_sum, precision, max_bits, tick, fail)[1]
        u, v = enclose("log_bounds", mass, precision, max_bits, tick, fail)
        lo = bounded(bounded(shift+a)-v)
        hi = bounded(bounded(shift+b)-u)
        if bounded(hi-lo) <= width:
            return lo, hi
        precision += 8


def _indices(seed, n, tick):
    """Reproducible uniform indices from big-endian words with rejection."""
    prefix = b"SciCert/paired-bootstrap/1\0" + seed.to_bytes(8, "big")
    cutoff = (1 << 64) - (1 << 64) % n
    counter = 0
    while True:
        block = sha256(prefix + counter.to_bytes(8, "big")).digest()
        counter += 1
        for k in range(0, 32, 8):
            tick()
            word = int.from_bytes(block[k:k+8], "big")
            if word < cutoff:
                yield word % n


def bootstrap_means(left, right, draws, tail, seed, max_elements, tick, bounded, fail):
    """One pair of endpoints per independent unit, same resampling for both."""
    n = len(left)
    if not n or len(right) != n:
        fail("SHAPE_MISMATCH", "expected two nonempty endpoint arrays with equal length")
    if not 0 <= seed < 1 << 64:
        fail("INVALID_SEED", "bootstrap seed must be an unsigned 64-bit integer")
    if draws < 2 or 2*draws > max_elements:
        fail("RESOURCE_LIMIT", "bootstrap needs two or more draws within the element budget")
    if not 0 <= tail < Fraction(1, 2):
        fail("INVALID_PROBABILITY", "each bootstrap tail must lie in [0,1/2)")
    for a, b in zip(left, right):
        tick()
        if a > b:
            fail("INVALID_INTERVAL", "a paired unit has reversed endpoints")

    order = _indices(seed, n, tick)
    lower, upper = [], []
    for _ in range(draws):
        a = b = Fraction(0)
        for _ in range(n):
            i = next(order)
            a = bounded(a + left[i])
            b = bounded(b + right[i])
        lower.append(bounded(a/n))
        upper.append(bounded(b/n))

    def compare(a, b):
        tick()
        return (a > b) - (a < b)

    lower.sort(key=cmp_to_key(compare))
    upper.sort(key=cmp_to_key(compare))
    rank = int(bounded(tail*(draws-1)))
    return lower[rank], upper[-1-rank], rank
