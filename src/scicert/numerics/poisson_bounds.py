"""Rational Poisson count bounds for the registered E2E observation model."""

from fractions import Fraction
import math
from sys import float_info

from ..core.errors import require
from .dynamics_certificates import _exp_upper

LEGACY_COUNT_MAX = 10
SHIFTED_TAIL_THRESHOLD = 32
COUNT_MAX = 128
NOMINAL_COUNT_MAX = 1024
RATE_MAX = 6
_SHIFTED_TAIL_TERMS = 17


def _exponential_partial(rate: Fraction, stop: int) -> Fraction:
    return sum((rate ** k / math.factorial(k) for k in range(stop)), Fraction(0))


def _shifted_right_tail(rate: Fraction, count: int, exp_partial: Fraction,
                        exp_upper: Fraction) -> tuple[Fraction, Fraction]:
    term = rate ** count / math.factorial(count)
    partial = term
    stop = count + _SHIFTED_TAIL_TERMS
    for k in range(count + 1, stop):
        term *= rate / k
        partial += term
    next_term = term * rate / stop
    upper = partial + next_term / (1 - rate / (stop + 1))
    return partial / exp_upper, upper / exp_partial


def count_bounds(rate: Fraction, count: int, censor: str) -> tuple[Fraction, Fraction]:
    """Enclose exact, inclusive-left, or inclusive-right Poisson mass."""
    require(0 <= rate <= RATE_MAX and 0 <= count <= COUNT_MAX and censor in {"none", "left", "right"},
            "FOSSIL_SERIES_SCOPE")
    extended = count > LEGACY_COUNT_MAX
    degree = 64 if extended else 32
    partial = _exponential_partial(rate, degree + 1)
    upper = _exp_upper(rate, degree)

    if count > SHIFTED_TAIL_THRESHOLD:
        if censor == "right":
            return _shifted_right_tail(rate, count, partial, upper)
        if censor == "left":
            tail_lo, tail_hi = _shifted_right_tail(rate, count + 1, partial, upper)
            return 1 - tail_hi, 1 - tail_lo
    if censor == "none":
        scale = rate ** count / math.factorial(count)
    else:
        scale = _exponential_partial(rate, count + 1 if censor == "left" else count)
    if censor == "right" and extended:
        # Bound the positive exponential tail before multiplying by exp(-rate).
        return max(Fraction(0), partial - scale) / upper, max(Fraction(0), upper - scale) / partial
    if censor == "right":
        return 1 - scale / partial, 1 - scale / upper
    return scale / upper, scale / partial


def outward_count_bounds(lower: Fraction, upper: Fraction, count: int) -> tuple[Fraction, Fraction]:
    """Round a weighted count enclosure outwards at the profile's precision."""
    scale = 10**12
    if count > SHIFTED_TAIL_THRESHOLD and lower > 0:
        # A binary grid keeps products of rare count weights compact while
        # allowing roughly forty significant bits down to the resource cap.
        magnitude = lower.denominator.bit_length() - lower.numerator.bit_length()
        scale = 1 << min(1280, max(40, magnitude + 41))
    elif count > LEGACY_COUNT_MAX and lower > 0:
        # Retain twelve significant digits for small positive likelihoods
        # within the bounded 128-place grid.
        while lower * scale < 10**12 and scale < 10**128:
            scale *= 10
    return Fraction(lower * scale // 1, scale), Fraction(-((-upper * scale) // 1), scale)


def _log_sum_exp(logs: list[float]) -> float:
    peak = max(logs)
    return peak + math.log(math.fsum(math.exp(log - peak) for log in logs))


def _log_positive(value: Fraction, ordinary: float) -> float:
    if ordinary >= float_info.min:
        return math.log(ordinary)
    return math.log(value.numerator) - math.log(value.denominator)


def _nominal_count_mass(rate: Fraction, count: int, censor: str) -> tuple[float, float]:
    require(0 < rate <= float_info.max, "FOSSIL_NOMINAL_RATE_RANGE")
    require(0 <= count <= NOMINAL_COUNT_MAX, "RESOURCE_LIMIT")
    value = float(rate)
    # Preserve the existing reference arithmetic in the certified profile.
    if rate <= RATE_MAX and count <= COUNT_MAX:
        if count > LEGACY_COUNT_MAX:
            lo, hi = count_bounds(rate, count, censor)
            mass = float((lo + hi) / 2)
        else:
            def pmf(k: int) -> float:
                return math.exp(-value) * value**k / math.factorial(k)

            if censor == "none":
                mass = pmf(count)
            elif censor == "left":
                mass = math.fsum(pmf(k) for k in range(count + 1))
            else:
                mass = max(0.0, 1.0 - math.fsum(pmf(k) for k in range(count)))
        if mass >= float_info.min and (censor != "right" or count > LEGACY_COUNT_MAX or mass >= 1e-8):
            return mass, math.log(mass)

    log_rate = _log_positive(rate, value)

    def log_pmf(k: int) -> float:
        return -value + k * log_rate - math.lgamma(k + 1)

    if censor == "none":
        log_mass = log_pmf(count)
    elif censor == "left":
        log_mass = min(0.0, _log_sum_exp([log_pmf(k) for k in range(count + 1)]))
    elif count == 0:
        log_mass = 0.0
    elif count <= value:
        log_below = _log_sum_exp([log_pmf(k) for k in range(count)])
        log_mass = math.log(-math.expm1(log_below))
    else:
        # Sum a positive tail relative to its first term. The ratios decrease
        # and, beyond index 2*count, are below one half.
        term = scaled_tail = 1.0
        for k in range(count + 1, 2 * count + float_info.mant_dig + 2):
            term *= value / k
            if scaled_tail + term == scaled_tail:
                break
            scaled_tail += term
        log_mass = min(0.0, log_pmf(count) + math.log(scaled_tail))
    return math.exp(log_mass), log_mass


def nominal_weighted_count(rate: Fraction, count: int, censor: str, weight: Fraction
                           ) -> tuple[float, tuple[float, float | None]]:
    """Return the point count reference and its class-weighted mass and log mass."""
    mass, log_mass = _nominal_count_mass(rate, count, censor)
    class_probability = float(weight)
    weighted_log = log_mass + _log_positive(weight, class_probability) if weight > 0 else None
    return mass, (mass * class_probability, weighted_log)


def nominal_mixture_likelihood(terms: list[tuple[float, float | None]]) -> tuple[float, float | None]:
    """Keep a finite log for positive mass that cannot be represented as a float."""
    value = math.fsum(mass for mass, _ in terms)
    if value >= float_info.min:
        return value, math.log(value)
    logs = [log for _, log in terms if log is not None]
    if not logs:
        return 0.0, None
    log_likelihood = _log_sum_exp(logs)
    return math.exp(log_likelihood), log_likelihood
