import re
from decimal import Decimal
from fractions import Fraction
from ..core.errors import require

def format_q(q):
    try:
        return f"{q.numerator}/{q.denominator}"
    except ValueError:
        # Computed rationals can exceed Python's configurable decimal string limit.
        return f"{Decimal(q.numerator):f}/{Decimal(q.denominator):f}"


def rational(value, max_bits=4096):
    require(type(value) is str, "RATIONAL_TYPE")
    digits = (max_bits * 30103) // 100000 + 2
    require(len(value) <= 2 * digits + 2, "RATIONAL_LIMIT")
    require(re.fullmatch(r"(0|-?[1-9][0-9]*)/[1-9][0-9]*", value) is not None, "RATIONAL_SYNTAX")
    numerator, denominator = value.split("/")
    require(len(numerator.lstrip("-")) <= digits and len(denominator) <= digits, "RATIONAL_LIMIT")
    try:
        n, d = int(numerator), int(denominator)
    except ValueError:
        n, d = int(Decimal(numerator)), int(Decimal(denominator))
    require(max(n.bit_length(), d.bit_length()) <= max_bits, "RATIONAL_LIMIT")
    result = Fraction(n, d)
    require(result.denominator == d, "NONREDUCED_RATIONAL")
    return result


def probability(value):
    q=rational(value);require(0<=q<=1,'RISK_RANGE');return q

def interval(value):
    require(type(value) is dict and set(value)=={'lower','upper'},'INTERVAL_FIELDS')
    lo,hi=rational(value['lower']),rational(value['upper']);require(lo<=hi,'INTERVAL_ORDER');return lo,hi


def conditional_probability_band(part, other):
    """Bound x / (x + y) for nonnegative parts and a positive true denominator."""
    lo, hi = part
    lower_den, upper_den = lo + other[1], hi + other[0]
    lower = lo / lower_den if lower_den else Fraction(1 if hi else 0)
    upper = hi / upper_den if upper_den else Fraction(0 if other[1] else 1)
    return lower, upper
