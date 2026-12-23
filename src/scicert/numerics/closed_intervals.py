"""Canonical finite unions of closed intervals in one physical coordinate."""
from decimal import Decimal
from fractions import Fraction
import re

from ..core.budget import Limits
from ..core.errors import require


def endpoint(value):
    # Projected rationals can be longer than the interpreter's decimal integer conversion limit.
    require(type(value) is str and len(value) <= Limits().string_chars and
            re.fullmatch(r"(0|-?[1-9][0-9]*)/[1-9][0-9]*", value, flags=re.ASCII), "INTERVAL_ENDPOINT")
    n, d = (int(Decimal(part)) for part in value.split("/"))
    result = Fraction(n, d)
    require(result.denominator == d, "NONREDUCED_RATIONAL")
    return result


def union(intervals):
    result = []
    for lo, hi in sorted(intervals):
        require(lo <= hi, "INTERVAL_ORDER")
        if result and lo <= result[-1][1]:
            result[-1] = (result[-1][0], max(hi, result[-1][1]))
        else:
            result.append((lo, hi))
    return result


def intersection(left, right, budget):
    """Intersect normalized, ordered closed components, retaining shared endpoints."""
    i = j = 0
    output = []
    while i < len(left) and j < len(right):
        budget.tick()
        a, b = left[i]
        c, d = right[j]
        lo, hi = max(a, c), min(b, d)
        if lo <= hi:
            output.append((lo, hi))
        if b <= d:
            i += 1
        if d <= b:
            j += 1
    return output


def components(value):
    require(type(value) is list and all(type(pair) is list and len(pair) == 2 for pair in value),
            "INTERVAL_COMPONENTS")
    return union((endpoint(lo), endpoint(hi)) for lo, hi in value)
