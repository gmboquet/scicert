"""Allocate an absolute error bound and check the full requirement tree."""
from fractions import Fraction
import re


_MAX_DEPTH = 6
_MAX_PARTS = 256
_MAX_BITS = 4096
_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]{0,63}")


def _bounded(value):
    if type(value) is not Fraction or value < 0:
        raise ValueError("Expected a nonnegative exact fraction")
    if max(value.numerator.bit_length(), value.denominator.bit_length()) > _MAX_BITS:
        raise ValueError("Error allocation exceeds the arithmetic limit")
    return value


def allocate(goal: Fraction, parts: dict[str, Fraction | dict], actual: dict[str, Fraction]) -> list[dict]:
    """Split a common-unit goal by positive leaf weights, in source order.

    Each leaf needs an absolute error bound in the same units as the goal.
    The triangle inequality allows summing these without independence. A
    parent can meet its aggregate limit even if a child exceeds its share.
    In that case the parent is within its limit but its subtree is unsatisfied.
    """
    _bounded(goal)
    if type(parts) is not dict or type(actual) is not dict or len(actual) > _MAX_PARTS:
        raise ValueError("Expected bounded records of requirements and actual errors")
    if any(type(k) is not str or not _NAME.fullmatch(k) for k in actual):
        raise ValueError("Invalid absolute error name")

    weights = {}
    leaves = set()

    def weigh(name, part, depth):
        if type(name) is not str or not _NAME.fullmatch(name):
            raise ValueError("Invalid requirement name")
        if name in weights:
            raise ValueError(f"Duplicate or reserved requirement name: {name}")
        if depth > _MAX_DEPTH or len(weights) > _MAX_PARTS:
            raise ValueError("Requirement tree exceeds the depth or size limit")
        if type(part) is dict:
            if not part or len(part) > _MAX_PARTS:
                raise ValueError("Expected a nonempty bounded requirement group")
            weights[name] = Fraction(0)
            for child, value in part.items():
                weight = weigh(child, value, depth + 1)
                weights[name] = _bounded(weights[name] + weight)
        else:
            if not _bounded(part):
                raise ValueError("Requirement weights must be positive")
            leaves.add(name)
            weights[name] = part
        return weights[name]

    total = weigh("goal", parts, 0)
    if actual.keys() != leaves:
        raise ValueError("Supply the absolute error for every leaf and no other entries")

    rows = []

    def check(name, parent, part):
        children = list(part) if type(part) is dict else []
        limit = _bounded(goal * (weights[name] / total))
        row = dict(name=name, parent=parent, limit=limit, children=children)
        rows.append(row)
        if children:
            error = Fraction(0)
            satisfied = True
            for child in children:
                result = check(child, name, part[child])
                error = _bounded(error + result["actual"])
                satisfied = satisfied and result["satisfied"]
        else:
            error = _bounded(actual[name])
            satisfied = True
        within = error <= limit
        row.update(actual=error, within=within, satisfied=within and satisfied)
        return row

    check("goal", None, parts)
    return rows
