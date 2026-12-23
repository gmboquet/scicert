"""Exact interval enclosures constrained by a shared sum."""

from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require


def _band(bounds, budget):
    require(len(bounds) == 2 and all(type(value) in (int, Fraction) for value in bounds),
            "NONEXACT_SPLIT_BAND")
    lo, hi = (budget.fraction(Fraction(value)) for value in bounds)
    require(0 <= lo <= hi, "INVALID_SPLIT_BAND")
    return lo, hi


def split_amount_boxes(first, second, total, *, slices, budget=None):
    """Cover two shares constrained by their individual and summed bands.

    Slice the feasible first coordinate into closed intervals. Over each
    interval, the extreme feasible second coordinates occur at its endpoints
    because both bounds on the second coordinate are nonincreasing in the
    first. A box retains the sliced dependence without requiring a solver to
    evaluate the shared sum itself.
    """
    budget = budget or Budget()
    require(type(slices) is int and 1 <= slices <= budget.limits.objects, "INVALID_SPLIT_SLICE_COUNT")
    a, b = _band(first, budget)
    c, d = _band(second, budget)
    lo, hi = _band(total, budget)
    a, b = max(a, budget.fraction(lo - d)), min(b, budget.fraction(hi - c))
    require(a <= b, "EMPTY_CONSTRAINED_SPLIT")
    count = 1 if a == b else slices
    width = budget.fraction((b - a) / count)
    result = []
    for index in range(count):
        left = budget.fraction(a + index * width)
        right = budget.fraction(left + width)
        lower = max(c, budget.fraction(lo - right))
        upper = min(d, budget.fraction(hi - left))
        result.append(((left, right), (lower, upper)))
    return tuple(result)


def sum_constrained_bands(parts, total, *, budget=None):
    """Return the exact coordinate projections of a finite interval box and sum band.

    Each part and the total may be signed. Feasible coordinates retain a
    shared sum, so the product of the returned bands is only an enclosure.
    Return None if the component and total ranges cannot meet.
    """
    budget = budget or Budget()
    require(type(parts) in (list, tuple) and 1 <= len(parts) <= budget.limits.objects,
            "INVALID_SUM_BAND_ROSTER")

    def band(bounds):
        require(type(bounds) in (tuple, list) and len(bounds) == 2
                and all(type(value) in (int, Fraction) for value in bounds), "NONEXACT_SUM_BAND")
        lo, hi = (budget.fraction(Fraction(value)) for value in bounds)
        require(lo <= hi, "INVALID_SUM_BAND")
        return lo, hi

    terms = tuple(map(band, parts))
    total_lo, total_hi = band(total)
    sum_lo, sum_hi = Fraction(0), Fraction(0)
    for lo, hi in terms:
        sum_lo = budget.fraction(sum_lo + lo)
        sum_hi = budget.fraction(sum_hi + hi)
    if total_hi < sum_lo or sum_hi < total_lo:
        return None

    projections = []
    for lo, hi in terms:
        other_lo = budget.fraction(sum_lo - lo)
        other_hi = budget.fraction(sum_hi - hi)
        projections.append((
            max(lo, budget.fraction(total_lo - other_hi)),
            min(hi, budget.fraction(total_hi - other_lo)),
        ))
    return tuple(projections)


def _linear_value(value, budget):
    require(type(value) in (int, Fraction), "LINEAR_BALANCE_NONEXACT")
    return budget.fraction(Fraction(value))


def _linear_band(value, budget):
    require(type(value) in (list, tuple) and len(value) == 2, "LINEAR_BALANCE_BAND")
    lo, hi = (_linear_value(endpoint, budget) for endpoint in value)
    require(lo <= hi, "LINEAR_BALANCE_BAND")
    return lo, hi


def _max_weighted_sum(terms, lower_sum, target, sense, budget):
    """Allocate the admissible increase in sum in decreasing objective slope."""
    floor, ceiling = (budget.fraction(endpoint - lower_sum) for endpoint in target)
    value = Fraction(0)
    changes = []
    budget.tick(len(terms) * max(1, len(terms).bit_length()))
    for lo, hi, weight in terms:
        slope = weight * sense
        value = budget.fraction(value + budget.fraction(lo * slope))
        changes.append((slope, budget.fraction(hi - lo)))
    for slope, capacity in sorted(changes, key=lambda item: item[0], reverse=True):
        limit = ceiling if slope > 0 else floor
        accepted = min(capacity, limit)
        floor = max(Fraction(0), budget.fraction(floor - accepted))
        ceiling = budget.fraction(ceiling - accepted)
        value = budget.fraction(value + budget.fraction(slope * accepted))
    return value


def linear_balance_projection(parts, balance_weights, total, observable_weights, *, budget=None):
    """Project an exact linear observable through a box and one linear band.

    The parts and both weight vectors use the same order. Inputs may be signed
    and use exact rational numbers. An empty feasible intersection returns
    None. Extrema refer to the declared box and shared balance alone.
    """
    budget = budget or Budget()
    require(all(type(values) in (list, tuple) for values in (parts, balance_weights, observable_weights))
            and 0 < len(parts) == len(balance_weights) == len(observable_weights), "LINEAR_BALANCE_ROSTER")
    require(3 * len(parts) + 1 <= budget.limits.objects, "RESOURCE_LIMIT", "Linear balance has too many operands")
    difference_terms = []
    free_lower = free_upper = sum_lower = sum_upper = Fraction(0)
    for band, coefficient, observable in zip(parts, balance_weights, observable_weights, strict=True):
        left, right = _linear_band(band, budget)
        factor, weight = (_linear_value(value, budget) for value in (coefficient, observable))
        if factor:
            lo, hi = sorted((budget.fraction(factor * left), budget.fraction(factor * right)))
            difference_terms.append((lo, hi, budget.fraction(weight / factor)))
            sum_lower, sum_upper = budget.fraction(sum_lower + lo), budget.fraction(sum_upper + hi)
        else:
            lo, hi = sorted((budget.fraction(weight * left), budget.fraction(weight * right)))
            free_lower, free_upper = budget.fraction(free_lower + lo), budget.fraction(free_upper + hi)
    allowed_low, allowed_high = _linear_band(total, budget)
    target = max(sum_lower, allowed_low), min(sum_upper, allowed_high)
    if target[1] < target[0]:
        return None
    negative = _max_weighted_sum(difference_terms, sum_lower, target, -1, budget)
    positive = _max_weighted_sum(difference_terms, sum_lower, target, 1, budget)
    return budget.fraction(free_lower - negative), budget.fraction(free_upper + positive)
