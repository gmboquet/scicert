"""Exact spatial crossing and tail-to-support bounds for nonnegative line density."""

from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require
from .monotone_bracket import decreasing_zero

ZERO = Fraction(0)
Interval = tuple[Fraction, Fraction]
ENCLOSED = "ENCLOSED"
OPEN_SCOPE = "OPEN_TAIL_SCOPE"
OPEN_THRESHOLD = "OPEN_TAIL_THRESHOLD"


@dataclass(frozen=True)
class TailFront:
    status: str
    location: Fraction
    location_interval: Interval | None = None
    distance_power_interval: Interval | None = None


@dataclass(frozen=True)
class TailError:
    interval: Interval
    chord_remainder_upper: Fraction


def _exact(value, work):
    require(type(value) in (int, Fraction), "TAIL_FRONT_RATIONAL")
    return work.fraction(Fraction(value))


def _cells(cells, work):
    require(type(cells) in (tuple, list) and 0 < len(cells) <= work.limits.objects,
            "TAIL_FRONT_CELLS")
    read = []
    length = ZERO
    for cell in cells:
        require(type(cell) in (tuple, list) and len(cell) == 2, "TAIL_FRONT_CELL")
        width, density = (_exact(value, work) for value in cell)
        require(width > 0 and density >= 0, "TAIL_FRONT_CELL_DOMAIN")
        length = work.fraction(length + width)
        read.append((width, density))
    return tuple(read), length


def _crossing(cells, length, threshold, work):
    end, tail = length, ZERO
    for width, density in reversed(cells):
        left_tail = work.fraction(tail + work.fraction(width * density))
        if left_tail > threshold:
            return work.fraction(end - work.fraction((threshold - tail) / density))
        end, tail = work.fraction(end - width), left_tail
    return ZERO


def piecewise_tail_crossing(cells, threshold, *, budget=None):
    """Return the first location whose computed tail is at most threshold.

    The support starts at zero. Each (length, line density) supplies a
    constant nonnegative density on its cell. Zero threshold selects the
    end of positive support, including the all-zero profile convention.
    """
    work = budget or Budget()
    threshold = _exact(threshold, work)
    require(threshold >= 0, "TAIL_FRONT_NEGATIVE_THRESHOLD")
    data, length = _cells(cells, work)
    return _crossing(data, length, threshold, work)


def tail_crossing_enclosure(cells, threshold, signed_error, *, budget=None) -> Interval:
    """Invert a uniform signed target-minus-baseline suffix inventory error.

    Both tails are on the same closed support and vanish at its right
    endpoint. The target is continuous and nonincreasing. Crossing means
    the first cut whose tail is at most the nonnegative threshold. When a
    shifted upper threshold is below zero the domain end supplies its bound,
    including if the baseline has a zero plateau before it.
    """
    work = budget if budget is not None else Budget()
    threshold = _exact(threshold, work)
    require(threshold >= 0, "TAIL_FRONT_NEGATIVE_THRESHOLD")
    require(type(signed_error) is tuple and len(signed_error) == 2,
            "TAIL_CROSSING_ERROR_INTERVAL", "Expected a closed signed error interval")
    lower, upper = (_exact(value, work) for value in signed_error)
    require(lower <= 0 <= upper, "TAIL_CROSSING_ERROR_INTERVAL",
            "The uniform error must include zero at the common right endpoint")
    data, length = _cells(cells, work)
    left_level = work.fraction(threshold - lower)
    right_level = work.fraction(threshold - upper)
    left = _crossing(data, length, left_level, work)
    right = length if right_level < 0 else _crossing(data, length, right_level, work)
    return left, right


def convex_tail_error(cells, reference_edge_tails, curvature_caps, *, budget=None):
    """Bound the signed computed-minus-reference tail uniformly over the cells.

    Reference edge tails are exact values at the cell edges. Each additional
    input cap M warrants convexity and an upper bound M on the reference
    tail's second derivative on its cell, including a weak derivative
    bound. Then its secant overestimates the reference by at most M dx²/8.
    This function computes the consequence of those reference assumptions.
    """
    work = budget or Budget()
    data, _ = _cells(cells, work)
    count = len(data)
    require(type(reference_edge_tails) in (list, tuple) and len(reference_edge_tails) == count + 1
            and type(curvature_caps) in (list, tuple) and len(curvature_caps) == count,
            "TAIL_ERROR_EDGE_ROSTER")
    reference = tuple(_exact(x, work) for x in reference_edge_tails)
    curvature = tuple(_exact(x, work) for x in curvature_caps)
    require(reference[-1] >= 0 and all(a >= b for a, b in zip(reference[:-1], reference[1:], strict=True))
            and all(cap >= 0 for cap in curvature), "TAIL_ERROR_REFERENCE_DOMAIN")
    tail = ZERO
    right_error = -reference[-1]
    lo, hi, chord = right_error, right_error, ZERO
    for i in reversed(range(count)):
        width, density = data[i]
        tail = work.fraction(tail + work.fraction(width * density))
        left_error = work.fraction(tail - reference[i])
        remainder = work.fraction(curvature[i] * work.fraction(width ** 2) / 8)
        lo = min(lo, left_error)
        hi = max(hi, work.fraction(max(left_error, right_error) + remainder))
        chord = max(chord, remainder)
        right_error = left_error
    return TailError((lo, hi), chord)


def _distance_bracket(bound, power, radius, tolerance, work):
    def residual(distance):
        value = work.fraction(bound - work.fraction(distance ** power))
        return value, value

    root = decreasing_zero(residual, (ZERO, radius), tolerance, budget=work)
    require(root.status == ENCLOSED, "TAIL_FRONT_DISTANCE_BRACKET")
    return root.interval


def tail_front(cells, *, reference_front, radius, power, lower_coefficient,
               upper_coefficient, error, threshold, tolerance, budget=None):
    """Enclose the computed threshold crossing using independent tail bounds.

    The reference tail is zero at and beyond reference_front. For distances
    d from zero to radius inside the front it lies between
    lower_coefficient*d**power and upper_coefficient*d**power. The signed
    interval error uniformly bounds the computed tail minus the reference
    tail. A depth L1 error epsilon gives error=(-epsilon, epsilon).
    Bounds are conditional on these reference and discrepancy premises.
    """
    work = budget or Budget()
    data, length = _cells(cells, work)
    front, radius, lower, upper, threshold, tolerance = (
        _exact(value, work) for value in
        (reference_front, radius, lower_coefficient, upper_coefficient, threshold, tolerance))
    require(type(power) is int and 1 <= power <= 64 and radius > 0 and 0 < lower <= upper
            and threshold >= 0 and tolerance > 0, "TAIL_FRONT_REFERENCE_DOMAIN")
    require(type(error) in (tuple, list) and len(error) == 2, "TAIL_FRONT_ERROR_INTERVAL")
    error_lo, error_hi = (_exact(value, work) for value in error)
    require(error_lo <= error_hi, "TAIL_FRONT_ERROR_INTERVAL")

    location = _crossing(data, length, threshold, work)
    if front < radius or front > length:
        return TailFront(OPEN_SCOPE, location)
    if error_lo == error_hi == threshold == 0:
        require(location == front, "TAIL_FRONT_REFERENCE_CONTRADICTION")
        return TailFront(ENCLOSED, location, (front, front), (ZERO, ZERO))

    tail_lo = work.fraction(threshold - error_hi)
    tail_hi = work.fraction(threshold - error_lo)
    if threshold == 0 or tail_lo <= 0 or tail_hi >= work.fraction(lower * work.fraction(radius ** power)):
        return TailFront(OPEN_THRESHOLD, location)
    low_power, high_power = work.fraction(tail_lo / upper), work.fraction(tail_hi / lower)
    distance = work.fraction(front - location)
    require(0 < distance < radius and low_power <= work.fraction(distance ** power) <= high_power,
            "TAIL_FRONT_REFERENCE_CONTRADICTION")
    if low_power == high_power:
        # The exact computed crossing supplies the only possible root.
        return TailFront(ENCLOSED, location, (location, location), (low_power, high_power))
    low_distance = _distance_bracket(low_power, power, radius, tolerance, work)[0]
    high_distance = _distance_bracket(high_power, power, radius, tolerance, work)[1]
    enclosure = work.fraction(front - high_distance), work.fraction(front - low_distance)
    require(enclosure[0] <= location <= enclosure[1], "TAIL_FRONT_DISTANCE_BRACKET")
    return TailFront(ENCLOSED, location, enclosure, (low_power, high_power))
