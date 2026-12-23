"""Integrate the frictionless Ritter reference on a selected finite-volume grid."""

from fractions import Fraction
from math import isqrt

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from .rational import format_q, rational


SELECTION = "scicert-w42-dry-bed-reference-selection/1"
CANDIDATE = "scicert-w42-dry-bed-cell-results/1"
REFERENCE = "scicert-w42-dry-bed-reference/1"
COMPARISON = "scicert-w42-dry-bed-comparison/1"
LIMITS = Limits(bytes=4 * 1024 * 1024, depth=12, nodes=131_072, input_integer_bits=128)
MAX_CELLS = 2048
_CODE = "W42_DRY_BED_REFERENCE"
_QUANTITIES = ("depth_m", "discharge_m2_s")
_TOLERANCES = (*_QUANTITIES, "front_m", "water_area_m2")


def _read(raw, pin, keys, code):
    require(type(raw) is bytes and 0 < len(raw) <= LIMITS.bytes and raw_digest(raw) == pin, code + "_PIN")
    result = decode(raw, LIMITS)
    require(type(result) is dict and result.keys() == set(keys) and raw == canonical(result, LIMITS), code)
    return result


def _number(text, budget):
    return budget.fraction(rational(text, LIMITS.input_integer_bits))


def _square_root(value):
    numerator, denominator = value.numerator, value.denominator
    num_root, den_root = isqrt(numerator), isqrt(denominator)
    if num_root**2 == numerator and den_root**2 == denominator:
        exact = Fraction(num_root, den_root)
        return exact, exact
    radix = 2**80
    lower = isqrt(numerator * radix**2 // denominator)
    return Fraction(lower, radix), Fraction(lower + 1, radix)


def _integrate(left, right, c, g):
    """Integrate h and hu in similarity coordinates for one rational wave speed."""
    plateau = max(Fraction(0), min(right, -c) - left) * c**2 / g
    start, end = max(left, -c), min(right, 2 * c)
    if end <= start:
        return plateau, Fraction(0)
    width = end - start
    second, third, fourth = (end**n - start**n for n in (2, 3, 4))
    depth = (4 * c**2 * width - 2 * c * second + third / 3) / (9 * g)
    discharge = 2 * (4 * c**3 * width - c * third + fourth / 4) / (27 * g)
    return plateau + depth, discharge


def _bounds(interval):
    return [format_q(value) for value in interval]


def _error(actual, target, tolerance):
    low, high = actual[0] - target[1], actual[1] - target[0]
    lower, upper = max(Fraction(0), low, -high), max(abs(low), abs(high))
    if upper <= tolerance:
        status = "WITHIN_TOLERANCE"
    elif lower > tolerance:
        status = "OUTSIDE_TOLERANCE"
    else:
        status = "UNRESOLVED"
    return {"absolute_error_interval": _bounds((lower, upper)), "tolerance": format_q(tolerance), "status": status}


def review_dry_bed(selection, *, selection_sha256, candidate=None, candidate_sha256=None):
    """Bound analytic cell averages and compare a separately selected numerical output."""
    code = _CODE + "_SELECTION"
    selected = _read(selection, selection_sha256, (
        "format", "gravity_m_s2", "upstream_depth_m", "dam_x_m", "elapsed_s", "cell_edges_m", "tolerances",
    ), code)
    require(selected["format"] == SELECTION, code)
    budget = Budget(LIMITS)
    g, depth, origin, elapsed = (_number(selected[name], budget) for name in (
        "gravity_m_s2", "upstream_depth_m", "dam_x_m", "elapsed_s",
    ))
    require(g > 0 and depth > 0 and elapsed > 0, code)
    grid = selected["cell_edges_m"]
    require(type(grid) is list and 2 <= len(grid) <= MAX_CELLS + 1, _CODE + "_GRID")
    edges = [_number(value, budget) for value in grid]
    require(all(left < right for left, right in zip(edges, edges[1:])), _CODE + "_GRID")
    require(type(selected["tolerances"]) is dict and selected["tolerances"].keys() == set(_TOLERANCES),
            _CODE + "_TOLERANCES")
    tolerances = {role: _number(value, budget) for role, value in selected["tolerances"].items()}
    require(all(value >= 0 for value in tolerances.values()), _CODE + "_TOLERANCES")
    speeds = _square_root(g * depth)
    rear = origin - elapsed * speeds[1], origin - elapsed * speeds[0]
    front = tuple(origin + 2 * elapsed * speed for speed in speeds)
    require(edges[0] <= rear[0] < front[1] <= edges[-1], _CODE + "_BOUNDARIES")
    opening_water_area = budget.fraction((origin - edges[0]) * depth)

    cells, reference_values = [], []
    for left, right in zip(edges, edges[1:]):
        if right <= rear[0]:
            reference = {"depth_m": (depth, depth), "discharge_m2_s": (Fraction(0), Fraction(0))}
        else:
            similarity = (left - origin) / elapsed, (right - origin) / elapsed
            width = similarity[1] - similarity[0]
            integrals = [_integrate(*similarity, speed, g) for speed in speeds]
            # h and hu are nondecreasing in c at fixed x and continuous
            # across each moving interface, so the speed endpoints bound both integrals.
            reference = {role: tuple(budget.fraction(value / width) for value in values)
                         for role, values in zip(_QUANTITIES, zip(*integrals, strict=True), strict=True)}
        reference_values.append(reference)
        cells.append({"left_m": format_q(left), "right_m": format_q(right),
                      "reference": {role: _bounds(interval) for role, interval in reference.items()}})
    report = {
        "format": REFERENCE, "selection_sha256": selection_sha256, "status": "REFERENCE_PREPARED",
        "rear_m": _bounds(rear), "front_m": _bounds(front), "reference_water_area_m2": format_q(opening_water_area),
        "cells": cells, "native_kernel_checked": False, "field_qualification_established": False,
    }
    if candidate is None:
        require(candidate_sha256 is None, _CODE + "_CANDIDATE_PIN")
        return report

    code = _CODE + "_CANDIDATE"
    claimed = _read(candidate, candidate_sha256, ("format", "selection_sha256", "cell_edges_m", "cells"), code)
    require(claimed["format"] == CANDIDATE and claimed["selection_sha256"] == selection_sha256
            and claimed["cell_edges_m"] == grid and type(claimed["cells"]) is list
            and len(claimed["cells"]) == len(cells), code)
    water_area, last_wet = Fraction(0), None
    comparisons = []
    for index, (submitted, expected, row) in enumerate(zip(claimed["cells"], reference_values, cells, strict=True)):
        require(type(submitted) is dict and submitted.keys() == set(_QUANTITIES), code)
        values = {role: _number(submitted[role], budget) for role in _QUANTITIES}
        h = values["depth_m"]
        require(h >= 0 and (h > 0 or values["discharge_m2_s"] == 0), code + "_DRY_STATE")
        water_area = budget.fraction(water_area + (edges[index + 1] - edges[index]) * h)
        if h > 0:
            last_wet = index
        row["candidate"] = submitted
        row["comparison"] = {role: _error((value, value), expected[role], tolerances[role])
                             for role, value in values.items()}
        comparisons.extend(row["comparison"].values())
    candidate_front = None if last_wet is None else (edges[last_wet], edges[last_wet + 1])
    outcomes = {
        "water_area_m2": _error((water_area, water_area), (opening_water_area, opening_water_area), tolerances["water_area_m2"]),
        "front_m": {"status": "OUTSIDE_TOLERANCE", "reason": "NO_WET_CELL"} if candidate_front is None
        else _error(candidate_front, front, tolerances["front_m"]),
    }
    comparisons.extend(outcomes.values())
    statuses = {row["status"] for row in comparisons}
    verdict = "OUTSIDE_TOLERANCE" if "OUTSIDE_TOLERANCE" in statuses else (
        "UNRESOLVED" if "UNRESOLVED" in statuses else "WITHIN_TOLERANCE"
    )
    return {**report, "format": COMPARISON, "status": verdict, "candidate_sha256": candidate_sha256,
            "candidate_front_cell_m": None if candidate_front is None else _bounds(candidate_front),
            "candidate_water_area_m2": format_q(water_area), "comparisons": outcomes}
