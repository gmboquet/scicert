"""Compare lake-at-rest snapshots against a hydrostatic cell-average benchmark."""

from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require
from .dry_bed_reference import LIMITS, MAX_CELLS, _bounds, _error, _number, _read, _square_root
from .rational import format_q


SELECTION = "scicert-w42-emerged-bump-selection/1"
CANDIDATE = "scicert-w42-emerged-bump-results/1"
REFERENCE = "scicert-w42-emerged-bump-reference/1"
COMPARISON = "scicert-w42-emerged-bump-comparison/1"
_CODE = "W42_EMERGED_BUMP"
_ZERO = (Fraction(0), Fraction(0))
_QUANTITIES = ("depth_m", "discharge_m2_s")
_METRICS = (*_QUANTITIES, "water_area_m2")
_SNAPSHOTS = ("opening", "closing")


def _wet_shoulder(left, right, half_width, shoreline, curvature, offset):
    """Integrate on the positive half of the bump, with a bounded uncertain strip."""
    inner, outer = shoreline
    end = min(right, half_width)
    if end <= max(left, inner):
        return _ZERO
    start = min(end, max(left, outer))
    integral = curvature * (end**3 - start**3) / 3 - offset * (end - start)
    strip_start = max(left, inner)
    strip_bound = (start - strip_start) * (curvature * start**2 - offset) if start > strip_start else 0
    return integral, integral + max(0, strip_bound)


def _water_section(left, right, half_width, shoreline, curvature, crest, stage):
    flat = stage * (right - left - max(0, min(right, half_width) - max(left, -half_width)))
    positive = _wet_shoulder(left, right, half_width, shoreline, curvature, crest - stage)
    negative = _wet_shoulder(-right, -left, half_width, shoreline, curvature, crest - stage)
    return tuple(flat + a + b for a, b in zip(positive, negative, strict=True))


def review_lake_at_rest(selection, *, selection_sha256, candidate=None, candidate_sha256=None):
    """Review a still-water column above a continuous compact parabolic bed."""
    code = _CODE + "_SELECTION"
    geometry = ("crest_m", "center_m", "half_width_m", "curvature_m_inv", "stage_m")
    selected = _read(selection, selection_sha256, (
        "format", *geometry, "elapsed_s", "cell_edges_m", "tolerances",
    ), code)
    require(selected["format"] == SELECTION, code)
    budget = Budget(LIMITS)
    crest, center, half_width, curvature, stage = (_number(selected[field], budget) for field in geometry)
    elapsed = _number(selected["elapsed_s"], budget)
    require(0 < stage < crest and half_width > 0 and curvature > 0
            and crest == curvature * half_width**2 and elapsed > 0, code)
    grid = selected["cell_edges_m"]
    require(type(grid) is list and 2 <= len(grid) <= MAX_CELLS + 1, _CODE + "_GRID")
    edges = [_number(value, budget) for value in grid]
    require(all(left < right for left, right in zip(edges, edges[1:]))
            and edges[0] <= center - half_width < center + half_width <= edges[-1], _CODE + "_GRID")
    require(type(selected["tolerances"]) is dict and selected["tolerances"].keys() == set(_METRICS),
            _CODE + "_TOLERANCES")
    tolerances = {role: _number(selected["tolerances"][role], budget) for role in _METRICS}
    require(all(value >= 0 for value in tolerances.values()), _CODE + "_TOLERANCES")

    shoreline = _square_root((crest - stage) / curvature)
    inner, outer = shoreline
    area = _water_section(edges[0] - center, edges[-1] - center, half_width, shoreline, curvature, crest, stage)
    cells, depths = [], []
    widths = [right - left for left, right in zip(edges, edges[1:])]
    for left, right, width in zip(edges[:-1], edges[1:], widths, strict=True):
        volume = _water_section(left - center, right - center, half_width, shoreline, curvature, crest, stage)
        depth = tuple(budget.fraction(value / width) for value in volume)
        depths.append(depth)
        cells.append({"left_m": format_q(left), "right_m": format_q(right), "reference": {
            "depth_m": _bounds(depth), "discharge_m2_s": _bounds(_ZERO),
        }})
    report = {
        "format": REFERENCE, "status": "REFERENCE_PREPARED", "selection_sha256": selection_sha256,
        "elapsed_s": format_q(elapsed), "shoreline_m": [_bounds((center - outer, center - inner)),
                                                        _bounds((center + inner, center + outer))],
        "reference_water_area_m2": _bounds(area), "cells": cells,
        "native_kernel_checked": False, "field_qualification_established": False,
    }
    if candidate is None:
        require(candidate_sha256 is None, _CODE + "_CANDIDATE_PIN")
        return report

    code = _CODE + "_CANDIDATE"
    observed = _read(candidate, candidate_sha256, ("format", "selection_sha256", "elapsed_s", "cell_edges_m", "snapshots"), code)
    require(observed["format"] == CANDIDATE and observed["selection_sha256"] == selection_sha256
            and observed["elapsed_s"] == selected["elapsed_s"] and observed["cell_edges_m"] == grid, code)
    snapshots = observed["snapshots"]
    require(type(snapshots) is dict and snapshots.keys() == set(_SNAPSHOTS), code)
    for rows in snapshots.values():
        require(type(rows) is list and len(rows) == len(cells), code)

    water_area = dict.fromkeys(_SNAPSHOTS, Fraction(0))
    statuses = set()
    for index, (cell, depth, width) in enumerate(zip(cells, depths, widths, strict=True)):
        reference = {"depth_m": depth, "discharge_m2_s": _ZERO}
        measurements = {}
        cell["comparison"] = {}
        for label in _SNAPSHOTS:
            selected_row = snapshots[label][index]
            require(type(selected_row) is dict and selected_row.keys() == set(_QUANTITIES), code)
            h, q = (_number(selected_row[role], budget) for role in _QUANTITIES)
            require(h >= 0 and (h > 0 or q == 0), code + "_DRY_STATE")
            water_area[label] = budget.fraction(water_area[label] + width * h)
            measurements[label] = (h, q)
            cell["comparison"][label] = {
                role: _error((value, value), reference[role], tolerances[role])
                for role, value in zip(_QUANTITIES, (h, q), strict=True)
            }
        drift = (later - earlier for earlier, later in zip(measurements["opening"], measurements["closing"], strict=True))
        cell["comparison"]["drift"] = {
            role: _error((value, value), _ZERO, tolerances[role]) for role, value in zip(_QUANTITIES, drift, strict=True)
        }
        statuses.update(result["status"] for comparison in cell["comparison"].values() for result in comparison.values())
    area_checks = {label: _error((value, value), area, tolerances["water_area_m2"]) for label, value in water_area.items()}
    drift = water_area["closing"] - water_area["opening"]
    area_checks["drift"] = _error((drift, drift), _ZERO, tolerances["water_area_m2"])
    statuses.update(result["status"] for result in area_checks.values())
    verdict = "OUTSIDE_TOLERANCE" if "OUTSIDE_TOLERANCE" in statuses else (
        "UNRESOLVED" if "UNRESOLVED" in statuses else "WITHIN_TOLERANCE"
    )
    return {**report, "format": COMPARISON, "status": verdict, "candidate_sha256": candidate_sha256,
            "candidate_water_area_m2": {label: format_q(value) for label, value in water_area.items()},
            "water_area_comparison": area_checks}
