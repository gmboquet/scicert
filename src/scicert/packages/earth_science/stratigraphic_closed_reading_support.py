"""Classify closed-support compatibility of a signed reading batch."""
from dataclasses import replace

from scicert.evidence import affine_worlds, continuous_history as history, forward_worlds
from scicert.numerics import affine_feasibility, calibrated_history_projection, chronology_projection, closed_intervals

FIELD = "closed_reading_support"
OPTION = "check_closed_support"
PROJECT = "project_closed_target"
COMPARE = "compare_closed_target"
TARGET = "target_attainable_bracket"
BASELINE = "baseline_target_attainable_bracket"
NARROWING = "target_narrowing"
LOWER = "attainable_lower_bound"
UPPER = "attainable_upper_bound"
LAW = "closed-triangular-support-on-shared-dated-history/v1"


def dated_priors(ref, bounds, archive, order, after_dates, budget):
    """Use all original cell inequalities, including empty and lower-dimensional cells."""
    axes = tuple(bounds)
    physical = affine_worlds._prior(ref, bounds, axes)
    priors = []
    for cell in archive["affine_cells"]:
        planes = cell["fit_rows"] + cell["withheld_rows"] if after_dates else cell["fit_rows"]
        dated = chronology_projection.lift_rows(axes, planes, order, budget)
        rows = sorted((*physical.values(), *dated.values()))
        priors.append({("domain", i): row for i, row in enumerate(rows)})
    return priors


def _bands(readings, likelihood, sensors, budget):
    observed = {name: center for name, (_, center, _) in likelihood.items() if center is not None}
    observed.update(readings)
    inner, outer = {}, {}
    for name, center in observed.items():
        response, curve = sensors[name]
        width = likelihood[name][2]
        radius = budget.fraction(response.reduction_error + response.structural_error)
        reading = budget.fraction(center - width), budget.fraction(center + width)
        possible = closed_intervals.union(calibrated_history_projection._expanded(b, radius, budget)
                                          for b in curve.preimage(reading, budget))
        lower = budget.fraction(reading[0] + curve.discrepancy)
        upper = budget.fraction(reading[1] - curve.discrepancy)
        certain = []
        if lower <= upper:
            for lo, hi in replace(curve, discrepancy=0).preimage((lower, upper), budget):
                left, right = budget.fraction(lo + radius), budget.fraction(hi - radius)
                if left <= right:
                    certain.append((left, right))
        inner[name], outer[name] = (response, certain), (response, possible)
    return inner, outer


def _exclusion(rows, channels, budget):
    prior = affine_feasibility.solve(tuple(rows.values()), 2, budget=budget)
    if "multipliers" in prior:
        return prior["multipliers"], None
    responses = {name: response for name, (response, _) in channels.items()}
    bands = {name: choices for name, (_, choices) in channels.items()}
    paths = []
    for selected, labels, cert in calibrated_history_projection.project_branches(
            rows, 2, None, responses, bands, budget):
        if "point" in cert:
            return None
        paths.append({"bands": selected, "row_labels": labels, "multipliers": cert["multipliers"]})
    return None, {"channels": {name: {"nominal_bands": band} for name, band in bands.items()},
                  "branches": [], "exclusions": paths}


def _witness(inner, priors, budget):
    for index, rows in enumerate(priors):
        witness = calibrated_history_projection.subset_witness(tuple(rows.values()), 2, inner, inner, budget)
        if witness is not None:
            return {"status": "robust-fit", "witness": {"dated_cell": index,
                    "physical_coordinates": [history._text_q(q) for q in witness[1]]}}
    return None


def _project(priors, channels, target, radius, budget):
    responses = {name: response for name, (response, _) in channels.items()}
    bands = {name: choices for name, (_, choices) in channels.items()}
    roster = {name: {"nominal_bands": choices} for name, choices in bands.items()}
    certificates, intervals = [], []
    for rows in priors:
        prior = affine_feasibility.solve(tuple(rows.values()), 2, budget=budget)
        if "multipliers" in prior:
            certificates.append((tuple(rows), prior["multipliers"], None))
            continue
        branches, exclusions = [], []
        for selected, labels, cert in calibrated_history_projection.project_branches(
                rows, 2, target, responses, bands, budget):
            path = {"bands": selected, "row_labels": labels}
            if "multipliers" in cert:
                exclusions.append({**path, "multipliers": cert["multipliers"]})
            else:
                branches.append({**path, "projection": cert})
                intervals.append(calibrated_history_projection._target_range(cert, radius, budget))
        certificates.append((tuple(rows), None, {"channels": roster, "branches": branches, "exclusions": exclusions}))
    return closed_intervals.union(intervals), certificates


def _bracket(lower, upper, budget):
    return {LOWER: forward_worlds.wire_intervals(lower, budget), UPPER: forward_worlds.wire_intervals(upper, budget),
            "exact": lower == upper}


def target_hull(worlds, budget, *, field=TARGET):
    def union(bound):
        return closed_intervals.union(band for archive in worlds.values() for outcome in archive.values()
                                      for band in closed_intervals.components(outcome[field][bound]))

    return _bracket(union(LOWER), union(UPPER), budget)


def _outside(selected, excluded, budget):
    """Return a rational point in one closed union outside the other."""
    position = 0
    for lo, hi in selected:
        budget.tick()
        while position < len(excluded) and excluded[position][1] < lo:
            position += 1
            budget.tick()
        if position == len(excluded) or lo < excluded[position][0]:
            return lo
        boundary = excluded[position][1]
        if boundary < hi:
            next_lo = excluded[position + 1][0] if position + 1 < len(excluded) else hi
            return budget.fraction(budget.fraction(boundary + min(hi, next_lo)) / 2)
    return None


def compare_brackets(before, after, budget):
    before_upper = closed_intervals.components(before[UPPER])
    if not before_upper:
        return {"status": "baseline-empty"}
    witness = _outside(closed_intervals.components(before[LOWER]), closed_intervals.components(after[UPPER]), budget)
    if witness is not None:
        return {"status": "strictly-narrowed", "excluded_target": history._text_q(witness)}
    if _outside(before_upper, closed_intervals.components(after[LOWER]), budget) is None:
        return {"status": "unchanged"}
    return {"status": "unresolved"}


def _target_bounds(priors, inner, outer, target, radius, budget):
    upper, outer_certificates = _project(priors, outer, target, radius, budget)
    lower, inner_certificates = [], None
    if radius == 0:
        lower, inner_certificates = _project(priors, inner, target, radius, budget)
    return _bracket(lower, upper, budget), (inner_certificates, outer_certificates)


def evaluate(readings, likelihood, sensors, priors, budget, *, target=None, compare_target=False):
    inner, outer = _bands(readings, likelihood, sensors, budget)
    witness = _witness(inner, priors, budget)
    if target is not None:
        radius = budget.fraction(target.reduction_error + target.structural_error)
        bracket, certificates = _target_bounds(priors, inner, outer, target, radius, budget)
        outcome = witness or {"status": "unresolved" if bracket[UPPER] else "excluded"}
        outcome[TARGET] = bracket
        proof = {"support": certificates[1] if outcome["status"] == "excluded" else None, "target": certificates}
        if compare_target:
            acquired = {name for name, _ in readings}
            fitted_inner = {name: band for name, band in inner.items() if name not in acquired}
            fitted_outer = {name: band for name, band in outer.items() if name not in acquired}
            outcome[BASELINE], proof["baseline"] = _target_bounds(
                priors, fitted_inner, fitted_outer, target, radius, budget)
        return outcome, proof
    if witness is not None:
        return witness, {"support": None}
    certificates = []
    for rows in priors:
        excluded = _exclusion(rows, outer, budget)
        if excluded is None:
            return {"status": "unresolved"}, {"support": None}
        certificates.append((tuple(rows), *excluded))
    return {"status": "excluded"}, {"support": certificates}
