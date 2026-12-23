"""Witness attainable target values and individual readings on shared coupled histories."""
from ..core.codec import canonical
from ..core.errors import require
from ..numerics import affine_projection
from ..numerics.calibrated_history_projection import band_rows, project_branches
from ..numerics.closed_intervals import components, endpoint, union
from . import affine_worlds, forward_worlds
from .coupled_history_conflicts import ConflictProjections, _prior_point


def safe_bands(preimage, response, budget):
    # Structural discrepancy can be chosen after the true trajectory value is
    # fixed. The entire unknown reduction error must fit in this widened union.
    structural, reduction = response.structural_error, response.reduction_error
    widened = union((budget.fraction(lo - structural), budget.fraction(hi + structural))
                    for lo, hi in preimage)
    safe = []
    for left, right in widened:
        lo, hi = budget.fraction(left + reduction), budget.fraction(right - reduction)
        if lo <= hi:
            safe.append((lo, hi))
    return safe


def _individual(bands, projection, axes, budget):
    lower, upper = projection["lower"], projection["upper"]
    for index, (left, right) in enumerate(bands):
        budget.tick()
        if upper[0] < left:
            break
        if right >= lower[0]:
            value = max(lower[0], left)
            point = _prior_point(value, lower, upper, budget)
            return {"band_index": index, "point": forward_worlds._point(axes, point, budget),
                    "nominal_input": affine_worlds._wire_fraction(value, budget)}
    return None


def _reproject(prior, axes, target, responses, bands, previous, budget):
    old, attainment = previous
    constant = not any(target.coefficients)
    translated = target.coefficients == old.coefficients
    shift = budget.fraction(target.constant - old.constant) if translated and not constant else None
    # Match the original solver's row order even when reading the selection from a sorted wire document.
    names = sorted(responses, key=lambda name: (len(bands[name]), name))
    for branch in attainment["attained_branches"]:
        budget.tick(1 + len(axes))
        selected = branch["bands"]
        if constant or translated:
            extrema = {}
            for i, side in enumerate(("lower", "upper")):
                point = tuple(endpoint(branch[side + "_point"][axis]) for axis in axes)
                value = target.constant if constant else budget.fraction(endpoint(branch["nominal_target_range"][i]) + shift)
                extrema[side] = value, point
        else:
            rows = list(prior.values())
            for name in names:
                lo, hi = bands[name][selected[name]]
                rows.extend(band_rows(responses[name], lo, hi, budget))
            extrema = affine_projection.project(tuple(rows), len(axes), target.constant, target.coefficients, budget=budget)
        yield selected, extrema


def _branches(prior, axes, target, responses, bands, projection, budget, previous):
    if all(bands[name] == projection["channels"][name]["nominal_bands"] for name in bands):
        for branch in projection["branches"]:
            yield branch["bands"], branch["projection"]
    elif previous is not None:
        yield from _reproject(prior, axes, target, responses, bands, previous, budget)
    else:
        for selected, _, certificate in project_branches(prior, len(axes), target, responses, bands, budget):
            if "lower" in certificate:
                yield selected, certificate


def _target_branch(selected, certificate, axes, shrink, budget):
    low, low_point = certificate["lower"][:2]
    high, high_point = certificate["upper"][:2]
    left, right = budget.fraction(low + shrink), budget.fraction(high - shrink)
    interval = (left, right) if left <= right else None
    branch = {"bands": selected, "lower_point": forward_worlds._point(axes, low_point, budget),
              "upper_point": forward_worlds._point(axes, high_point, budget),
              "nominal_target_range": [affine_worlds._wire_fraction(q, budget) for q in (low, high)],
              "attained_target_interval": [affine_worlds._wire_fraction(q, budget) for q in interval] if interval else None}
    return branch, interval


def compute(prior, axes, target, channels, projection, budget, *, previous=None):
    """Return sufficient joint branches and original-prior witnesses, in canonical wire coordinates.

    A second objective on the same study can supply its first (target, attainment) pair.
    Every feasible sufficient-band selection is recorded, even when the first objective's
    guaranteed interval was empty. Only the target response may change between the two calls.
    """
    responses = {name: response for name, (response, _) in channels.items()}
    individuals = {} if previous is None else previous[1]["individual_witnesses"]
    safe = {}
    for name, response in sorted(responses.items()):
        budget.tick()
        projected = projection["channels"][name]
        safe[name] = safe_bands(projected["preimage"], response, budget)
        if previous is None:
            individuals[name] = _individual(safe[name], projected["prior_projection"], axes, budget)

    # At either endpoint the target's structural allowance can extend the
    # guaranteed range. The solver and shared-age reduction consume that margin.
    shrink = budget.fraction(target.reduction_error - target.structural_error)
    prior_branch, _ = _target_branch({}, projection["prior_projection"], axes, shrink, budget)
    branches, intervals = [], []
    report = {"prior_branch": prior_branch, "attained_branches": branches,
              "attainable_lower_bound": [], "individual_witnesses": individuals}
    if not projection["branches"] or any(w is None for w in individuals.values()):
        return report

    stored_bytes = 0
    for selected, certificate in _branches(prior, axes, target, responses, safe, projection, budget, previous):
        budget.tick()
        branch, interval = _target_branch(selected, certificate, axes, shrink, budget)
        if interval is not None:
            intervals.append(interval)
        stored_bytes += len(canonical(branch, budget.limits))
        require(stored_bytes <= budget.limits.bytes, "BYTE_LIMIT", "Coupled history attainment witnesses")
        branches.append(branch)
    report["attainable_lower_bound"] = forward_worlds.wire_intervals(union(intervals), budget)
    return report


class AttainmentProjections(ConflictProjections):
    """Collect one set of physical witnesses for each distinct dynamics original."""

    def __init__(self, axes, zero_defect, budget, raw_projections):
        super().__init__(axes, zero_defect, budget, raw_projections)
        self.attainment = {}

    def __setitem__(self, pin, material):
        super().__setitem__(pin, material)
        prior, target, channels, projection, _, _ = material
        report = compute(prior, self.axes, target, channels, projection, self.budget)
        if report["attained_branches"]:
            status = "attained"
        elif projection["conditioned_intervals"]:
            status = "unresolved"
        elif all(w is not None for w in report["individual_witnesses"].values()):
            status = "individually-attainable-jointly-incompatible"
        else:
            status = "excluded"
        self.attainment[pin] = {**report, "physical_fit_status": status}

    def publish(self, finding):
        by_world = {name: self.attainment[row["dynamics"]] for name, row in finding["worlds"].items()}
        lower = forward_worlds.wire_intervals(union(
            pair for row in self.attainment.values() for pair in components(row["attainable_lower_bound"])
        ), self.budget)
        prior_intervals = (row["prior_branch"]["attained_target_interval"] for row in self.attainment.values())
        prior_lower = forward_worlds.wire_intervals(union(pair for band in prior_intervals if band is not None
                                                          for pair in components([band])), self.budget)
        exact = finding["result_kind"] == "exact-attainable-set"
        prior_upper = finding["prior_target_intervals" if exact else "prior_target_enclosure_intervals"]
        upper = finding["identified_target_intervals" if exact else "target_enclosure_intervals"]
        finding.update(attainment_by_world=by_world,
                       prior_target={"attainable_lower_bound": prior_lower, "attainable_upper_bound": prior_upper,
                                     "exact": prior_lower == prior_upper},
                       conditioned_target={"attainable_lower_bound": lower, "attainable_upper_bound": upper,
                                           "exact": lower == upper})


def complete_ranges(finding):
    """Whether every original world's prior and fitted outer ranges have physical attainment witnesses."""
    if finding.get("format") != "scicert-coupled-history-set-result/2":
        return False
    for member in ("prior_target", "conditioned_target"):
        bounds = finding.get(member)
        if (type(bounds) is not dict or bounds.get("exact") is not True
                or type(bounds.get("attainable_lower_bound")) is not list
                or bounds["attainable_lower_bound"] != bounds.get("attainable_upper_bound")):
            return False
    worlds, records = finding.get("worlds"), finding.get("attainment_by_world")
    if type(worlds) is not dict or not worlds or type(records) is not dict or worlds.keys() != records.keys():
        return False
    for name, world in worlds.items():
        row = records[name]
        if type(world) is not dict or type(row) is not dict or type(row.get("prior_branch")) is not dict:
            return False
        if world.get("result_kind") not in ("exact-attainable-set", "outer-enclosure"):
            return False
        exact = world["result_kind"] == "exact-attainable-set"
        prior_outer = world.get("prior_target_intervals" if exact else "prior_target_enclosure_intervals")
        fit_outer = world.get("identified_target_intervals" if exact else "target_enclosure_intervals")
        prior = row["prior_branch"].get("attained_target_interval")
        if prior is None or [prior] != prior_outer or type(fit_outer) is not list or row.get("attainable_lower_bound") != fit_outer:
            return False
        statuses = ("attained",) if fit_outer else ("excluded", "individually-attainable-jointly-incompatible")
        if row.get("physical_fit_status") not in statuses:
            return False
    return True
