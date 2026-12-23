"""Condition fitted coupled trajectories on an inclusive interval of the registered age difference."""
from dataclasses import dataclass
from fractions import Fraction

from ..core.errors import require
from ..numerics import affine_polygon
from . import affine_history_integrals as affine, calibrated_proxy_integrals
from . import continuous_history as history


FIELDS = ("evidence", "event", "complement")
HULL_FIELDS = {
    "target_event_probability": "target_event_probability_given_lag_window_over_priors",
    "lag_window_probability": "lag_window_probability_over_priors",
    "joint_target_event_probability": "joint_target_event_and_lag_window_probability_over_priors",
}
OUTSIDE_HULL_FIELDS = {
    "target_event_probability": "target_event_probability_outside_lag_window_over_priors",
    "lag_window_probability": "outside_lag_window_probability_over_priors",
    "joint_target_event_probability": "joint_target_event_and_outside_lag_window_probability_over_priors",
}
CONTRAST_HULL = "lag_window_target_probability_contrast_over_priors"


@dataclass
class LagDomain:
    prior: list
    prior_area: Fraction
    restricted: list
    outside: tuple[list, ...]


def restrict(prior, form, extent, interval, budget):
    """Return the positive-area portion of a convex prior in one inclusive affine lag band."""
    lower, upper = interval
    require(lower <= upper, "COUPLED_HISTORY_LAG_WINDOW")
    least, greatest = extent
    if lower <= least and greatest <= upper:
        # A constant lag on either boundary has the entire original mass.
        return prior
    if greatest <= lower or upper <= least or lower == upper:
        # A nonconstant affine level set on the positive-area prior has zero area.
        return []
    c, a, b = form
    clipped = affine_polygon.clip(prior, (budget.fraction(c - lower), a, b), budget)
    return affine_polygon.clip(clipped, (budget.fraction(upper - c), -a, -b), budget)


def _strict_positive(prior, form, budget):
    lower, upper = affine._extent(prior, form, budget)
    if upper <= 0:
        return []
    if lower >= 0:
        return prior
    return affine_polygon.clip(prior, form, budget)


def domain(axes, planes, lag_window, budget):
    """Clip the original shared nuisance prior once for all registered dynamics."""
    form, interval = lag_window
    prior, area = affine._prior_domain(axes, planes, budget)
    restricted = restrict(prior, form, affine._extent(prior, form, budget), interval, budget)
    c, a, b = form
    lower, upper = interval
    below = _strict_positive(prior, (budget.fraction(lower - c), -a, -b), budget)
    above = _strict_positive(prior, (budget.fraction(c - upper), a, b), budget)
    return LagDomain(prior, area, restricted, tuple(region for region in (below, above) if region))


def integrate(region, dimensions, target, channels, observations, event, withheld, budget, **full_options):
    """Replay the original target and fitted sensor likelihoods with their original prior density."""
    def on(domains, **options):
        return calibrated_proxy_integrals.integrate_domains(
            domains, region.prior_area, dimensions, target, channels, observations, event, withheld, budget, **options)

    row, counts, exact = on((region.prior,), **full_options)
    if region.restricted is region.prior:
        restricted = row
    elif region.restricted:
        restricted, _, _ = on((region.restricted,), masses_only=True)
    else:
        restricted = dict.fromkeys(FIELDS, history.ZERO)
    if not region.outside:
        outside = dict.fromkeys(FIELDS, history.ZERO)
    elif region.outside[0] is region.prior:
        outside = row
    else:
        outside, _, _ = on(region.outside, masses_only=True)
    row["lag_window_masses"] = {k: restricted[k] for k in FIELDS}
    row["outside_lag_window_masses"] = {k: outside[k] for k in FIELDS}
    return row, counts, exact


def _part_of_evidence(mass, evidence, budget):
    return (min(affine.ONE, budget.fraction(mass[0] / evidence[1])),
            min(affine.ONE, budget.fraction(mass[1] / evidence[0])))


def _all_prior_hull(values):
    hull = None
    for value in values:
        if value is None:
            return None
        hull = history._hull(hull, value)
    return history._wire(hull)


def publish(totals, priors, reports, budget):
    """Compare fitted lag strata after mixing the original world masses for each prior."""
    probabilities, outside_probabilities, contrasts = [], [], []

    def view(masses, full_evidence, defined):
        evidence = masses["evidence"]
        probability = None
        if evidence[0] > 0:
            status = "BOUNDED"
            probability = history._probability(masses["event"], masses["complement"])
        else:
            status = "ZERO_EVIDENCE" if evidence[1] == 0 else "POSITIVE_NORMALIZER_UNRESOLVED"
        estimates = {"target_event_probability": probability,
                     "lag_window_probability": _part_of_evidence(evidence, full_evidence, budget) if defined else None,
                     "joint_target_event_probability": _part_of_evidence(masses["event"], full_evidence, budget)
                     if defined else None}
        return estimates, {"status": status, "evidence": history._wire(evidence),
                           **{key: history._wire(value) for key, value in estimates.items()}}

    for name, prior in priors.items():
        joint = dict.fromkeys(FIELDS, history.ZERO)
        full = dict.fromkeys(FIELDS, history.ZERO)
        tails = dict.fromkeys(FIELDS, history.ZERO)
        for world, weight in prior.items():
            budget.tick()
            row = totals[world]
            for key in FIELDS:
                joint[key] = history._add(joint[key], history._scale(row["lag_window_masses"][key], weight))
                full[key] = history._add(full[key], history._scale(row[key], weight))
                tails[key] = history._add(tails[key], history._scale(row["outside_lag_window_masses"][key], weight))
        defined = reports[name]["status"] == "BOUNDED"
        # Both calculations enclose the same outside masses under the same prior.
        remainder = {}
        for key in FIELDS:
            inferred_lower = max(affine.ZERO, budget.fraction(full[key][0] - joint[key][1]))
            inferred_upper = max(affine.ZERO, budget.fraction(full[key][1] - joint[key][0]))
            lower = max(tails[key][0], inferred_lower)
            upper = min(tails[key][1], inferred_upper)
            require(lower <= upper, "COUPLED_HISTORY_OUTSIDE_MASS_BOUNDS")
            remainder[key] = lower, upper
        estimates, inside = view(joint, full["evidence"], defined)
        outside_estimates, outside = view(remainder, full["evidence"], defined)
        a, b = estimates["target_event_probability"], outside_estimates["target_event_probability"]
        contrast = None if a is None or b is None else (
            budget.fraction(a[0] - b[1]), budget.fraction(a[1] - b[0]),
        )
        probabilities.append(estimates)
        outside_probabilities.append(outside_estimates)
        contrasts.append(contrast)
        reports[name].update(given_lag_window=inside, outside_lag_window=outside,
                             lag_window_target_probability_contrast=history._wire(contrast))
    return {
        **{output: _all_prior_hull(p[field] for p in probabilities) for field, output in HULL_FIELDS.items()},
        **{output: _all_prior_hull(p[field] for p in outside_probabilities) for field, output in OUTSIDE_HULL_FIELDS.items()},
        CONTRAST_HULL: _all_prior_hull(contrasts),
    }
