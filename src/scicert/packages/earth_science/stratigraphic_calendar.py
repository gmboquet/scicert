"""Posterior mass of an adopted calendar-age window on the original dated support."""
from dataclasses import dataclass
from fractions import Fraction

from scicert.core.errors import require
from scicert.evidence import affine_history_integrals as affine, calibrated_proxy_integrals, coupled_lag_posterior
from scicert.evidence import continuous_history as history, joint_chronology as chronology
from scicert.numerics.continuous_forward import ZERO

from . import stratigraphic_mode_weights
from .stratigraphic_mode_weights import hull as _hull

FIELD = "calendar_age_window"
PROBABILITY = "calendar_age_window_probability_over_priors"
NAMED = "calendar_age_window_probabilities_by_prior"
TARGET_NAMED = "calendar_age_target_probabilities_by_prior"
MODE_NAMED = "calendar_age_mode_probabilities_by_prior"
ARCHIVE_MODES = "calendar_age_archive_probabilities_over_priors"
WORLD_MODES = "calendar_age_world_probabilities_over_priors"
JOINT = "joint_target_event_and_calendar_age_window_probability_over_priors"
CONDITIONAL = "target_event_probability_given_calendar_age_window_over_priors"
MASS_FIELDS = ("evidence", "event", "complement")
BINDING = "STRATIGRAPHIC_CALENDAR_AGE_WINDOW"


def read_window(request):
    if FIELD not in request:
        return None
    window = request[FIELD]
    flags = {"include_target", "retain_modes"}
    require(type(window) is dict and window.keys() - flags == {"event", "years_bp"}
            and all(type(window.get(flag, False)) is bool for flag in flags), BINDING)
    return chronology._id(window["event"]), chronology._interval(window["years_bp"])


@dataclass(frozen=True)
class _CalendarAge:
    constant: Fraction
    coefficients: tuple[Fraction, ...]
    reduction_error: Fraction = ZERO
    structural_error: Fraction = ZERO


def age_profile(window, events, sections, axes, order):
    name, interval = window
    require(name in events, BINDING)
    intercept, slope = chronology._age(events[name], sections)
    form = _CalendarAge(intercept, tuple(slope if axis == order[1] else ZERO for axis in axes))
    return form, interval


def restricted_domains(domains, age, budget):
    response, interval = age
    form = (response.constant, *response.coefficients)
    restricted = []
    for vertices in domains:
        clipped = coupled_lag_posterior.restrict(vertices, form, affine._extent(vertices, form, budget), interval, budget)
        if clipped:
            restricted.append(clipped)
    return restricted


def add_masses(totals, domains, restricted, prior_area, sensors, likelihood, withheld, age, target, event, budget):
    response, interval = age
    masses, _, _ = calibrated_proxy_integrals.integrate_domains(
        domains, prior_area, len(response.coefficients), response, sensors, likelihood, interval,
        withheld, budget, masses_only=True)
    # Changing the integration event preserves the likelihood and its
    # normalizer. The same prior density weights both integrals.
    require(masses["evidence"] == totals["evidence"], BINDING)
    totals["calendar_age_event"] = masses["event"]
    totals["calendar_age_complement"] = masses["complement"]
    if restricted is not None:
        selected = totals
        if restricted != domains:
            selected, _, _ = calibrated_proxy_integrals.integrate_domains(
                restricted, prior_area, len(response.coefficients), target, sensors, likelihood, event,
                withheld, budget, masses_only=True)
        totals["calendar_target_masses"] = {key: selected[key] for key in MASS_FIELDS}


def _target_probabilities(totals, priors, budget):
    reports = {}
    joint, conditional = [], []
    for name, prior in priors.items():
        window = dict.fromkeys(MASS_FIELDS, history.ZERO)
        full = history.ZERO
        for world, weight in prior.items():
            budget.tick()
            row = totals[world]
            full = history._add(full, history._scale(row["evidence"], weight))
            for key in MASS_FIELDS:
                window[key] = history._add(window[key], history._scale(row["calendar_target_masses"][key], weight))
        part = window["event"]
        given = history._probability(part, window["complement"]) if window["evidence"][0] > 0 else None
        together = None
        if full[0] > 0:
            together = (budget.fraction(part[0] / full[1]), min(affine.ONE, budget.fraction(part[1] / full[0])))
        joint.append(together)
        conditional.append(given)
        reports[name] = {"window_evidence": history._wire(window["evidence"]),
                         "joint_target_and_window_probability": history._wire(together),
                         "target_probability_given_window": history._wire(given)}
    return {TARGET_NAMED: reports, JOINT: _hull(joint), CONDITIONAL: _hull(conditional)}


def publish(phase, query, totals, priors, posteriors, budget):
    probabilities = {}
    for name, prior in priors.items():
        bound = None
        if posteriors[name]["status"] == "BOUNDED":
            event, complement = history.ZERO, history.ZERO
            for world, row in totals.items():
                event = history._add(event, history._scale(row["calendar_age_event"], prior[world]))
                complement = history._add(complement, history._scale(row["calendar_age_complement"], prior[world]))
            bound = history._probability(event, complement)
        probabilities[name] = bound
    phase.update({FIELD: query, NAMED: {k: history._wire(v) for k, v in probabilities.items()},
                  PROBABILITY: _hull(probabilities.values())})
    if query.get("include_target", False):
        phase.update(_target_probabilities(totals, priors, budget))
    if query.get("retain_modes", False):
        named, archives, worlds = stratigraphic_mode_weights.summarize(
            totals, priors, budget, mass_field="calendar_age_event", normalizer_field="window_evidence")
        phase.update({MODE_NAMED: named, ARCHIVE_MODES: archives, WORLD_MODES: worlds})
