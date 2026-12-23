"""Condition the dated target on a fresh reading of an original withheld instrument."""
from fractions import Fraction

from scicert.core.errors import require
from scicert.evidence import continuous_history as history
from scicert.evidence.calibrated_proxy_integrals import integrate_domains

from . import stratigraphic_mode_weights as modes
from . import stratigraphic_prior_sensitivity as prior

FIELD = "released_reading_update"
LAW = "multiply-fitted-likelihood-by-registered-triangular-density/v1"
BATCH_LAW = "multiply-fitted-likelihood-by-product-of-registered-triangular-densities/v1"
CANONICAL_READINGS = "canonical_readings"
DIAGNOSIS = "joint_reading_diagnosis"
ERROR = "STRATIGRAPHIC_READING_UPDATE"
MASS_FIELDS = ("evidence", "event", "complement")
ARCHIVES = "archive_probabilities_over_priors"
WORLDS = "archive_and_world_probabilities_over_priors"


def condition(readings, likelihood, sensors, fit, area, axes, target, event, budget):
    fitted = {}
    for channel, observed in readings:
        chart, previous, width = likelihood[channel]
        require(previous is None and width > 0, ERROR)
        fitted[channel] = (chart, budget.fraction(observed), width)
    fitted.update({name: spec for name, spec in likelihood.items() if spec[1] is not None})
    responses = {name: sensors[name] for name in fitted}
    totals, _, _ = integrate_domains(fit, area, len(axes), target, responses, fitted, event, (), budget,
                                     masses_only=True)
    return totals


def comparison_subsets(readings):
    individual = {name: ((name, value),) for name, value in readings}
    omitted = {name: tuple(row for row in readings if row[0] != name) for name, _ in readings}
    return individual, omitted


def compare(readings, likelihood, sensors, regions, area, axes, target, event, budget):
    individual, omitted = comparison_subsets(readings)
    subsets = dict.fromkeys((*individual.values(), *omitted.values()))
    return {subset: condition(subset, likelihood, sensors, regions, area, axes, target, event, budget)["evidence"]
            for subset in subsets}


def diagnose(readings, rows, comparisons, priors, budget):
    individual, omitted = comparison_subsets(readings)
    subsets = dict.fromkeys((*individual.values(), *omitted.values()))
    reports = {}
    for name, weights in priors.items():
        joint = history.ZERO
        bands = dict.fromkeys(subsets, history.ZERO)
        for key, weight in weights.items():
            budget.tick()
            joint = history._add(joint, history._scale(rows[key]["evidence"], weight))
            for subset, band in bands.items():
                budget.tick()
                bands[subset] = history._add(band, history._scale(comparisons[key][subset], weight))
        every_individual_positive = all(bands[subset][0] > 0 for subset in individual.values())
        every_omission_positive = all(bands[subset][0] > 0 for subset in omitted.values())
        if joint[0] > 0:
            status = "POSITIVE_JOINT_EVIDENCE"
        elif joint[1] == 0:
            status = "INDIVIDUALLY_POSITIVE_JOINTLY_ZERO" if every_individual_positive else "ZERO_JOINT_EVIDENCE"
        else:
            status = "JOINT_EVIDENCE_UNRESOLVED"
        reports[name] = {"status": status, "joint_evidence": history._wire(joint),
                         "individual_evidence": {key: history._wire(bands[subset]) for key, subset in individual.items()},
                         "omit_one_evidence": {key: history._wire(bands[subset]) for key, subset in omitted.items()},
                         "zero_joint_evidence_with_all_single_omissions_positive": joint[1] == 0 and every_omission_positive}
    return reports


def publish(readings, rows, priors, budget, *, retain_modes=False):
    reports, bands = {}, []
    for name, weights in priors.items():
        report, band = prior._vertex(rows, weights, budget)
        reports[name] = report
        bands.append(band)
    hull = None
    kind = "unresolved"
    if bands and all(band is not None for band in bands):
        hull = history._wire((min(lo for lo, _ in bands), max(hi for _, hi in bands)))
        kind = "exact-posterior-quantities" if all(lo == hi for lo, hi in bands) else "outer-enclosure"
    masses = {}
    for (archive, world), row in rows.items():
        masses.setdefault(archive, {})[world] = {key: history._wire(row[key]) for key in MASS_FIELDS}
    primary, reading = readings[0]
    batch = len(readings) > 1
    output = {"law": BATCH_LAW if batch else LAW, "channel": primary, "canonical_reading": history._text_q(reading),
              "result_kind": kind, "world_masses": masses, "posteriors": reports,
              "target_event_probability_over_priors": hull}
    if batch:
        output[CANONICAL_READINGS] = {name: history._text_q(observed) for name, observed in readings}
    if retain_modes:
        named, archives, worlds = modes.summarize(
            rows, priors, budget, mass_field="evidence", normalizer_field="normalizer")
        for name, axes in named.items():
            scenario = reports[name]
            require(all(axes[k] == scenario[k] for k in ("status", "normalizer")), ERROR)
            scenario.update(archive_probabilities=axes["archive_probabilities"],
                            archive_and_world_probabilities=axes["archive_and_world_probabilities"])
        output.update({ARCHIVES: archives, WORLDS: worlds, "mode_result_kind": modes.result_kind(named)})
    return output


def read_request(q, reading, after_selected_dates, released_control, coupled):
    require(coupled and released_control is None and "future_reading" in q
            and ("heldout_controls" in q) == after_selected_dates and type(reading) is tuple and reading, ERROR)
    # Older source callers pass a single (channel, reading) pair.
    readings = (reading,) if type(reading[0]) is str else reading
    require(all(type(row) is tuple and len(row) == 2 and type(row[0]) is str and type(row[1]) is Fraction
                for row in readings), ERROR)
    names = {name for name, _ in readings}
    withheld = q["withheld_channels"]
    require(len(names) == len(readings) and type(withheld) is list
            and all(name in withheld for name in names)
            and readings[0][0] == q["future_reading"].get("channel"), ERROR)
    return readings
