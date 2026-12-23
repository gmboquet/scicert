"""Posterior probabilities for the identity of a registered chronology component draw."""
from ..core.codec import canonical
from ..core.errors import require
from . import calibrated_proxy_posterior as calibrated
from . import continuous_history as history, coupled_lag_posterior as lag


HULL_FIELDS = {
    "probability": "chronology_component_probability_over_priors",
    "joint_target_event_probability": "joint_target_event_and_component_probability_over_priors",
    "conditional_target_event_probability": "target_event_probability_given_chronology_component_over_priors",
}
ORDER_FIELDS = {
    "order": "first_before_second",
    "reverse_order": "second_before_first",
    "tie": "simultaneous_readings",
}
ORDER_MASS_FIELDS = tuple(field for key in ORDER_FIELDS for field in (key, key + "_complement"))
FORECAST_MASS_FIELDS = ("future_event", "future_complement")


def world_masses(weight, prior_mass, component, total_evidence, budget):
    """Split a world's evidence by label, including distinct labels on the same region."""
    fields = (*lag.FIELDS, *(key for key in (*ORDER_MASS_FIELDS, *FORECAST_MASS_FIELDS) if key in component))
    if weight:
        scale = budget.fraction(weight / prior_mass)
        selected = {key: history._scale(component[key], scale) for key in fields}
    else:
        selected = dict.fromkeys(fields, history.ZERO)
    # Each endpoint of the full mixture was summed separately. Removing the
    # selected summand from that same endpoint recovers the sum for other labels.
    lower, upper = selected["evidence"]
    selected["other_component_evidence"] = (budget.fraction(total_evidence[0] - lower),
                                             budget.fraction(total_evidence[1] - upper))
    return selected


def summarize(by_world, priors, reports, budget):
    scenarios = {}
    estimates = []
    for name, prior in priors.items():
        masses = dict.fromkeys((*lag.FIELDS, "other_component_evidence"), history.ZERO)
        for world, weight in prior.items():
            budget.tick()
            for key in masses:
                masses[key] = history._add(masses[key], history._scale(by_world[world][key], weight))

        evidence, event, complement = masses["evidence"], masses["event"], masses["complement"]
        other = masses["other_component_evidence"]
        probability = joint = conditional = None
        if reports[name]["status"] == "BOUNDED":
            probability = history._probability(evidence, other)
            joint = history._probability(event, history._add(complement, other))
        if evidence[0] > 0:
            status = "BOUNDED"
            conditional = history._probability(event, complement)
        else:
            status = "ZERO_EVIDENCE" if evidence[1] == 0 else "POSITIVE_NORMALIZER_UNRESOLVED"
        values = {"probability": probability, "joint_target_event_probability": joint,
                  "conditional_target_event_probability": conditional}
        estimates.append(values)
        scenarios[name] = {
            "evidence": history._wire(evidence), "event_mass": history._wire(event),
            "complement_mass": history._wire(complement), "other_component_evidence": history._wire(other),
            "conditional_status": status, **{key: history._wire(v) for key, v in values.items()}}

    probabilities = [v for row in estimates for v in row.values()]
    kind = _result_kind(probabilities, reports)
    bounds = {key: lag._all_prior_hull(row[key] for row in estimates) for key in HULL_FIELDS}
    return scenarios, kind, bounds


def _result_kind(probabilities, reports):
    if all(v is not None for v in probabilities):
        return "exact-posterior-quantities" if all(lo == hi for lo, hi in probabilities) else "outer-enclosure"
    if all(report["status"] == "ZERO_EVIDENCE" for report in reports.values()):
        return "zero-evidence"
    return "partially-defined-posterior" if any(v is not None for v in probabilities) else "unresolved"


def publish(label, by_world, priors, reports, budget):
    scenarios, kind, bounds = summarize(by_world, priors, reports, budget)
    for name, view in scenarios.items():
        reports[name]["selected_chronology_component"] = view
    return {"chronology_component": label, "component_result_kind": kind,
            **{field: bounds[key] for key, field in HULL_FIELDS.items()}}


def publish_roster(windows, component_masses, priors, reports, budget):
    """Use the same full fitted normalizer for every original component label."""
    modes, report_bytes = {}, 0
    for name, by_world in component_masses.items():
        budget.tick()
        scenarios, kind, bounds = summarize(by_world, priors, reports, budget)
        modes[name] = {"window": windows[name], "result_kind": kind, **bounds}
        report_bytes += len(canonical({name: modes[name], "scenarios": scenarios}, budget.limits))
        require(report_bytes <= budget.limits.bytes, "BYTE_LIMIT", "Chronology mode posterior roster")
        for scenario, view in scenarios.items():
            reports[scenario].setdefault("chronology_modes", {})[name] = view
    kinds = {mode["result_kind"] for mode in modes.values()}
    if len(kinds) == 1:
        kind = next(iter(kinds))
    elif kinds <= {"exact-posterior-quantities", "outer-enclosure"}:
        kind = "outer-enclosure"
    elif kinds <= {"zero-evidence", "unresolved"}:
        kind = "unresolved"
    else:
        kind = "partially-defined-posterior"
    return {"chronology_modes": modes, "chronology_modes_result_kind": kind}


def publish_orders(component_masses, priors, reports, budget):
    """Condition on each original mode while preserving its own evidence threshold."""
    aggregate, classified, used_bytes = {}, [], 0
    for label, by_world in component_masses.items():
        by_prior = {}
        for name, prior in priors.items():
            report = reports[name]
            mode = report["chronology_modes"][label]
            bands = dict.fromkeys(ORDER_FIELDS.values())
            if mode["conditional_status"] == "BOUNDED":
                masses = dict.fromkeys(ORDER_MASS_FIELDS, history.ZERO)
                for world, weight in prior.items():
                    budget.tick()
                    for key in masses:
                        masses[key] = history._add(masses[key], history._scale(by_world[world][key], weight))
                bands = {field: history._probability(masses[key], masses[key + "_complement"])
                         for key, field in ORDER_FIELDS.items()}
            classified.extend(bands.values())
            published = {field: history._wire(value) for field, value in bands.items()}
            report.setdefault("chronology_mode_orders", {})[label] = published
            by_prior[name] = bands
            used_bytes += len(canonical(published, budget.limits))
            require(used_bytes <= budget.limits.bytes, "BYTE_LIMIT", "Chronology mode order reports")
        aggregate[label] = {field: lag._all_prior_hull(view[field] for view in by_prior.values())
                            for field in ORDER_FIELDS.values()}
    return {"chronology_mode_orders": aggregate, "chronology_mode_order_result_kind": _result_kind(classified, reports)}


def publish_forecasts(component_masses, priors, reports, budget):
    """Predict the fresh reading using each label's own fitted evidence."""
    bounds, predictions = {}, []
    for label, by_world in component_masses.items():
        budget.tick(len(priors) * (1 + len(by_world)))
        mode_status = {
            name: {"status": row["chronology_modes"][label]["conditional_status"]}
            for name, row in reports.items()
        }
        by_prior = calibrated.future_probabilities(by_world, priors, mode_status)
        predictions.extend(by_prior.values())
        bounds[label] = lag._all_prior_hull(by_prior.values())
        for name, band in by_prior.items():
            reports[name].setdefault("chronology_mode_forecasts", {})[label] = history._wire(band)
    return {"chronology_mode_forecasts": bounds, "chronology_mode_forecast_result_kind": _result_kind(predictions, reports)}
