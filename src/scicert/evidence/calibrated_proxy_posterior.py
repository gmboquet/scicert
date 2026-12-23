"""Condition finite physical histories on dated readings through registered proxy curves."""
from fractions import Fraction

from ..core.errors import require
from ..core.measures import unit
from ..numerics import continuous_forward, proxy_calibration
from . import finite_world_measurements as model
from . import calibrated_proxy_history, calibrated_proxy_integrals, continuous_history as history, history_discrimination
from . import calibrated_originals, coupled_lag_posterior
from . import physical_history_posterior as physical


def _errors(response):
    return {"approximation_error": history._text_q(response.reduction_error),
            "structural_discrepancy": history._text_q(response.structural_error)}


def _response_reports(target, channels, sensor_errors, instruments, curve_docs, budget):
    ages = {"target": history._wire(target.age), "channels": {}}
    errors = {"target": _errors(target), "channels": {}}
    physical_radii_zero = target.reduction_error == target.structural_error == 0
    for name, (response, curve) in channels.items():
        curve_doc = curve_docs[name][1]
        instruments[name].update(calibration_domain=history._wire(curve.domain),
                                 calibration_input_unit=curve_doc["input_unit"],
                                 calibration_output_unit=curve_doc["output_unit"],
                                 calibration_output_discrepancy=history._text_q(curve.discrepancy))
        ages["channels"][name] = history._wire(response.age)
        sensor = sensor_errors[name]
        output = {k: history._text_q(v) for k, v in sensor.items()}
        output["physical_structural_contribution"] = history._text_q(
            budget.fraction(sensor["structural_error"] - sensor["calibration_discrepancy"]))
        errors["channels"][name] = {"physical_input": _errors(response), "calibrated_output": output}
        physical_radii_zero &= response.reduction_error == response.structural_error == 0
    return ages, errors, physical_radii_zero


def evaluate(q, wrapper, document, budget, result):
    """Evaluate an independently bound wrapper under the physical posterior request law."""
    reduction = q.get("trajectory_reduction", continuous_forward.ORIGIN_REDUCTION)
    result.update(model_format=calibrated_proxy_history.MODEL, physical_model_digest=wrapper.get("physical_model"),
                  trajectory_reduction=reduction, probe_age_bounds_domain="registered-nuisance-axis-box",
                  discrepancy_model="bounded-physical-response-and-proxy-calibration-errors/v1",
                  discrepancy_probability_law_assumed=False, calibration_empirically_established=False,
                  empirical_coverage_established=False, conditioned_on_submitted_calibrations=True,
                  withheld_prediction_quantity="calibrated-proxy-response-in-canonical-output-units")
    ref, target_kind, observations, bounds, readings, curve_docs = calibrated_proxy_history.read_study(
        wrapper, q["target_id"], document, budget)
    prepared_chains = proxy_calibration.PreparedChains(budget)

    def response_for(pin):
        target, channels = calibrated_proxy_history.responses_for(
            document(pin), ref, bounds, observations, curve_docs, target_kind, reduction, budget,
            prepared_chains=prepared_chains)
        return target, channels, {}, True

    study = condition_study(q, ref, observations, bounds, readings, curve_docs, document, response_for,
                            budget, exact_only=q["format"] == physical.REQUEST)
    calibrated_originals.report_calibration_chains(study, curve_docs, budget)
    result.update(study)


FUTURE_NOISE_LAW = "fresh-conditionally-independent-triangular-reading/v1"


def _registered_interval(spec, withheld, likelihood, budget):
    name = spec["channel"]
    require(type(name) is str and name in withheld, "COUPLED_HISTORY_FUTURE_CHANNEL")
    registered, _, width = likelihood[name]
    require(width > 0, "CALIBRATED_PROXY_FUTURE_BANDWIDTH")
    kind, scale, offset = unit(spec["unit"], budget)
    require(kind == unit(registered, budget)[0], "COUPLED_HISTORY_FUTURE_QUANTITY")
    interval = model._interval([spec["lower"], spec["upper"]])
    return name, tuple(budget.fraction(budget.fraction(scale * v) + offset) for v in interval)


def _future_reading(spec, withheld, likelihood, budget):
    model._fields(spec, ("channel", "unit", "lower", "upper", "noise_law"))
    require(type(spec["channel"]) is str and spec["channel"] in withheld, "COUPLED_HISTORY_FUTURE_CHANNEL")
    require(spec["noise_law"] == FUTURE_NOISE_LAW, "COUPLED_HISTORY_FUTURE_NOISE_LAW")
    return _registered_interval(spec, withheld, likelihood, budget)


def register_future_reading(study, q, ref, curve_docs, likelihood, budget):
    if "future_reading" not in q:
        return None
    name, interval = _future_reading(q["future_reading"], q["withheld_channels"], likelihood, budget)
    study["future_reading"] = {**q["future_reading"], "canonical_interval": history._wire(interval),
                               "triangular_half_width": history._text_q(likelihood[name][2]),
                               "instrument_source": ref["channels"][name]["source"],
                               "calibration_digest": curve_docs[name][0]}
    return name, interval


def _register_joint(study, query, withheld, likelihood, budget, *, field="joint_future_readings", censored_observations=None):
    registered, intervals = [], []
    for spec in query["readings"]:
        name, interval = _registered_interval(spec, withheld, likelihood, budget)
        instrument = study["instruments"][name]
        entry = {**spec, "canonical_interval": history._wire(interval), "instrument_source": instrument["source"],
                 **{key: instrument[key] for key in ("calibration_digest", "triangular_half_width", "registered_unit",
                                                     "original_reading_unit", "original_absolute_error")}}
        if censored_observations is not None:
            observation = censored_observations[name]
            if isinstance(observation, model.IntervalObservation):
                require(observation.reported_interval == interval, "COUPLED_HISTORY_CENSORED_INTERVAL_MISMATCH")
                entry["observation_form"] = "reported-interval"
            else:
                # This original was decoded from a literal point and its symmetric absolute error.
                low, high = observation[-2:]
                center = budget.fraction((low + high) / 2)
                require(interval[0] <= center <= interval[1], "COUPLED_HISTORY_CENSORED_READING_OUTSIDE_INTERVAL")
                entry["observation_form"] = "coarsened-point"
        registered.append(entry)
        intervals.append((name, interval))
    study[field] = {**query, "readings": registered}
    return tuple(intervals)


def future_probabilities(totals, priors, reports, *, mass_prefix="future"):
    """Mix the existing predictive masses using the original named priors."""
    probabilities = {}
    for name, prior in priors.items():
        prediction = None
        if reports[name]["status"] == "BOUNDED":
            event = complement = history.ZERO
            for world, weight in prior.items():
                row = totals[world]
                event = history._add(event, history._scale(row[mass_prefix + "_event"], weight))
                complement = history._add(complement, history._scale(row[mass_prefix + "_complement"], weight))
            prediction = history._probability(event, complement)
        probabilities[name] = prediction
    return probabilities


def _predict_reading(study, totals, priors, reports, fitted_kind, *, joint=False):
    mass_prefix = "joint_future" if joint else "future"
    field = mass_prefix + "_reading_probability"
    predictions = future_probabilities(totals, priors, reports, mass_prefix=mass_prefix)
    for name, prediction in predictions.items():
        reports[name][field] = history._wire(prediction)
    study["fitted_result_kind"] = fitted_kind
    hull = physical.probability_across_priors(reports, field)
    study[field + "_over_priors"] = hull
    nonsingleton = any(p is not None and p[0] != p[1] for p in predictions.values())
    if joint:
        study["joint_future_reading_result_kind"] = ("unresolved" if hull is None else "outer-enclosure" if nonsingleton
                                                     else "exact-posterior-quantities")
    if fitted_kind in ("exact-model-conditional-posterior", "exact-posterior-quantities") and nonsingleton:
        return "outer-enclosure"
    return fitted_kind


def _world_outcome_probability(fitted, outcome, budget, *, complement=None):
    if fitted[0] == 0:
        return None, "zero-evidence" if fitted[1] == 0 else "unresolved"
    band = budget.fraction(outcome[0] / fitted[1]), min(1, budget.fraction(outcome[1] / fitted[0]))
    if complement is not None:
        partition = history._probability(outcome, complement)
        band = max(band[0], partition[0]), min(band[1], partition[1])
    return band, "exact-posterior-quantities" if band[0] == band[1] else "outer-enclosure"


def _world_comparison(pair, totals, budget):
    a, b = totals[pair["first"]], totals[pair["second"]]
    first, first_kind = _world_outcome_probability(a["evidence"], a["coarsened_evidence"], budget)
    second, second_kind = _world_outcome_probability(b["evidence"], b["coarsened_evidence"], budget)
    if "zero-evidence" in (first_kind, second_kind):
        status = "zero-fit-evidence"
    elif first is None or second is None:
        status = "unresolved-fit"
    elif first[0] > second[1]:
        status = "first-favored"
    elif second[0] > first[1]:
        status = "second-favored"
    elif first == second == history.ZERO:
        status = "both-zero-predictive-probability"
    elif first == second and first[0] == first[1]:
        status = "equal-predictive-probability"
    else:
        status = "inconclusive"
    return {**pair, "status": status, "first_interval_probability": history._wire(first), "first_result_kind": first_kind,
            "second_interval_probability": history._wire(second), "second_result_kind": second_kind}


def _absolute_difference(first, second, budget):
    lo = max(0, budget.fraction(first[0] - second[1]), budget.fraction(second[0] - first[1]))
    hi = max(budget.fraction(first[1] - second[0]), budget.fraction(second[1] - first[0]))
    return lo, hi


def _planned_world_comparison(pair, totals, budget):
    first_row, second_row = totals[pair["first"]], totals[pair["second"]]
    first, first_kind = _world_outcome_probability(first_row["evidence"], first_row["inside_evidence"], budget,
                                                  complement=first_row["outside_evidence"])
    second, second_kind = _world_outcome_probability(second_row["evidence"], second_row["inside_evidence"], budget,
                                                    complement=second_row["outside_evidence"])
    separation = balanced = None
    if "zero-evidence" in (first_kind, second_kind):
        status, kind = "zero-fit-evidence", "zero-evidence"
    elif first is None or second is None:
        status, kind = "unresolved-fit", "unresolved"
    else:
        separation = _absolute_difference(first, second, budget)
        # The best rule for equally weighted worlds uses the inside/outside
        # result as its sole discriminator.
        balanced = tuple(budget.fraction(budget.fraction(1 + endpoint) * Fraction(1, 2)) for endpoint in separation)
        kind = "exact-posterior-quantities" if separation[0] == separation[1] else "outer-enclosure"
        if first[0] > second[1]:
            status = "first-higher-inside-probability"
        elif second[0] > first[1]:
            status = "second-higher-inside-probability"
        elif first == second and first[0] == first[1]:
            status = "equal-inside-probability"
        else:
            status = "inconclusive"
    return {**pair, "status": status, "result_kind": kind, "first_interval_probability": history._wire(first),
            "second_interval_probability": history._wire(second), "first_result_kind": first_kind,
            "second_result_kind": second_kind, "separation": history._wire(separation), "balanced_accuracy": history._wire(balanced)}


def _coarsened_kind(statuses, all_singletons):
    if statuses == {"BOUNDED"}:
        return "exact-posterior-quantities" if all_singletons else "outer-enclosure"
    if "BOUNDED" in statuses:
        return "partially-defined-posterior"
    return "zero-evidence" if statuses == {"ZERO_EVIDENCE"} else "unresolved"


def _outcome_probability(masses):
    evidence = masses["evidence"]
    if evidence[0] > 0:
        return "BOUNDED", history._probability(masses["event"], masses["complement"])
    return ("ZERO_EVIDENCE" if evidence[1] == 0 else "POSITIVE_NORMALIZER_UNRESOLVED"), None


def _planned_brier_improvement(chance, inside, outside, budget):
    """Enclose the reduction in optimal Brier risk from the binary planned reading."""
    if chance is None:
        return None
    lo, hi = chance
    checked = budget.fraction
    left = checked(lo * checked(1 - lo))
    right = checked(hi * checked(1 - hi))
    max_variance = Fraction(1, 4) if lo <= Fraction(1, 2) <= hi else max(left, right)
    unit_interval = (Fraction(0), Fraction(1))
    min_difference, max_difference = _absolute_difference(
        inside if inside is not None else unit_interval, outside if outside is not None else unit_interval, budget)
    return (checked(min(left, right) * checked(min_difference ** 2)),
            checked(max_variance * checked(max_difference ** 2)))


def _planned_posteriors(study, totals, priors, reports, budget):
    outcomes = ("inside", "outside")
    quantities = {"reading": "planned_reading_probability_over_priors",
                  "brier": "planned_brier_improvement_over_priors",
                  **{side: f"planned_target_probability_if_{side}_over_priors" for side in outcomes}}
    estimates = {key: [] for key in quantities}
    for name, prior in priors.items():
        masses = {side: dict.fromkeys(("evidence", "event", "complement"), history.ZERO) for side in outcomes}
        for world, weight in prior.items():
            budget.tick()
            for side, row in masses.items():
                for field, total in row.items():
                    row[field] = history._add(total, history._scale(totals[world][side + "_" + field], weight))
        views, conditional = {}, {}
        for side, row in masses.items():
            status, probability = _outcome_probability(row)
            conditional[side] = probability
            estimates[side].append((status, probability))
            views[side] = {"status": status, "evidence": history._wire(row["evidence"]),
                           "target_probability": history._wire(probability)}
        fitted = reports[name]["status"]
        chance = (history._probability(masses["inside"]["evidence"], masses["outside"]["evidence"])
                  if fitted == "BOUNDED" else None)
        brier = _planned_brier_improvement(chance, conditional["inside"], conditional["outside"], budget)
        estimates["reading"].append((fitted, chance))
        estimates["brier"].append((fitted, brier))
        reports[name].update(planned_outcomes=views, planned_reading_probability=history._wire(chance),
                             planned_brier_improvement=history._wire(brier))
    for key, items in estimates.items():
        statuses = {status for status, _ in items}
        hull = None
        exact = False
        if statuses == {"BOUNDED"}:
            probabilities = [probability for _, probability in items]
            exact = all(lo == hi for lo, hi in probabilities)
            hull = min(lo for lo, _ in probabilities), max(hi for _, hi in probabilities)
        study[quantities[key]] = history._wire(hull)
        study["planned_" + key + "_result_kind"] = _coarsened_kind(statuses, exact)


def _coarsened_posteriors(study, totals, priors, reports, budget, *, comparison=None):
    statuses, hull, all_singletons = set(), None, True
    world_hulls = dict.fromkeys(totals) if comparison is not None else None
    all_world_singletons = True
    for name, prior in priors.items():
        masses = dict.fromkeys(("evidence", "event", "complement"), history.ZERO)
        world_evidence = {}
        for world, weight in prior.items():
            budget.tick()
            for key, mass in masses.items():
                part = history._scale(totals[world]["coarsened_" + key], weight)
                masses[key] = history._add(mass, part)
                if comparison is not None and key == "evidence":
                    world_evidence[world] = part
        evidence = masses["evidence"]
        status, probability = _outcome_probability(masses)
        world_probabilities = None
        if probability is not None:
            hull = history._hull(hull, probability)
            all_singletons &= probability[0] == probability[1]
            if world_hulls is not None:
                world_probabilities = {}
                for world, part in world_evidence.items():
                    # The total endpoints are exact sums of the corresponding per-world endpoints.
                    other = budget.fraction(evidence[0] - part[0]), budget.fraction(evidence[1] - part[1])
                    band = history._probability(part, other)
                    world_probabilities[world] = history._wire(band)
                    world_hulls[world] = history._hull(world_hulls[world], band)
                    all_world_singletons &= band[0] == band[1]
        reports[name]["coarsened_posterior"] = {"status": status, "evidence": history._wire(evidence),
                                                "target_probability": history._wire(probability)}
        if comparison is not None:
            reports[name]["coarsened_posterior"]["world_probabilities"] = world_probabilities
        statuses.add(status)

    study["coarsened_result_kind"] = _coarsened_kind(statuses, all_singletons)
    study["coarsened_target_probability_over_priors"] = history._wire(hull) if statuses == {"BOUNDED"} else None
    if world_hulls is not None:
        study["coarsened_world_result_kind"] = _coarsened_kind(statuses, all_world_singletons)
        study["coarsened_world_probabilities_over_priors"] = (
            {world: history._wire(band) for world, band in world_hulls.items()} if statuses == {"BOUNDED"} else None)
        study["world_comparison"] = _world_comparison(comparison, totals, budget)


def condition_study(q, ref, observations, bounds, readings, curve_docs, document, response_for, budget, *,
                    exact_only=False, publish_masses=False, age_forms=None, integrated_future=False, lag_window=None,
                    joint_query=None, censored_query=None, planned_query=None):
    """Condition the same constrained latent distribution on all original calibrated sensor likelihoods."""
    study, planes, priors, likelihood, event = physical._conditioning(q, ref, observations, bounds, budget)
    withheld = q["withheld_channels"]
    future = register_future_reading(study, q, ref, curve_docs, likelihood, budget)
    instruments = study["instruments"]
    for name, (pin, _) in curve_docs.items():
        original = document(ref["channels"][name]["source"])
        instruments[name].update(calibration_digest=pin, registered_unit=ref["channels"][name]["unit"],
                                 original_reading_unit=original["unit"], original_absolute_error=original["absolute_error"])
    joint = _register_joint(study, joint_query, withheld, likelihood, budget) if joint_query is not None else None
    if censored_query is not None:
        joint = _register_joint(study, censored_query, withheld, likelihood, budget, field="censored_readings", censored_observations=observations)
    if planned_query is not None:
        joint = _register_joint(study, planned_query, withheld, likelihood, budget, field="planned_readings")
        require({name for name, _ in joint} == {name for name, row in observations.items() if isinstance(row, model.PlannedInstrument)},
                "COUPLED_HISTORY_PLANNED_SOURCE_ROSTER")
        study["planned_instrument_digests"] = sorted(ref["channels"][name]["source"] for name, _ in joint)

    axes = tuple(bounds.values())
    lag_domain = coupled_lag_posterior.domain(axes, planes, lag_window, budget) if lag_window is not None else None
    law_results, totals, counts, worlds, ages, errors = {}, {}, {}, {}, {}, {}
    exact = radii_zero = physical_radii_zero = True
    for world, spec in sorted(ref["worlds"].items()):
        budget.tick()
        pin = spec["dynamics"]
        if pin not in law_results:
            target, channels, details, attainable = response_for(pin)
            if lag_domain is None:
                row, cell_counts, world_exact = calibrated_proxy_integrals.integrate(
                    axes, planes, target, channels, likelihood, event, withheld, budget,
                    exact_only=exact_only, age_forms=age_forms, future=future, integrated_future=integrated_future,
                    joint_future=joint, unrestricted_joint=joint is not None, coarsen=censored_query is not None,
                    planned=planned_query is not None)
            else:
                row, cell_counts, world_exact = coupled_lag_posterior.integrate(
                    lag_domain, len(axes), target, channels, likelihood, event, withheld, budget,
                    exact_only=exact_only, age_forms=age_forms, future=future, integrated_future=integrated_future)
            age_report, error_report, raw_radii_zero = _response_reports(
                target, channels, row["sensor_error_bounds"], instruments, curve_docs, budget)
            law_results[pin] = row, cell_counts, world_exact, raw_radii_zero, age_report, error_report, details, attainable

        row, cell_counts, world_exact, raw_radii_zero, age_report, error_report, details, attainable = law_results[pin]
        totals[world] = row
        counts[world] = cell_counts
        ages[world] = age_report
        errors[world] = error_report
        radii_zero &= world_exact
        exact &= world_exact and attainable
        physical_radii_zero &= raw_radii_zero
        support_field = "target_support_closure" if world_exact and attainable else "target_support_outer_enclosure"
        worlds[world] = {"dynamics": pin, **details, "evidence": history._wire(row["evidence"]),
                         support_field: [history._wire(piece) for piece in row["support_components"]]}
        if lag_domain is not None:
            for field in ("lag_window_masses", "outside_lag_window_masses"):
                worlds[world][field] = {k: history._wire(v) for k, v in row[field].items()}

        if publish_masses:
            worlds[world].update(event_mass=history._wire(row["event"]), complement_mass=history._wire(row["complement"]))
            if future is not None:
                worlds[world].update(future_reading_event_mass=history._wire(row["future_event"]),
                                     future_reading_complement_mass=history._wire(row["future_complement"]))
            if planned_query is not None:
                worlds[world]["planned_outcome_masses"] = {
                    side: {field: history._wire(row[side + "_" + field]) for field in ("evidence", "event", "complement")}
                    for side in ("inside", "outside")}
            elif censored_query is not None:
                worlds[world]["coarsened_masses"] = {field: history._wire(row["coarsened_" + field])
                                                      for field in ("evidence", "event", "complement")}
            elif joint is not None:
                worlds[world].update(joint_future_reading_event_mass=history._wire(row["joint_future_event"]),
                                     joint_future_reading_complement_mass=history._wire(row["joint_future_complement"]))
            if age_forms is not None:
                worlds[world]["temporal_order_masses"] = {label: history._wire(row[key]) for label, key in
                    (("first-before-second", "order"), ("second-before-first", "reverse_order"), ("equal", "tie"))}

    kind, posteriors = physical._posteriors(totals, priors, withheld, not exact, ordering=q["temporal_order"] if age_forms is not None else None)
    if future is not None:
        kind = _predict_reading(study, totals, priors, posteriors, kind)
    if planned_query is not None:
        _planned_posteriors(study, totals, priors, posteriors, budget)
        if "world_comparison" in q:
            study["planned_world_comparison"] = _planned_world_comparison(q["world_comparison"], totals, budget)
    elif censored_query is not None:
        _coarsened_posteriors(study, totals, priors, posteriors, budget, comparison=q.get("world_comparison"))
    elif joint is not None:
        kind = _predict_reading(study, totals, priors, posteriors, kind, joint=True)
    if lag_domain is not None:
        study.update(coupled_lag_posterior.publish(totals, priors, posteriors, budget))
    if "discrimination_channels" in q:
        uncertain = {world: {name for name, sensor in row["sensor_error_bounds"].items()
                             if sensor["reduction_error"] or sensor["structural_error"]}
                     for world, row in totals.items()}
        study["discrimination"] = history_discrimination.report(q["discrimination_channels"], withheld, likelihood,
                                                               totals, priors, uncertain, budget)
    budget.tick()
    study.update(status="OPEN", result_kind=kind, histories=worlds, cell_counts=counts, posteriors=posteriors,
                  integration_method=("exact-piecewise-linear-calibrated-triangular-integration/v1" if radii_zero else
                                      "integrated-piecewise-linear-calibrated-triangular-envelopes/v1"),
                  effective_sensor_and_target_radii_zero=radii_zero,
                  physical_response_reduction_and_structural_radii_zero=physical_radii_zero,
                  probe_age_bounds_seconds=ages, propagated_error_bounds=errors, measurement_digests=sorted(readings),
                  simulation_digests=sorted(law_results), calibration_digests=sorted({pin for pin, _ in curve_docs.values()}))
    return study
