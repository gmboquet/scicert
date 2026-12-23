"""Fit a mixture of uniform distributions on registered, world-specific chronology windows."""
from ..core.codec import canonical
from ..core.errors import require
from ..numerics import affine_polygon
from ..numerics.rational import rational
from . import affine_history_integrals as affine, calibrated_proxy_integrals as integrals
from . import calibrated_proxy_posterior as calibrated, continuous_history as history, coupled_lag_posterior as lag
from . import coupled_component_posterior
from . import finite_world_measurements as model, physical_history_posterior as physical


CHRONOLOGY_LAW = "world-conditional-lag-mixture/conditionally-independent-triangular-readings/v1"
ORDER_KEYS = tuple(coupled_component_posterior.ORDER_FIELDS)
ORDER_MASS_FIELDS = coupled_component_posterior.ORDER_MASS_FIELDS


def _design(spec, worlds, axes, planes, form, budget):
    model._fields(spec, ("first", "second", "windows", "world_weights"))
    model._inventory(spec["windows"], 1)
    prior, area = affine._prior_domain(axes, planes, budget)
    extent = affine._extent(prior, form, budget)
    windows, components = {}, {}
    for name, record in sorted(spec["windows"].items()):
        budget.tick()
        interval = model._interval(record)
        if interval not in components:
            vertices = lag.restrict(prior, form, extent, interval, budget)
            mass = affine.ONE if vertices is prior else budget.fraction(affine_polygon.integral(vertices, (), budget) / area)
            components[interval] = tuple(vertices), mass
        windows[name] = components[interval]

    weights = {}
    roster = spec["world_weights"]
    require(type(roster) is dict and roster.keys() == worlds.keys(), "COUPLED_CHRONOLOGY_WORLD_ROSTER")
    for world, row in roster.items():
        require(type(row) is dict and row.keys() == windows.keys(), "COUPLED_CHRONOLOGY_WINDOW_ROSTER")
        total = affine.ZERO
        weights[world] = {}
        for name, encoded in row.items():
            weight = rational(encoded, min(256, budget.limits.input_integer_bits))
            require(weight >= 0, "COUPLED_CHRONOLOGY_WINDOW_WEIGHT")
            require(not weight or windows[name][1] > 0, "COUPLED_CHRONOLOGY_NULL_COMPONENT",
                    f"Positive weight on zero-volume window {name} in world {world}")
            weights[world][name] = weight
            total = budget.fraction(total + weight)
        require(total == 1, "COUPLED_CHRONOLOGY_WEIGHT_SUM")
    return prior, area, windows, weights


def _component_masses(windows, area, dimensions, target, sensors, likelihood, event, withheld, budget, *,
                      future=None, joint_future=None, age_forms=None):
    """Integrate fitted and forecast masses under the same draw inside each window."""
    by_polygon, raw, published, forecasts = {}, {}, {}, {}
    prefix = "joint_future" if joint_future is not None else "future" if future is not None else None
    mass_fields = () if prefix is None else (prefix + "_event", prefix + "_complement")
    fields = (*lag.FIELDS, *mass_fields)
    if age_forms is not None:
        fields += ORDER_MASS_FIELDS
    for name, (vertices, prior_mass) in windows.items():
        budget.tick()
        if vertices not in by_polygon:
            if prior_mass:
                masses, _, _ = integrals.integrate_domains(
                    (vertices,), area, dimensions, target, sensors, likelihood, event, withheld, budget,
                    masses_only=True, future=future, integrated_future=future is not None, age_forms=age_forms,
                    joint_future=joint_future, unrestricted_joint=joint_future is not None)
            else:
                masses = dict.fromkeys(fields, history.ZERO)
            fitted = {"prior_mass": history._text_q(prior_mass), **{k: history._wire(masses[k]) for k in lag.FIELDS}}
            forecast = None
            if prefix is not None and prior_mass:
                # This report conditions the uniform prior on the chosen window.
                # The raw quantities used in the mixture still use full prior area.
                forecast = {}
                for key, source in zip(("evidence", "event", "complement"), ("evidence", *mass_fields), strict=True):
                    lo, hi = masses[source]
                    forecast[key] = history._wire((budget.fraction(lo / prior_mass), budget.fraction(hi / prior_mass)))
            by_polygon[vertices] = masses, fitted, forecast
        raw[name], published[name], forecast = by_polygon[vertices]
        if prefix is not None:
            forecasts[name] = forecast
    report = {"component_masses": published}
    if age_forms is not None:
        report["component_order_masses"] = {
            name: {field: history._wire(masses[field]) for field in ORDER_MASS_FIELDS}
            for name, masses in raw.items()}
    if prefix is not None:
        report["component_" + prefix + "_reading_masses"] = forecasts
    return raw, report


def _full_sensor_errors(prior, dimensions, target, sensors, budget):
    errors = {}
    zero_radii = target.reduction_error == target.structural_error == 0
    for name, (response, curve) in sensors.items():
        form = integrals._form(response, dimensions)
        _, errors[name] = integrals._segments(response, curve, form, prior, budget)
        zero_radii &= errors[name]["reduction_error"] == errors[name]["structural_error"] == 0
    return errors, zero_radii


def _world_masses(weights, windows, components, budget):
    result = dict.fromkeys(next(iter(components.values())), history.ZERO)
    for name, weight in weights.items():
        if weight:
            # Named windows represent separate component draws, including when
            # their regions overlap or coincide.
            scale = budget.fraction(weight / windows[name][1])
            for key, band in components[name].items():
                result[key] = history._add(result[key], history._scale(band, scale))
    return result


def _posteriors(totals, priors, budget):
    reports, world_hulls = {}, dict.fromkeys(totals)
    singleton = True
    for name, prior in priors.items():
        weighted = {}
        masses = dict.fromkeys(lag.FIELDS, history.ZERO)
        for world, weight in prior.items():
            budget.tick()
            for key in masses:
                part = history._scale(totals[world][key], weight)
                masses[key] = history._add(masses[key], part)
                if key == "evidence":
                    weighted[world] = part
        evidence = masses["evidence"]
        report = {"prior": {w: history._text_q(v) for w, v in prior.items()}, "evidence": history._wire(evidence),
                  "target_event_probability": None, "world_probabilities": None}
        if evidence[0] > 0:
            target = history._probability(masses["event"], masses["complement"])
            singleton &= evidence[0] == evidence[1] and target[0] == target[1]
            probabilities = {}
            for world, part in weighted.items():
                # Remove this world's own lower and upper contribution before
                # taking the ratio against the other worlds' evidence.
                other = budget.fraction(evidence[0] - part[0]), budget.fraction(evidence[1] - part[1])
                bounds = history._probability(part, other)
                singleton &= bounds[0] == bounds[1]
                world_hulls[world] = history._hull(world_hulls[world], bounds)
                probabilities[world] = history._wire(bounds)
            report.update(status="BOUNDED", target_event_probability=history._wire(target),
                          world_probabilities=probabilities)
        else:
            report["status"] = "ZERO_EVIDENCE" if evidence[1] == 0 else "POSITIVE_NORMALIZER_UNRESOLVED"
        reports[name] = report

    statuses = {r["status"] for r in reports.values()}
    if statuses == {"BOUNDED"}:
        kind = "exact-posterior-quantities" if singleton else "outer-enclosure"
        hull = {w: history._wire(v) for w, v in world_hulls.items()}
    else:
        hull = None
        if statuses == {"ZERO_EVIDENCE"}:
            kind = "zero-evidence"
        elif "BOUNDED" in statuses:
            kind = "partially-defined-posterior"
        else:
            kind = "unresolved"
    return reports, kind, hull


def _publish_order_probabilities(totals, priors, reports, budget):
    fields = ("temporal_order_probability", "reverse_temporal_order_probability", "temporal_tie_probability")
    for scenario, prior in priors.items():
        report = reports[scenario]
        report.update(dict.fromkeys(fields))
        if report["status"] != "BOUNDED":
            continue
        for direction, field in zip(ORDER_KEYS, fields, strict=True):
            part = complement = history.ZERO
            for world, weight in prior.items():
                budget.tick()
                part = history._add(part, history._scale(totals[world][direction], weight))
                complement = history._add(complement, history._scale(totals[world][direction + "_complement"], weight))
            report[field] = history._wire(history._probability(part, complement))


def _world_target_bounds(totals, budget):
    """Bound the target within each history and over arbitrary world weights."""
    reports, probabilities, family = {}, [], None
    left = right = None
    for world, row in sorted(totals.items()):
        budget.tick()
        evidence = row["evidence"]
        probability = None
        if evidence[0] > 0:
            status = "BOUNDED"
            probability = history._probability(row["event"], row["complement"])
            family = history._hull(family, probability)
            if left is None or probability[1] < left[0]:
                left = probability[1], world
            if right is None or probability[0] > right[0]:
                right = probability[0], world
        elif evidence[1] == 0:
            status = "ZERO_EVIDENCE"
        else:
            status = "POSITIVE_NORMALIZER_UNRESOLVED"
            family = (affine.ZERO, affine.ONE)
        reports[world] = {"status": status, "target_event_probability": history._wire(probability)}
        probabilities.append(probability)
    kind = coupled_component_posterior._result_kind(probabilities, reports)
    if left is None:
        family = None
    lower, witnesses = [], None
    if left is not None and left[0] <= right[0]:
        # The true ratios of these positive worlds enclose this interval. Blending
        # their priors before fitting attains each point with the same physical law.
        lower = [history._wire((left[0], right[0]))]
        witnesses = {"lower": left[1], "upper": right[1]}
    enclosing = [] if kind == "zero-evidence" else None if family is None else [history._wire(family)]
    exact = lower == enclosing
    range_status = kind if enclosing is None or kind == "zero-evidence" else "exact" if exact else "bounded"
    return {"world_target_posteriors": reports, "world_target_result_kind": kind,
            "target_event_probability_over_world_mixtures": history._wire(family),
            "world_mixture_target_result_kind": "outer-enclosure" if family is not None else kind,
            "world_mixture_probability_range": {"attainable_lower_bound": lower,
                                                "attainable_upper_bound": enclosing, "exact": exact},
            "world_mixture_range_witnesses": witnesses, "world_mixture_range_status": range_status}


def condition_study(q, ref, observations, bounds, readings, curve_docs, document, response_for, budget, lag_form,
                    *, publish_modes=False, clock_forms=None):
    """Fit the registered instruments on each normalized component and mix before conditioning."""
    require(q["law"] == CHRONOLOGY_LAW, "UNSUPPORTED_PHYSICAL_POSTERIOR_LAW")
    study, planes, priors, likelihood, event = physical._conditioning(q, ref, observations, bounds, budget)
    future = calibrated.register_future_reading(study, q, ref, curve_docs, likelihood, budget)
    axes = tuple(bounds.values())
    prior, area, windows, weights = _design(q["chronology_prior"], ref["worlds"], axes, planes, lag_form, budget)
    selected = q.get("chronology_component")
    labels = windows if publish_modes else (selected,)
    compared_components = {key: {} for key in labels if key is not None}
    instruments = study["instruments"]
    for name, (pin, _) in curve_docs.items():
        reading = document(ref["channels"][name]["source"])
        instruments[name].update(calibration_digest=pin, registered_unit=ref["channels"][name]["unit"],
                                 original_reading_unit=reading["unit"], original_absolute_error=reading["absolute_error"])
    joint_future = None
    if "joint_future_readings" in q:
        joint_future = calibrated._register_joint(
            study, q["joint_future_readings"], q["withheld_channels"], likelihood, budget)

    cache, totals, worlds, ages, errors = {}, {}, {}, {}, {}
    effective_zero = physical_zero = True
    report_bytes = 0
    for world, record in sorted(ref["worlds"].items()):
        budget.tick()
        pin = record["dynamics"]
        if pin not in cache:
            target, sensors, details, _ = response_for(pin)
            sensor_errors, zero = _full_sensor_errors(prior, len(axes), target, sensors, budget)
            age_report, error_report, raw_zero = calibrated._response_reports(
                target, sensors, sensor_errors, instruments, curve_docs, budget)
            raw, component_report = _component_masses(windows, area, len(axes), target, sensors, likelihood,
                                                      event, q["withheld_channels"], budget, future=future,
                                                      joint_future=joint_future, age_forms=clock_forms)
            cache[pin] = raw, {"dynamics": pin, **details, **component_report}, age_report, error_report
            effective_zero &= zero
            physical_zero &= raw_zero
        raw, common, age_report, error_report = cache[pin]
        ages[world] = age_report
        errors[world] = error_report
        masses = totals[world] = _world_masses(weights[world], windows, raw, budget)
        for key, by_world in compared_components.items():
            budget.tick()
            by_world[world] = coupled_component_posterior.world_masses(
                weights[world][key], windows[key][1], raw[key], masses["evidence"], budget)
        worlds[world] = {**common, "evidence": history._wire(masses["evidence"]), "event_mass": history._wire(masses["event"]),
                         "complement_mass": history._wire(masses["complement"])}
        if future is not None:
            worlds[world].update(future_reading_event_mass=history._wire(masses["future_event"]),
                                 future_reading_complement_mass=history._wire(masses["future_complement"]))
        if joint_future is not None:
            worlds[world].update(joint_future_reading_event_mass=history._wire(masses["joint_future_event"]),
                                 joint_future_reading_complement_mass=history._wire(masses["joint_future_complement"]))
        report_bytes += len(canonical(worlds[world], budget.limits))
        require(report_bytes <= budget.limits.bytes, "BYTE_LIMIT", "Chronology mixture world reports")

    reports, kind, world_hulls = _posteriors(totals, priors, budget)
    if clock_forms is not None:
        _publish_order_probabilities(totals, priors, reports, budget)
    if future is not None:
        kind = calibrated._predict_reading(study, totals, priors, reports, kind)
    if joint_future is not None:
        kind = calibrated._predict_reading(study, totals, priors, reports, kind, joint=True)
    if selected is not None:
        study.update(coupled_component_posterior.publish(selected, compared_components[selected], priors, reports, budget))
    if publish_modes:
        study.update(coupled_component_posterior.publish_roster(
            q["chronology_prior"]["windows"], compared_components, priors, reports, budget))
        if clock_forms is not None:
            study.update(coupled_component_posterior.publish_orders(compared_components, priors, reports, budget))
        if future is not None:
            study.update(coupled_component_posterior.publish_forecasts(compared_components, priors, reports, budget))
            study.update(_world_target_bounds(totals, budget))
    study.update(status="OPEN", result_kind=kind, histories=worlds, posteriors=reports,
                 target_event_probability_over_priors=physical.probability_across_priors(reports),
                 world_probabilities_over_priors=world_hulls, probe_age_bounds_seconds=ages, propagated_error_bounds=errors,
                 effective_sensor_and_target_radii_zero=effective_zero,
                 physical_response_reduction_and_structural_radii_zero=physical_zero,
                 measurement_digests=sorted(readings), simulation_digests=sorted(cache),
                 calibration_digests=sorted({pin for pin, _ in curve_docs.values()}))
    return study
