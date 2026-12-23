"""Integrate an archive and physical-history mixture on original shared dated cells."""
from scicert.core.budget import Budget, Limits
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.evidence import affine_history_integrals as affine, calibrated_proxy_history as calibrated
from scicert.evidence import calibrated_originals, calibrated_proxy_posterior
from scicert.evidence import calibrated_proxy_integrals, chronology_proxy, continuous_history as history, coupled_history
from scicert.evidence import finite_world_measurements as models, joint_chronology as chronology
from scicert.evidence import physical_history_posterior as physical
from scicert.numerics import affine_polygon as polygon, chronology_projection, closed_intervals, continuous_forward
from scicert.numerics.rational import rational
from scicert.packages.evidence import original_bytes

from . import calibrated_stratigraphic_history, stratigraphic_calendar, stratigraphic_clock
from . import stratigraphic_closed_reading_support as closed_support
from . import stratigraphic_evidence_comparison as comparison
from . import stratigraphic_identification as field
from . import stratigraphic_joint_forecast as joint_forecast
from . import stratigraphic_prior_sensitivity as sensitivity
from . import stratigraphic_reading_update as reading_update

REQUEST = "scicert-stratigraphic-history-posterior-request/1"
RESULT = "scicert-stratigraphic-history-posterior-result/1"
COUPLED_REQUEST = "scicert-stratigraphic-history-posterior-request/2"
COUPLED_RESULT = "scicert-stratigraphic-history-posterior-result/2"
LAW = "uniform-physical-prior/hard-dated-bands/conditionally-independent-triangular-proxies/v1"


def _priors(raw, roster):
    models._inventory(raw, 1)
    scenarios = {}
    for name, declaration in sorted(raw.items()):
        require(type(declaration) is dict and declaration.keys() == roster.keys(),
                "STRATIGRAPHIC_POSTERIOR_PRIOR_ARCHIVES")
        weights = {}
        for archive, worlds in roster.items():
            values = declaration[archive]
            require(type(values) is dict and values.keys() == worlds.keys(), "STRATIGRAPHIC_POSTERIOR_PRIOR_WORLDS")
            weights.update({(archive, world): rational(q, 256) for world, q in values.items()})
        require(all(q >= 0 for q in weights.values()) and sum(weights.values()) == 1,
                "STRATIGRAPHIC_POSTERIOR_PRIOR_MASS")
        scenarios[name] = weights
    return scenarios


def _nested(pairs):
    result = {}
    for (archive, world), value in pairs.items():
        result.setdefault(archive, {})[world] = value
    return result


def _domains(archive, base, axes, order, include_heldout, budget):
    def restrict(vertices, rows):
        labelled = chronology_projection.lift_rows(axes, rows, order, budget)
        for (a, b), upper in labelled.values():
            vertices = polygon.clip(vertices, (upper, -a, -b), budget)
        return vertices

    fitted, combined, support = [], [], []
    for cell in archive["affine_cells"]:
        fit = restrict(base, cell["fit_rows"])
        area = polygon.integral(fit, (), budget)
        area_withheld = None
        if area:
            fitted.append(fit)
        if include_heldout:
            both = restrict(fit, cell["withheld_rows"])
            area_withheld = polygon.integral(both, (), budget)
            if area_withheld:
                combined.append(both)
        support.append((cell["calibration_cell"], area, area_withheld))
    return fitted, combined, support


def _age_forms(request, events, sections, axes, parameter_order):
    if request is None:
        return None
    models._fields(request, ("first", "second"))
    names = [chronology._id(request[k]) for k in ("first", "second")]
    require(names[0] != names[1] and all(name in events for name in names), "STRATIGRAPHIC_POSTERIOR_ORDER")
    forms = []
    for name in names:
        base, slope = chronology._age(events[name], sections)
        # Years BP increase backward in time. The integrator orders forward-time responses.
        forms.append((-base, *(-slope if axis == parameter_order[1] else affine.ZERO for axis in axes)))
    return forms


def _masses(row, ordering):
    report = {"event_mass": history._wire(row["event"]), "complement_mass": history._wire(row["complement"])}
    if ordering is not None:
        directions = (("first-before-second", "order"), ("second-before-first", "reverse_order"), ("equal", "tie"))
        report["temporal_order_masses"] = {label: history._wire(row[key]) for label, key in directions}
        report["temporal_order_complement_masses"] = {
            label: history._wire(row[key + "_complement"]) for label, key in directions}
    return report


def _forecast_masses(row):
    return {"future_reading_event_mass": history._wire(row["future_event"]),
            "future_reading_complement_mass": history._wire(row["future_complement"])}


def _publish_forecast(phase, query, totals, priors, posteriors):
    probabilities = calibrated_proxy_posterior.future_probabilities(totals, priors, posteriors)
    phase["future_reading"] = query
    phase["future_reading_probabilities_by_prior"] = {name: history._wire(band) for name, band in probabilities.items()}
    defined = tuple(probabilities.values())
    if not defined or any(band is None for band in defined):
        phase.update(future_reading_probability_over_priors=None, future_reading_result_kind="unresolved")
        return
    phase["future_reading_probability_over_priors"] = history._wire(
        (min(lo for lo, _ in defined), max(hi for _, hi in defined)))
    phase["future_reading_result_kind"] = (
        "exact-posterior-quantities" if all(lo == hi for lo, hi in defined) else "outer-enclosure")


def _sensor_errors(row, name, trace, budget):
    sensor = row["sensor_error_bounds"].get(name, {})
    output = {key: history._text_q(v) for key, v in sensor.items()}
    if trace is not None and sensor:
        for key in ("solver_error", "chronology_error"):
            radius = closed_intervals.endpoint(trace["channels"][name][key])
            output[key] = history._text_q(budget.fraction(sensor["max_abs_slope"] * radius))
    return output


def _archive(q, wrapper, dated, sections, events, parameter_order, document, budget, event, *, has_heldout,
             calendar_window, released_reading, reading_after_selected_dates, diagnose_batch_conflict,
             check_closed_support, project_closed_target, compare_closed_target):
    ref, target_type, readings, bounds, reading_pins, curves = calibrated.read_study(
        wrapper, q["target_id"], document, budget)
    axes = tuple(bounds)
    require(set(axes) == set(parameter_order), "UNSUPPORTED_STRATIGRAPHIC_POSTERIOR_AXES",
            "The calibrated posterior admits the two original calibration and deposition axes")
    stratigraphic_clock.bind_probes(ref, q["chronology"], sections, events, parameter_order,
                                   q["target_event"], q["channel_events"])
    withheld = q["withheld_channels"]
    likelihood, instruments = physical.reading_likelihood(ref, readings, withheld, budget)
    forecast_registration = {}
    forecast = calibrated_proxy_posterior.register_future_reading(forecast_registration, q, ref, curves, likelihood, budget)
    joint_future = None
    if joint_forecast.FIELD in q:
        registered, joint_future = joint_forecast.register(q[joint_forecast.FIELD], q, ref, curves, likelihood, budget)
        forecast_registration[joint_forecast.FIELD] = registered
    planes = physical._prior_planes(ref, bounds)
    base, area = affine._prior_domain(tuple(bounds.values()), planes, budget)
    fit, combined, cell_areas = _domains(dated, base, axes, parameter_order, has_heldout, budget)
    closed_priors = (closed_support.dated_priors(ref, bounds, dated, parameter_order, reading_after_selected_dates, budget)
                     if check_closed_support or project_closed_target else None)
    age_forms = _age_forms(q.get("temporal_order"), events, sections, axes, parameter_order)
    calendar_age = (stratigraphic_calendar.age_profile(calendar_window, events, sections, axes, parameter_order)
                    if calendar_window is not None else None)
    calendar_fit, calendar_update = None, None
    if calendar_age is not None and q[stratigraphic_calendar.FIELD].get("include_target", False):
        calendar_fit = stratigraphic_calendar.restricted_domains(fit, calendar_age, budget)
        calendar_update = stratigraphic_calendar.restricted_domains(combined, calendar_age, budget)

    cache, fit_totals, heldout_totals, update_totals, world_reports, traces = {}, {}, {}, {}, {}, {}
    comparisons = {}
    support_reports = {}
    trace_bytes = 0
    exact, checked_exact = True, True
    for name, world in sorted(ref["worlds"].items()):
        budget.tick()
        pin = world["dynamics"]
        if pin not in cache:
            target, sensors, trace = calibrated_stratigraphic_history._responses(
                q, document(pin), ref, bounds, readings, curves, target_type, budget)
            zero_defect = True
            if trace is not None:
                trace_bytes += len(canonical(trace, budget.limits))
                require(trace_bytes <= budget.limits.bytes, "BYTE_LIMIT", "Archive coupled ODE traces")
                traces[pin] = trace
                zero_defect = all(stage["defect_slope_bound"] == "0/1" for stage in trace["mesh"])
            args = (area, len(axes), target, sensors, likelihood, event, withheld, budget)
            totals, counts, fit_radii_zero = calibrated_proxy_integrals.integrate_domains(
                fit, *args, age_forms=age_forms, future=forecast, integrated_future=True, joint_future=joint_future)
            if calendar_age is not None:
                stratigraphic_calendar.add_masses(
                    totals, fit, calendar_fit, area, sensors, likelihood, withheld, calendar_age, target, event, budget)
            fit_exact = fit_radii_zero and zero_defect
            report = {"dynamics": pin, "evidence": history._wire(totals["evidence"]), "cells": counts,
                      "target_reduction_error": history._text_q(target.reduction_error),
                      "target_structural_discrepancy": history._text_q(target.structural_error),
                      "target_support_closure" if fit_exact else "target_support_outer_enclosure":
                          [history._wire(piece) for piece in totals["support_components"]],
                      "channels": {key: {"calibration": curves[key][0],
                                         "physical_input_reduction_error": history._text_q(response.reduction_error),
                                         "physical_input_structural_discrepancy": history._text_q(response.structural_error),
                                         "calibration_output_discrepancy": history._text_q(curve.discrepancy),
                                         "on_dated_support": _sensor_errors(totals, key, trace, budget)}
                                   for key, (response, curve) in sorted(sensors.items())}}
            if forecast is not None:
                report.update(_forecast_masses(totals))
            if joint_future is not None:
                report.update(joint_forecast.masses(totals))
            if trace is not None:
                report.update(_masses(totals, age_forms), euler_path_solves_registered_equations=zero_defect,
                              effective_sensor_and_target_radii_zero=fit_radii_zero,
                              target_solver_error=trace["target"]["solver_error"],
                              target_chronology_error=trace["target"]["chronology_error"])
                for channel, sensor in report["channels"].items():
                    sensor.update(physical_input_solver_error=trace["channels"][channel]["solver_error"],
                                  physical_input_chronology_error=trace["channels"][channel]["chronology_error"])
            checked, val_exact = None, True
            if has_heldout:
                checked, validation_counts, val_radii_zero = calibrated_proxy_integrals.integrate_domains(
                    combined, *args, age_forms=age_forms, future=forecast, integrated_future=True, joint_future=joint_future)
                if calendar_age is not None:
                    stratigraphic_calendar.add_masses(
                        checked, combined, calendar_update, area, sensors, likelihood, withheld, calendar_age,
                        target, event, budget)
                val_exact = val_radii_zero and zero_defect
                report["heldout_evidence"] = history._wire(checked["evidence"])
                report["heldout_cells"] = validation_counts
                if forecast is not None:
                    report.update({"heldout_" + field: mass for field, mass in _forecast_masses(checked).items()})
                if joint_future is not None:
                    report.update({"heldout_" + key: mass for key, mass in joint_forecast.masses(checked).items()})
                if trace is not None:
                    report.update({"heldout_" + key: v for key, v in _masses(checked, age_forms).items()})
                    report["heldout_effective_sensor_and_target_radii_zero"] = val_radii_zero
                    for channel, sensor in report["channels"].items():
                        sensor["heldout_on_dated_support"] = _sensor_errors(checked, channel, trace, budget)
            update, comparison, support = None, None, None
            if released_reading is not None:
                regions = combined if reading_after_selected_dates else fit
                update = reading_update.condition(released_reading, likelihood, sensors, regions, area, axes, target,
                                                  event, budget)
                if diagnose_batch_conflict:
                    comparison = reading_update.compare(released_reading, likelihood, sensors, regions, area, axes,
                                                        target, event, budget)
                if closed_priors is not None:
                    support = closed_support.evaluate(released_reading, likelihood, sensors, closed_priors, budget,
                                                      target=target if project_closed_target else None,
                                                      compare_target=compare_closed_target)
            cache[pin] = totals, checked, update, comparison, support, report, fit_exact, val_exact
        totals, checked, update, comparison, support, world_reports[name], fit_exact, val_exact = cache[pin]
        fit_totals[name] = totals
        if has_heldout:
            heldout_totals[name] = checked
        if update is not None:
            update_totals[name] = update
        if comparison is not None:
            comparisons[name] = comparison
        if support is not None:
            support_reports[name] = support
        exact &= fit_exact
        checked_exact &= val_exact

    return {
        "coordinate": ref["target_coordinate"], "instruments": instruments,
        "measurements": sorted(reading_pins), "simulation_laws": sorted(cache), **forecast_registration,
        "fit": fit_totals, "heldout": heldout_totals, "reading_update": update_totals,
        "reading_comparisons": comparisons,
        "reading_support_reports": support_reports,
        "exact": exact, "heldout_exact": checked_exact,
        "world_reports": world_reports, "physical_prior_area": history._text_q(area), "nuisance_axes": list(axes),
        **({"ode_traces": traces, "physical_model": wrapper["physical_model"],
            "calibrations": wrapper["calibrations"]} if q["format"] == COUPLED_REQUEST else {}),
        "dated_cells": [{"calibration_cell": i, "prior_mass_with_fit_dates": history._text_q(budget.fraction(a / area)),
                         **({"prior_mass_with_heldout_dates": history._text_q(budget.fraction(b / area))}
                            if b is not None else {})}
                        for i, a, b in cell_areas],
    }


def _weighted_evidence(totals, prior, *, archive=None, inside=True):
    result = history.ZERO
    for key, row in totals.items():
        if archive is None or (key[0] == archive) == inside:
            result = history._add(result, history._scale(row["evidence"], prior[key]))
    return result


def _summarize(totals, priors, archives, withheld, exact, ordering):
    kind, reports = physical._posteriors(totals, priors, withheld, not exact, ordering=ordering)
    for key, report in reports.items():
        prior = priors[key]
        report["prior"] = _nested(report["prior"])
        probabilities = report.pop("history_probabilities")
        report["archive_and_world_probabilities"] = _nested(probabilities) if probabilities is not None else None
        report["archive_probabilities"] = None if probabilities is None else {
            name: history._wire(history._probability(_weighted_evidence(totals, prior, archive=name),
                                                    _weighted_evidence(totals, prior, archive=name, inside=False)))
            for name in archives}
    return kind, reports


def _across_priors(phase, posteriors, ordering):
    phase["target_event_probability_over_priors"] = physical.probability_across_priors(posteriors)
    if ordering is not None:
        hulls = {label: physical.probability_across_priors(posteriors, field)
                 for label, field in coupled_history.ORDER_FIELDS}
        phase["temporal_order_probabilities_over_priors"] = hulls if all(v is not None for v in hulls.values()) else None
        relation = next((label for label, band in hulls.items() if band == ["1/1", "1/1"]), None)
        phase["temporal_order"] = {**ordering, "almost_sure_relation": relation,
                                   "direction_established": relation in ("first-before-second", "second-before-first")}


def _finish(result, q, dated, archive_reports, priors, fitted, checked, exact, checked_exact, budget, prior_family):
    withheld, ordering = q["withheld_channels"], q.get("temporal_order")
    kind, posteriors = _summarize(fitted, priors, archive_reports, withheld, exact, ordering)
    coupled = q["format"] == COUPLED_REQUEST
    numeric_exact = exact
    if coupled:
        numeric_exact = all(w["effective_sensor_and_target_radii_zero"] for a in archive_reports.values()
                            for w in a["world_reports"].values())
        result["effective_sensor_and_target_radii_zero"] = numeric_exact
        _across_priors(result, posteriors, ordering)
        if stratigraphic_calendar.FIELD in q:
            stratigraphic_calendar.publish(result, q[stratigraphic_calendar.FIELD], fitted, priors, posteriors, budget)
    if prior_family is not None:
        sensitivity.publish(result, prior_family, q[sensitivity.FIELD], fitted, priors, budget)
    if "future_reading" in q:
        _publish_forecast(result, q["future_reading"], fitted, priors, posteriors)
    if joint_forecast.FIELD in q:
        _publish_joint_forecast(result, q, fitted, priors, posteriors, budget, prior_family)
    result.update(status="OPEN", result_kind=kind, archives=archive_reports, posteriors=posteriors,
                  integration_method=("exact-rational-polygon-integrals/v1" if numeric_exact else
                                      "rational-polygon-integrals-of-triangular-envelopes/v1"),
                  integration_quadrature_error="0/1", dated_controls=dated["controls"])
    if ordering is not None and not coupled:
        relation = next((relation for key, relation in (
            ("temporal_order_probability", "first-before-second"),
            ("reverse_temporal_order_probability", "second-before-first"), ("temporal_tie_probability", "equal"))
            if all(p["status"] == "BOUNDED" and p[key] == ["1/1", "1/1"] for p in posteriors.values())), None)
        result["temporal_order"] = {**ordering, "almost_sure_relation": relation,
                                    "direction_established": relation in ("first-before-second", "second-before-first")}
    if checked:
        validation_kind, validation = _summarize(checked, priors, archive_reports, withheld, checked_exact, ordering)
        for scenario, report in validation.items():
            lo, hi = _weighted_evidence(fitted, priors[scenario])
            lower, upper = _weighted_evidence(checked, priors[scenario])
            report["joint_heldout_date_band_probability_under_fit"] = (
                history._wire((budget.fraction(lower / hi), min(1, budget.fraction(upper / lo)))) if lo > 0 else None)
        result["heldout_validation"] = {"result_kind": validation_kind, "posteriors": validation,
                                        "controls": dated["selected_heldout_controls"],
                                        "date_band_probability_enclosed": not exact or not checked_exact}
        if coupled:
            phase = result["heldout_validation"]
            # This is a prediction under the fitted law. A held-out control can
            # have predicted probability zero and still have a defined score.
            date_probabilities = [r["joint_heldout_date_band_probability_under_fit"] for r in validation.values()]
            phase["joint_heldout_date_band_probability_over_priors"] = None
            if all(b is not None for b in date_probabilities):
                endpoints = [tuple(map(closed_intervals.endpoint, band)) for band in date_probabilities]
                phase["joint_heldout_date_band_probability_over_priors"] = history._wire(
                    (min(lo for lo, _ in endpoints), max(hi for _, hi in endpoints)))
            phase["effective_sensor_and_target_radii_zero"] = all(
                w["heldout_effective_sensor_and_target_radii_zero"] for a in archive_reports.values()
                for w in a["world_reports"].values())
            _across_priors(phase, validation, ordering)
            if stratigraphic_calendar.FIELD in q:
                stratigraphic_calendar.publish(phase, q[stratigraphic_calendar.FIELD], checked, priors, validation, budget)
            if prior_family is not None:
                sensitivity.publish(phase, prior_family, q[sensitivity.FIELD], checked, priors, budget)
            if "future_reading" in q:
                _publish_forecast(phase, q["future_reading"], checked, priors, validation)
            if joint_forecast.FIELD in q:
                _publish_joint_forecast(phase, q, checked, priors, validation, budget, prior_family)


def _publish_joint_forecast(phase, request, totals, priors, posteriors, budget, prior_family):
    query = request[joint_forecast.FIELD]
    joint_forecast.publish(phase, query, totals, priors, posteriors)
    if query.get(joint_forecast.INCLUDE_FAMILY, False):
        joint_forecast.publish_family(phase, request[sensitivity.FIELD], prior_family, totals, priors, budget)


def evaluate_source(value, store, request, *, budget=None, released_control=None, released_reading=None,
                    retain_reading_modes=False, retain_reading_prior_sensitivity=False,
                    reading_after_selected_dates=False, diagnose_batch_conflict=False,
                    check_closed_support=False, project_closed_target=False, compare_closed_target=False,
                    closed_support_certificates=None):
    """Open a complete archive roster under an adopted original two-axis statistical model."""
    budget = budget or Budget(Limits(input_integer_bits=256, arithmetic_bits=8192))
    q = decode(request, chronology.LIMITS)
    coupled = type(q) is dict and q.get("format") == COUPLED_REQUEST
    method_key = "steps" if coupled else "trajectory_reduction"
    fields = {"format", "chronology", "models", "target_event", "target_id", "channel_events",
              method_key, "law", "history_priors", "target_interval", "withheld_channels"}
    optional = {"heldout_controls", "temporal_order"}
    if coupled:
        optional.update((stratigraphic_calendar.FIELD, sensitivity.FIELD, "future_reading", joint_forecast.FIELD,
                         comparison.FIELD))
    models._fields(q, fields | (optional & q.keys()) if type(q) is dict else fields)
    require(q["format"] in (REQUEST, COUPLED_REQUEST) and q["chronology"] == value["chronology_digest"]
            and q["models"] == value["models_digest"]
            and all(q[k] == value[k] for k in ("target_event", "target_id")), "STRATIGRAPHIC_POSTERIOR_REQUEST")
    require(q["law"] == LAW, "UNSUPPORTED_STRATIGRAPHIC_POSTERIOR_LAW")
    if coupled:
        require(type(q["steps"]) is int and 1 <= q["steps"] <= 4096, "COUPLED_HISTORY_STEP_COUNT")
    else:
        require(q["trajectory_reduction"] in (continuous_forward.ORIGIN_REDUCTION, continuous_forward.CENTERED_REDUCTION),
                "UNSUPPORTED_CONTINUOUS_FORWARD_REDUCTION")
    require(all(type(q[k]) is (list if k == "heldout_controls" else dict) for k in optional & q.keys()),
            "STRATIGRAPHIC_POSTERIOR_REQUEST")
    if released_control is not None:
        require(type(released_control) is tuple and len(released_control) == 2 and "heldout_controls" not in q,
                "STRATIGRAPHIC_POSTERIOR_HELDOUT_SELECTION")
        chronology._id(released_control[0])
    has_heldout = released_control is not None or "heldout_controls" in q
    reading_options = (retain_reading_modes, retain_reading_prior_sensitivity, reading_after_selected_dates,
                       diagnose_batch_conflict, check_closed_support, project_closed_target, compare_closed_target)
    require(all(type(flag) is bool for flag in reading_options)
            and (released_reading is not None or not any(reading_options)), reading_update.ERROR)
    project_closed_target = project_closed_target or compare_closed_target
    if released_reading is not None:
        released_reading = reading_update.read_request(
            q, released_reading, reading_after_selected_dates, released_control, coupled)
        require(not diagnose_batch_conflict or len(released_reading) > 1, reading_update.ERROR)
    event = chronology._interval(q["target_interval"])
    calendar_window = stratigraphic_calendar.read_window(q)
    prior_family = sensitivity.read_query(q)
    joint_window = joint_forecast.read(q)
    comparison_pair = comparison.read(q)
    require(not retain_reading_prior_sensitivity or prior_family is not None, sensitivity.BINDING)
    reader = calibrated_originals.BoundedOriginals(store, budget, diagnostic="STRATIGRAPHIC_POSTERIOR") if coupled else None
    opened = reader.opened if reader is not None else set()

    def original(pin):
        if reader is not None:
            return reader.original(pin)
        budget.tick()
        data = original_bytes(store, pin, error_code="STRATIGRAPHIC_POSTERIOR_ORIGINAL", nonempty=True)
        opened.add(pin)
        return data

    def document(pin):
        return reader.document(pin) if reader is not None else decode(original(pin), budget.limits)

    base = {"format": COUPLED_RESULT if coupled else RESULT,
            "request_sha256": raw_digest(request), "chronology": q["chronology"],
            "models": q["models"], "target_event": q["target_event"], "target_id": q["target_id"],
            "target_interval": q["target_interval"], "law": LAW, method_key: q[method_key],
            "withheld_channels": q["withheld_channels"], "withheld_observations_used_in_likelihood": False,
            "conditional_on_submitted_history_family": True, "discrepancy_probability_law_assumed": False,
            "empirical_prior_or_likelihood_validity_established": False,
            "causal_identification_established": False, "training_reward_eligible": False, "kernel_checked": False}
    if coupled:
        base.update(solver_method=coupled_history.METHOD, target_event_probability_over_priors=None,
                    support_measure="original-uniform-physical-prior-restricted-to-positive-area-dated-cells",
                    hard_set_attainment_evaluated=False)
        if "temporal_order" in q:
            base["temporal_order_probabilities_over_priors"] = None
        if calendar_window is not None:
            base.update({stratigraphic_calendar.FIELD: q[stratigraphic_calendar.FIELD],
                         stratigraphic_calendar.NAMED: None, stratigraphic_calendar.PROBABILITY: None})
            if q[stratigraphic_calendar.FIELD].get("include_target", False):
                base.update({stratigraphic_calendar.TARGET_NAMED: None, stratigraphic_calendar.JOINT: None,
                             stratigraphic_calendar.CONDITIONAL: None})
            if q[stratigraphic_calendar.FIELD].get("retain_modes", False):
                base.update({stratigraphic_calendar.MODE_NAMED: None, stratigraphic_calendar.ARCHIVE_MODES: None,
                             stratigraphic_calendar.WORLD_MODES: None})
    if prior_family is not None:
        base[sensitivity.FIELD] = {"law": sensitivity.LAW, "registration": q[sensitivity.FIELD], "vertices": None}
        base[sensitivity.HULL] = None
        if q[sensitivity.FIELD].get(sensitivity.RETAIN_MODES, False):
            base.update({sensitivity.MODE_VERTICES: None, sensitivity.ARCHIVES: None, sensitivity.WORLDS: None,
                         sensitivity.MODE_KIND: "unresolved"})
    if "future_reading" in q:
        base.update(future_reading=q["future_reading"], future_reading_probabilities_by_prior=None,
                    future_reading_probability_over_priors=None, future_reading_result_kind="unresolved")
    if joint_window is not None:
        base.update({joint_forecast.FIELD: joint_window, joint_forecast.NAMED: None,
                     joint_forecast.HULL: None, joint_forecast.KIND: "unresolved"})
        if joint_window.get(joint_forecast.INCLUDE_FAMILY, False):
            base.update({joint_forecast.FAMILY: {**base[sensitivity.FIELD]}, joint_forecast.FAMILY_HULL: None,
                         joint_forecast.FAMILY_KIND: "unresolved"})
    if comparison_pair is not None:
        base[comparison.FIELD] = q[comparison.FIELD]
    result = dict(base)
    scope = history._budget.set(budget)
    try:
        if reader is not None:
            dated, sections, events = chronology_proxy._bounded_chronology(
                reader, q["chronology"], selected_heldout=q.get("heldout_controls"), released_control=released_control)
        else:
            dated, sections, events = chronology_proxy._chronology(original, original(q["chronology"]),
                                                                  selected_heldout=q.get("heldout_controls"),
                                                                  released_control=released_control, include_cell_rows=True)
        roster = field._models(document(q["models"]), sections)
        reports, fitted, checked, updated, worlds = {}, {}, {}, {}, {}
        comparisons, release_support = {}, {}
        archive_budget = field._ArchiveBudget(budget) if coupled else None
        shared = None
        exact = checked_exact = True
        for name, pin in sorted(roster.items()):
            if archive_budget is not None:
                archive_budget.begin_archive()
            mode = _archive(q, document(pin), dated["histories"][name], sections[name], events,
                            dated["parameter_order"], document, archive_budget or budget, event, has_heldout=has_heldout,
                            calendar_window=calendar_window, released_reading=released_reading,
                            reading_after_selected_dates=reading_after_selected_dates,
                            diagnose_batch_conflict=diagnose_batch_conflict, check_closed_support=check_closed_support,
                            project_closed_target=project_closed_target, compare_closed_target=compare_closed_target)
            signature = mode["coordinate"], mode["instruments"]
            if shared is None:
                shared = signature
            require(shared == signature, "STRATIGRAPHIC_POSTERIOR_SHARED_MEASUREMENTS_AND_TARGET")
            fit, heldout, update = mode.pop("fit"), mode.pop("heldout"), mode.pop("reading_update")
            updated.update({(name, k): row for k, row in update.items()})
            comparisons.update({(name, k): row for k, row in mode.pop("reading_comparisons").items()})
            support = mode.pop("reading_support_reports")
            if support:
                release_support[name] = {world: pair[0] for world, pair in support.items()}
                if closed_support_certificates is not None:
                    closed_support_certificates[name] = {world: pair[1] for world, pair in support.items()}
            exact &= mode.pop("exact")
            checked_exact &= mode.pop("heldout_exact")
            entry = {"model": pin, **mode}
            if archive_budget is not None:
                archive_budget.retain(name, entry)
            fitted.update({(name, k): row for k, row in fit.items()})
            checked.update({(name, k): row for k, row in heldout.items()})
            worlds[name] = mode["world_reports"]
            reports[name] = entry
        require(shared is not None, "STRATIGRAPHIC_POSTERIOR_NO_ARCHIVES")
        result["target_coordinate"] = shared[0]
        result["parameter_order"] = dated["parameter_order"]
        priors = _priors(q["history_priors"], worlds)
        if comparison_pair is not None:
            require(all(identity in fitted for identity in comparison_pair[:2]), comparison.BINDING)
        _finish(result, q, dated, reports, priors, fitted, checked, exact, checked_exact, budget, prior_family)
        if comparison_pair is not None and "heldout_validation" in result:
            result["heldout_validation"][comparison.FIELD] = comparison.publish(
                q[comparison.FIELD], comparison_pair, fitted, checked, budget, dates_only=True)
        if released_reading is not None:
            followup = reading_update.publish(released_reading, updated, priors, budget, retain_modes=retain_reading_modes)
            if retain_reading_prior_sensitivity:
                sensitivity.publish(followup, prior_family, q[sensitivity.FIELD], updated, priors, budget)
            if diagnose_batch_conflict:
                followup[reading_update.DIAGNOSIS] = reading_update.diagnose(
                    released_reading, updated, comparisons, priors, budget)
            if check_closed_support or project_closed_target:
                report = {"law": closed_support.LAW, "worlds": release_support}
                if project_closed_target:
                    report[closed_support.TARGET] = closed_support.target_hull(release_support, budget)
                if compare_closed_target:
                    baseline = closed_support.target_hull(release_support, budget, field=closed_support.BASELINE)
                    report[closed_support.NARROWING] = {
                        "baseline": baseline, **closed_support.compare_brackets(baseline, report[closed_support.TARGET], budget)}
                followup[closed_support.FIELD] = report
            if comparison_pair is not None:
                original_phase = checked if reading_after_selected_dates else fitted
                followup[comparison.FIELD] = comparison.publish(
                    q[comparison.FIELD], comparison_pair, original_phase, updated, budget, dates_only=False)
            result[reading_update.FIELD] = followup
        if released_control is not None:
            result["heldout_validation"]["derived_chronology_request"] = dated["request_sha256"]
        canonical({**result, "originals": sorted(opened)}, budget.limits)
    except VerificationError as error:
        if error.status != "RESOURCE_LIMIT" and error.code != "UNRESOLVED_OBLIGATION":
            raise
        result = {**base, "status": error.status, "result_kind": "unresolved",
                  "diagnostic": error.diagnostic(), "posteriors": None}
    finally:
        history._budget.reset(scope)
    return {**result, "originals": sorted(opened)}
