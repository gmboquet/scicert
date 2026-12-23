"""Identify and condition continuous coupled ODE histories using dated, calibrated measurements."""
from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.measures import unit
from ..numerics import closed_intervals, continuous_forward, coupled_history as flow, proxy_calibration
from . import calibrated_originals, calibrated_proxy_history as calibrated, calibrated_proxy_posterior, coupled_history_conflicts
from . import coupled_chronology_mixture, coupled_history_attainment, coupled_lag_posterior, reading_conflict
from .coupled_chronology_mixture import CHRONOLOGY_LAW
from . import continuous_history as history, finite_world_measurements as model, physical_history_posterior as physical

SET_REQUEST = "scicert-coupled-history-set-request/1"
SET_RESULT = "scicert-coupled-history-set-result/1"
SET_BOUNDS_REQUEST = "scicert-coupled-history-set-request/2"
SET_BOUNDS_RESULT = "scicert-coupled-history-set-result/2"
POSTERIOR_REQUEST = "scicert-coupled-history-posterior-request/1"
POSTERIOR_RESULT = "scicert-coupled-history-posterior-result/1"
ORDER_REQUEST = "scicert-coupled-history-posterior-request/2"
ORDER_RESULT = "scicert-coupled-history-posterior-result/2"
PREDICTIVE_REQUEST = "scicert-coupled-history-posterior-request/3"
PREDICTIVE_RESULT = "scicert-coupled-history-posterior-result/3"
INTEGRATED_REQUEST = "scicert-coupled-history-posterior-request/4"
INTEGRATED_RESULT = "scicert-coupled-history-posterior-result/4"
LAG_WINDOW_REQUEST = "scicert-coupled-history-posterior-request/5"
LAG_WINDOW_RESULT = "scicert-coupled-history-posterior-result/5"
CHRONOLOGY_REQUEST = "scicert-coupled-history-posterior-request/6"
CHRONOLOGY_RESULT = "scicert-coupled-history-posterior-result/6"
COMPONENT_REQUEST = "scicert-coupled-history-posterior-request/7"
COMPONENT_RESULT = "scicert-coupled-history-posterior-result/7"
CHRONOLOGY_FORECAST_REQUEST = "scicert-coupled-history-posterior-request/8"
CHRONOLOGY_FORECAST_RESULT = "scicert-coupled-history-posterior-result/8"
JOINT_FORECAST_REQUEST = "scicert-coupled-history-posterior-request/9"
JOINT_FORECAST_RESULT = "scicert-coupled-history-posterior-result/9"
CENSORED_REQUEST = "scicert-coupled-history-posterior-request/10"
CENSORED_RESULT = "scicert-coupled-history-posterior-result/10"
COMPARISON_REQUEST = "scicert-coupled-history-posterior-request/11"
COMPARISON_RESULT = "scicert-coupled-history-posterior-result/11"
PLANNED_REQUEST = "scicert-coupled-history-posterior-request/12"
PLANNED_RESULT = "scicert-coupled-history-posterior-result/12"
PLANNED_COMPARISON_REQUEST = "scicert-coupled-history-posterior-request/13"
PLANNED_COMPARISON_RESULT = "scicert-coupled-history-posterior-result/13"
MODE_ROSTER_REQUEST = "scicert-coupled-history-posterior-request/14"
MODE_ROSTER_RESULT = "scicert-coupled-history-posterior-result/14"
MODE_FORECAST_REQUEST = "scicert-coupled-history-posterior-request/15"
MODE_FORECAST_RESULT = "scicert-coupled-history-posterior-result/15"
CHRONOLOGY_JOINT_REQUEST = "scicert-coupled-history-posterior-request/16"
CHRONOLOGY_JOINT_RESULT = "scicert-coupled-history-posterior-result/16"
MODE_ROSTER_REQUESTS = (MODE_ROSTER_REQUEST, MODE_FORECAST_REQUEST)
MODE_ROSTER_RESULTS = (MODE_ROSTER_RESULT, MODE_FORECAST_RESULT)
CHRONOLOGY_FORECAST_REQUESTS = (CHRONOLOGY_FORECAST_REQUEST, MODE_FORECAST_REQUEST)
CHRONOLOGY_FORECAST_RESULTS = (CHRONOLOGY_FORECAST_RESULT, MODE_FORECAST_RESULT)
CENSORED_FORMATS = {CENSORED_REQUEST: CENSORED_RESULT, COMPARISON_REQUEST: COMPARISON_RESULT}
PLANNED_FORMATS = {PLANNED_REQUEST: PLANNED_RESULT, PLANNED_COMPARISON_REQUEST: PLANNED_COMPARISON_RESULT}
JOINT_DEPENDENCE = "unrestricted-given-history-and-fit/v1"
CHRONOLOGY_FORMATS = {CHRONOLOGY_REQUEST: CHRONOLOGY_RESULT, COMPONENT_REQUEST: COMPONENT_RESULT,
                      CHRONOLOGY_FORECAST_REQUEST: CHRONOLOGY_FORECAST_RESULT, MODE_ROSTER_REQUEST: MODE_ROSTER_RESULT,
                      MODE_FORECAST_REQUEST: MODE_FORECAST_RESULT, CHRONOLOGY_JOINT_REQUEST: CHRONOLOGY_JOINT_RESULT}
POSTERIOR_VERSIONS = {POSTERIOR_RESULT: 1, ORDER_RESULT: 2, PREDICTIVE_RESULT: 3, INTEGRATED_RESULT: 4,
                      LAG_WINDOW_RESULT: 5, CHRONOLOGY_RESULT: 6, COMPONENT_RESULT: 7, CHRONOLOGY_FORECAST_RESULT: 8,
                      JOINT_FORECAST_RESULT: 9, CENSORED_RESULT: 10, COMPARISON_RESULT: 11, PLANNED_RESULT: 12,
                      PLANNED_COMPARISON_RESULT: 13, MODE_ROSTER_RESULT: 14, MODE_FORECAST_RESULT: 15,
                      CHRONOLOGY_JOINT_RESULT: 16}
PREDICTION_FORMATS = {PREDICTIVE_REQUEST: PREDICTIVE_RESULT, INTEGRATED_REQUEST: INTEGRATED_RESULT}
ORDER_FIELDS = (("first-before-second", "temporal_order_probability"),
                ("second-before-first", "reverse_temporal_order_probability"), ("equal", "temporal_tie_probability"))
METHOD = "scaled-euler-integral-defect/shared-affine-age/v1"


def _read_intervals(request, budget, versions, field, minimum, diagnostic):
    budget = budget or Budget(Limits(input_integer_bits=256, arithmetic_bits=8192))
    require(type(request) is dict and type(request.get("format")) is str and request["format"] in versions, diagnostic + "_REQUEST")
    query = request.get(field)
    model._fields(query, ("dependence", "readings"))
    require(query["dependence"] == JOINT_DEPENDENCE, diagnostic + "_DEPENDENCE")
    readings, withheld = query["readings"], request.get("withheld_channels")
    require(type(withheld) is list and len(withheld) <= 64 and all(map(model._name, withheld))
            and len(set(withheld)) == len(withheld), "PHYSICAL_POSTERIOR_WITHHELD_CHANNELS")
    require(type(readings) is list and minimum <= len(readings) <= 8, diagnostic + "_ROSTER")
    names = set()
    for row in readings:
        model._fields(row, ("channel", "unit", "lower", "upper"))
        name = row["channel"]
        require(type(name) is str and name in withheld and name not in names, diagnostic + "_ROSTER")
        names.add(name)
        unit(row["unit"], budget)
        model._interval([row["lower"], row["upper"]])
    return query


def read_joint_future(request, budget=None):
    """Read the joint forecast before opening the registered sensors."""
    return _read_intervals(request, budget, (JOINT_FORECAST_REQUEST, CHRONOLOGY_JOINT_REQUEST),
                           "joint_future_readings", 2, "COUPLED_HISTORY_JOINT_FUTURE")


def read_censored(request, budget=None):
    """Read the interval reports whose original measurements will be checked on admission."""
    return _read_intervals(request, budget, CENSORED_FORMATS, "censored_readings", 1, "COUPLED_HISTORY_CENSORED")


def read_planned(request, budget=None):
    """Read the forecast bins for registered instruments without observed readings."""
    return _read_intervals(request, budget, PLANNED_FORMATS, "planned_readings", 1, "COUPLED_HISTORY_PLANNED")


def read_world_comparison(request):
    """Read the named pair before authenticating both worlds against the original model."""
    require(type(request) is dict and request.get("format") in (COMPARISON_REQUEST, PLANNED_COMPARISON_REQUEST),
            "COUPLED_HISTORY_COMPARISON_REQUEST")
    pair = request.get("world_comparison")
    model._fields(pair, ("first", "second"))
    require(all(map(model._name, pair.values())) and pair["first"] != pair["second"], "COUPLED_HISTORY_COMPARISON_WORLDS")
    return pair


def _reading_ages(order, probes, bounds, budget):
    model._fields(order, ("first", "second"))
    names = (order["first"], order["second"])
    require(all(type(k) is str and k in probes for k in names) and names[0] != names[1], "COUPLED_HISTORY_READING_ORDER")
    require(1 <= len(bounds) <= 2, "UNSUPPORTED_PHYSICAL_POSTERIOR_DIMENSION")
    forms = []
    for name in names:
        base, coefficients = continuous_forward._form(probes[name]["age"], bounds, budget)
        # The integrator extrudes a one-coordinate physical domain over an unused unit interval.
        forms.append((base, coefficients[0], coefficients[1] if len(bounds) == 2 else flow.ZERO))
    return forms


def _lag_seconds(ages, budget):
    first, second = ages
    return tuple(budget.fraction(b - a) for a, b in zip(first, second, strict=True))


def _lag_window(spec, probes, bounds, budget):
    model._fields(spec, ("first", "second", "lower_seconds", "upper_seconds"))
    ages = _reading_ages({key: spec[key] for key in ("first", "second")}, probes, bounds, budget)
    return _lag_seconds(ages, budget), model._interval([spec["lower_seconds"], spec["upper_seconds"]])


def _compute(q, value, originals, budget, posterior, raw_projections, target_means, mean_window, target_segments):
    query = reading_conflict.read_query(q)
    censored_channels = tuple(spec["channel"] for spec in q["censored_readings"]["readings"]) if q["format"] in CENSORED_FORMATS else ()
    planned_channels = tuple(spec["channel"] for spec in q["planned_readings"]["readings"]) if q["format"] in PLANNED_FORMATS else ()
    wrapper, ref, kind, observations, bounds, readings, curves = calibrated_originals.read_physical(
        value, originals, budget, censored_channels=censored_channels, planned_channels=planned_channels)
    if q["format"] in (COMPARISON_REQUEST, PLANNED_COMPARISON_REQUEST):
        require(all(name in ref["worlds"] for name in q["world_comparison"].values()), "COUPLED_HISTORY_COMPARISON_WORLDS")
    probes = {None: ref["probes"]["target"], **ref["probes"]["channels"]}
    reading_ages = {name: row.age if isinstance(row, model.PlannedInstrument) else row[0] for name, row in observations.items()}
    prepared_chains = proxy_calibration.PreparedChains(budget)
    traces = {}
    zero_defect = {}
    trace_bytes = 0

    def response_for(pin):
        nonlocal trace_bytes
        mean = {} if target_means is not None else None
        responses, trace = flow.evaluate(originals.document(pin), bounds, probes, reading_ages, budget,
                                         steps=q["steps"], target_mean=mean, mean_window=mean_window,
                                         target_segments=target_segments(pin) if target_segments is not None else None)
        target, channels = calibrated.calibrate_responses(responses, ref, curves, kind, budget,
                                                         prepared_chains=prepared_chains)
        trace_bytes += len(canonical(trace, budget.limits))
        if target_means is not None:
            if trace.get("target_state_time_mean") != mean:
                trace_bytes += len(canonical(mean, budget.limits))
            target_means[pin] = mean
        require(trace_bytes <= budget.limits.bytes, "BYTE_LIMIT", "Coupled ODE traces across registered laws")
        traces[pin] = trace
        exact_trajectory = all(stage["defect_slope_bound"] == "0/1" for stage in trace["mesh"])
        zero_defect[pin] = exact_trajectory
        return target, channels, {"euler_path_solves_registered_equations": exact_trajectory}, exact_trajectory

    if posterior:
        order_query = q.get("temporal_order") if q["format"] == ORDER_REQUEST else None
        age_forms = _reading_ages(order_query, probes, bounds, budget) if order_query is not None else None
        window = _lag_window(q["lag_window"], probes, bounds, budget) if q["format"] == LAG_WINDOW_REQUEST else None
        if q["format"] in CHRONOLOGY_FORMATS:
            prior = q["chronology_prior"]
            model._fields(prior, ("first", "second", "windows", "world_weights"))
            if q["format"] == COMPONENT_REQUEST:
                selected = q["chronology_component"]
                model._inventory(prior["windows"], 1)
                require(type(selected) is str and selected in prior["windows"], "COUPLED_CHRONOLOGY_UNKNOWN_COMPONENT")
            pair = {k: prior[k] for k in ("first", "second")}
            clocks = _reading_ages(pair, probes, bounds, budget)
            lag = _lag_seconds(clocks, budget)
            publish_modes = q["format"] in MODE_ROSTER_REQUESTS
            if publish_modes or q.get("report_temporal_order") is True:
                order_query, age_forms = pair, clocks
            finding = coupled_chronology_mixture.condition_study(q, ref, observations, bounds, readings, curves,
                        originals.document, response_for, budget, lag, publish_modes=publish_modes,
                        clock_forms=age_forms)
            finding["chronology_prior"] = prior
            if q["format"] == COMPONENT_REQUEST:
                finding["fitted_result_kind"] = finding["result_kind"]
                if finding["component_result_kind"] != "exact-posterior-quantities":
                    finding["result_kind"] = finding["component_result_kind"]
        else:
            finding = calibrated_proxy_posterior.condition_study(q, ref, observations, bounds, readings, curves,
                        originals.document, response_for, budget, publish_masses=True, age_forms=age_forms,
                        integrated_future=q["format"] == INTEGRATED_REQUEST, lag_window=window,
                        joint_query=q.get("joint_future_readings"), censored_query=q.get("censored_readings"),
                        planned_query=q.get("planned_readings"))
        if window is not None:
            finding["lag_window"] = q["lag_window"]
        if age_forms is not None:
            reports = finding["posteriors"]
            hulls = {label: physical.probability_across_priors(reports, field) for label, field in ORDER_FIELDS}
            certain = next((label for label, band in hulls.items() if band == ["1/1", "1/1"]), None)
            lag = [history._text_q(coefficient) for coefficient in _lag_seconds(age_forms, budget)]
            lag_form = {"constant": lag[0], "coefficients": dict(zip(bounds, lag[1:1 + len(bounds)], strict=True))}
            finding["temporal_order"] = {**order_query, "second_minus_first_seconds": lag_form, "clock": "increasing-seconds-from-registered-datum",
                                         "almost_sure_relation": certain,
                                         "direction_established": certain in ("first-before-second", "second-before-first")}
            finding["temporal_order_probabilities_over_priors"] = hulls if all(v is not None for v in hulls.values()) else None
        # Each shared law has one mesh. Transport its two physical error contributions
        # through the same local curve slope used in the calibrated likelihood.
        for world, report in finding["propagated_error_bounds"].items():
            trace = traces[ref["worlds"][world]["dynamics"]]
            for name, sensor in report["channels"].items():
                output = sensor["calibrated_output"]
                slope = closed_intervals.endpoint(output["max_abs_slope"])
                for field in ("solver_error", "chronology_error"):
                    amount = closed_intervals.endpoint(trace["channels"][name][field])
                    output[field] = history._text_q(budget.fraction(slope * amount))
        finding.update(physical_model=wrapper["physical_model"], calibrations=wrapper["calibrations"],
                       target_event_probability_over_priors=physical.probability_across_priors(finding["posteriors"]))
        calibrated_originals.report_calibration_chains(finding, curves, budget)
    else:
        bounds_requested = q["format"] == SET_BOUNDS_REQUEST
        if query is not None:
            projections = reading_conflict.SelectedProjections(tuple(bounds), zero_defect, budget, raw_projections, query, ref)
        else:
            recorder = (coupled_history_attainment.AttainmentProjections if bounds_requested else
                        coupled_history_conflicts.ConflictProjections)
            projections = recorder(tuple(bounds), zero_defect, budget, raw_projections)
        finding = calibrated.project_study(wrapper, ref, observations, bounds, readings, curves,
                                           response_for, budget, projections)
        finding["projection_fit_diagnostics" if bounds_requested else "joint_fit_diagnostics"] = {
            name: projections.by_law[world["dynamics"]] for name, world in finding["worlds"].items()
            if world["dynamics"] in projections.by_law}
        if bounds_requested:
            projections.publish(finding)
    return {**finding, "ode_traces": traces, "status": "OPEN"}


def evaluate_source(value, store, request, *, posterior=False, budget=None, raw_projections=None, target_means=None,
                    mean_window=None, target_segments=None):
    from ..packages.measurement_inference import COUPLED_POSTERIOR, COUPLED_SET, check_arguments

    check_arguments(COUPLED_POSTERIOR if posterior else COUPLED_SET, value)
    budget = budget or Budget(Limits(input_integer_bits=256, arithmetic_bits=8192))
    require(isinstance(budget, Budget) and type(request) is bytes, "COUPLED_HISTORY_REQUEST")
    base = {"format": POSTERIOR_RESULT if posterior else SET_RESULT, "request_sha256": raw_digest(request),
            "model_digest": value["model_digest"], "target_id": value["target_id"], "model_format": calibrated.MODEL,
            "solver_method": METHOD, "reported_units": "canonical-reference-coordinates-of-registered-charts",
            "discrepancy_probability_law_assumed": False, "conditional_on_submitted_history_family": True,
            "calibration_empirically_established": False, "causal_identification_established": False,
            "kernel_checked": False, "training_reward_eligible": False}
    if posterior:
        base.update(law=physical.LAW, withheld_observations_used_in_likelihood=False,
                    empirical_prior_or_likelihood_validity_established=False, posteriors=None,
                    target_event_probability_over_priors=None)
    originals = None
    token = history._budget.set(budget)
    try:
        q = decode(request, budget.limits)
        fields = {"format", "model_digest", "target_id", "steps"}
        if posterior:
            fields.update(("law", "history_priors", "event", "withheld_channels"))
        fmt = q.get("format") if type(q) is dict else None
        ordered = posterior and fmt == ORDER_REQUEST
        windowed = posterior and fmt == LAG_WINDOW_REQUEST
        chronology_joint = posterior and fmt == CHRONOLOGY_JOINT_REQUEST
        chronology_mixture = posterior and type(fmt) is str and fmt in CHRONOLOGY_FORMATS
        bounds_requested = not posterior and fmt == SET_BOUNDS_REQUEST
        if bounds_requested:
            base.update(format=SET_BOUNDS_RESULT, prior_target=None, conditioned_target=None)
            if "reading_conflict" in q:
                fields.add("reading_conflict")
        predictive = posterior and type(fmt) is str and fmt in PREDICTION_FORMATS
        joint = chronology_joint or (posterior and fmt == JOINT_FORECAST_REQUEST)
        censored = posterior and type(fmt) is str and fmt in CENSORED_FORMATS
        planned = posterior and type(fmt) is str and fmt in PLANNED_FORMATS
        if planned:
            fields.add("planned_readings")
            base.update(format=PLANNED_FORMATS[fmt], planned_reading_result_kind="unresolved",
                        planned_inside_result_kind="unresolved", planned_outside_result_kind="unresolved",
                        planned_brier_result_kind="unresolved", planned_brier_improvement_over_priors=None,
                        planned_reading_probability_over_priors=None, planned_target_probability_if_inside_over_priors=None,
                        planned_target_probability_if_outside_over_priors=None, planned_outcomes_observed=False,
                        planned_reading_marginal_noise_law="centered-triangular-given-history-and-fit/v1",
                        planned_brier_method="expected-optimal-binary-brier-risk-reduction/v1",
                        prospective_adoption_established=False, prospective_forecast_skill_established=False)
            if fmt == PLANNED_COMPARISON_REQUEST:
                fields.add("world_comparison")
                pair = read_world_comparison(q)
                base.update(planned_world_preference_established=False, planned_world_comparison={
                    **pair, "first_interval_probability": None, "second_interval_probability": None,
                    "first_result_kind": "unresolved", "second_result_kind": "unresolved",
                    "separation": None, "balanced_accuracy": None, "result_kind": "unresolved", "status": "unresolved-fit"})
            base["planned_readings"] = read_planned(q, budget)
        if censored:
            fields.add("censored_readings")
            base.update(format=CENSORED_FORMATS[fmt], coarsened_result_kind="unresolved", coarsened_target_probability_over_priors=None,
                        withheld_observations_used_in_initial_fit=False,
                        coarsened_update_method="shared-calibration-cell-interval-censoring/v1",
                        coarsened_reading_evidence="inclusive-original-reading-interval-membership/v1",
                        coarsened_reading_marginal_noise_law="centered-triangular-given-history-and-fit/v1",
                        coarsening_threshold_preregistration_established=False)
            if fmt == COMPARISON_REQUEST:
                fields.add("world_comparison")
                pair = read_world_comparison(q)
                base.update(world_comparison={**pair, "first_interval_probability": None, "second_interval_probability": None,
                                              "first_result_kind": "unresolved", "second_result_kind": "unresolved",
                                              "status": "unresolved-fit"},
                            coarsened_world_result_kind="unresolved", coarsened_world_probabilities_over_priors=None)
            base["censored_readings"] = read_censored(q, budget)
        if joint:
            fields.add("joint_future_readings")
            base.update(format=CHRONOLOGY_JOINT_RESULT if chronology_joint else JOINT_FORECAST_RESULT,
                        fitted_result_kind="unresolved", joint_future_reading_result_kind="unresolved",
                        joint_future_reading_probability_over_priors=None, future_reading_conditional_independence_assumed=False,
                        future_reading_marginal_noise_law="centered-triangular-given-history-and-fit/v1",
                        joint_future_reading_method="shared-calibration-cell-frechet-bounds/v1")
            base["joint_future_readings"] = read_joint_future(q, budget)
        if predictive:
            fields.add("future_reading")
            base.update(format=PREDICTION_FORMATS[fmt], future_reading_probability_over_priors=None)
        if ordered:
            fields.add("temporal_order")
            base.update(format=ORDER_RESULT, temporal_order_probabilities_over_priors=None)
        if windowed:
            fields.add("lag_window")
            base.update(format=LAG_WINDOW_RESULT, **dict.fromkeys((
                *coupled_lag_posterior.HULL_FIELDS.values(), *coupled_lag_posterior.OUTSIDE_HULL_FIELDS.values(),
                coupled_lag_posterior.CONTRAST_HULL,
            )))
        if chronology_mixture:
            fields.add("chronology_prior")
            result_format = CHRONOLOGY_FORMATS[fmt]
            base.update(format=result_format, law=CHRONOLOGY_LAW, world_probabilities_over_priors=None)
            if chronology_joint and "report_temporal_order" in q:
                fields.add("report_temporal_order")
                require(q["report_temporal_order"] is True, "JOINT_CHRONOLOGY_ORDER_QUERY")
            if fmt == COMPONENT_REQUEST:
                fields.add("chronology_component")
                base.update(fitted_result_kind="unresolved", component_result_kind="unresolved",
                            chronology_component_probability_over_priors=None,
                            joint_target_event_and_component_probability_over_priors=None,
                            target_event_probability_given_chronology_component_over_priors=None)
            if fmt in CHRONOLOGY_FORECAST_REQUESTS:
                fields.add("future_reading")
                base.update(fitted_result_kind="unresolved", future_reading_probability_over_priors=None)
            if fmt in MODE_ROSTER_REQUESTS:
                base.update(chronology_modes=None, chronology_modes_result_kind="unresolved",
                            chronology_mode_orders=None, chronology_mode_order_result_kind="unresolved",
                            temporal_order_probabilities_over_priors=None)
            if fmt == MODE_FORECAST_REQUEST:
                base.update(chronology_mode_forecasts=None, chronology_mode_forecast_result_kind="unresolved",
                            world_target_posteriors=None, world_target_result_kind="unresolved",
                            target_event_probability_over_world_mixtures=None, world_mixture_target_result_kind="unresolved",
                            world_mixture_probability_range={"attainable_lower_bound": [],
                                                             "attainable_upper_bound": None, "exact": False},
                            world_mixture_range_witnesses=None, world_mixture_range_status="unresolved")
        model._fields(q, fields)
        expected_format = (fmt if predictive or joint or censored or planned or bounds_requested or ordered or windowed or chronology_mixture else
                           POSTERIOR_REQUEST if posterior else SET_REQUEST)
        require(q["format"] == expected_format
                and all(q[k] == value[k] for k in ("model_digest", "target_id")), "COUPLED_HISTORY_BINDING")
        require(type(q["steps"]) is int and 1 <= q["steps"] <= 4096, "COUPLED_HISTORY_STEP_COUNT")
        if posterior:
            require(q["law"] == base["law"], "UNSUPPORTED_PHYSICAL_POSTERIOR_LAW")
        base["steps"] = q["steps"]
        originals = calibrated_originals.Originals(store, request, budget, diagnostic="COUPLED_HISTORY")
        finding = _compute(q, value, originals, budget, posterior, raw_projections, target_means, mean_window, target_segments)
        output = {**base, **finding, "originals": sorted(originals.documents)}
        if censored:
            output["withheld_observations_used_in_likelihood"] = True
        canonical(output, budget.limits)
        return output
    except VerificationError as error:
        if error.status != "RESOURCE_LIMIT" and error.code != "UNRESOLVED_OBLIGATION":
            raise
        if not posterior:
            base["identification_status"] = "unresolved-model-conditional/v1"
        return {**base, "status": error.status, "result_kind": "unresolved", "diagnostic": error.diagnostic(),
                "originals": sorted(originals.documents) if originals is not None else []}
    finally:
        history._budget.reset(token)


def reading_errors(child, ref, wrapper, budget):
    """Retain the original fit's dated measurement errors once per dynamics law."""
    by_law, size = {}, 0
    for name, spec in sorted(ref["worlds"].items()):
        budget.tick()
        pin = spec["dynamics"]
        world = child["worlds"][name]
        require(world["dynamics"] == pin, "COUPLED_HISTORY_FIT_ROSTER")
        if pin in by_law:
            continue
        traces = child["ode_traces"][pin]["channels"]
        channels = world["channels"]
        require(traces.keys() == channels.keys() == ref["channels"].keys(), "COUPLED_HISTORY_FIT_ROSTER")
        report = {}
        for channel, observation in sorted(ref["channels"].items()):
            budget.tick()
            trace, fitted = traces[channel], channels[channel]
            curve = wrapper["calibrations"][channel]
            require(fitted["curve"] == curve, "COUPLED_HISTORY_CALIBRATION_BINDING")
            report[channel] = {"solver_error": trace["solver_error"], "chronology_error": trace["chronology_error"],
                               "structural_error": trace["structural_error"],
                               "calibration_output_discrepancy": fitted["calibration_output_discrepancy"],
                               "reading_bounds": fitted["reading_bounds"], "reading_digest": observation["source"],
                               "calibration_digest": curve}
        size += len(canonical({pin: report}, budget.limits))
        require(size <= budget.limits.bytes, "BYTE_LIMIT", "Coupled history dated reading errors")
        by_law[pin] = report
    return by_law, size
