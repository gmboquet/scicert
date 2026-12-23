"""Enclose a physical state's time mean on the same shared histories that fit the dated readings."""
from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.measures import unit
from ..numerics import affine_projection, calibrated_history_projection, closed_intervals, continuous_forward
from ..numerics import coupled_history as flow, dissipative_window_mean as reduction
from . import calibrated_originals, calibrated_proxy_history, coupled_calibration_sensitivity, coupled_history
from . import finite_world_measurements as model, forward_worlds


REQUEST = "scicert-dissipative-window-mean-request/1"
RESULT = "scicert-dissipative-window-mean-result/1"
RATE_REQUEST = "scicert-dissipative-window-mean-request/3"
RATE_RESULT = "scicert-dissipative-window-mean-result/3"
INTERVENTION_REQUEST = "scicert-dissipative-window-mean-request/5"
INTERVENTION_RESULT = "scicert-dissipative-window-mean-result/5"
REQUESTS = (REQUEST, RATE_REQUEST, INTERVENTION_REQUEST)
RESULTS = (RESULT, RATE_RESULT, INTERVENTION_RESULT)


def fit_request(value, steps, budget):
    return canonical({"format": coupled_history.SET_BOUNDS_REQUEST, "model_digest": value["model_digest"],
                      "target_id": value["target_id"], "steps": steps}, budget.limits)


def _project(material, axes, reference, error, budget):
    constant = closed_intervals.endpoint(reference["affine_constant"])
    coefficients = tuple(closed_intervals.endpoint(reference["affine_coefficients"][name]) for name in axes)
    return project_objective(material, axes, constant, coefficients, closed_intervals.endpoint(error), budget)


def project_objective(material, axes, constant, coefficients, radius, budget):
    """Reuse the fitted calibration bands, feasible branches and excluded prefixes for a new objective."""
    prior, old, channels, fit, _, _ = material

    def extrema(selected, previous):
        if coefficients == old.coefficients:
            if constant == old.constant:
                return previous
            shift = budget.fraction(constant - old.constant)
            return {k: (budget.fraction(v + shift), point, dual) for k, (v, point, dual) in previous.items()}
        if not any(coefficients):
            _, point, multipliers = previous["lower"]
            witness = (constant, point, (flow.ZERO,) * len(multipliers))
            return {"lower": witness, "upper": witness}
        rows = list(prior.values())
        for channel, index in selected.items():
            response = channels[channel][0]
            lo, hi = fit["channels"][channel]["nominal_bands"][index]
            rows.extend(calibrated_history_projection.band_rows(response, lo, hi, budget))
        return affine_projection.project(tuple(rows), len(axes), constant, coefficients, budget=budget)

    baseline = extrema({}, fit["prior_projection"])
    branches = []
    for branch in fit["branches"]:
        budget.tick()
        projected = extrema(branch["bands"], branch["projection"])
        branches.append({"bands": branch["bands"], "row_labels": branch["row_labels"], "projection": projected,
                         "interval": calibrated_history_projection._target_range(projected, radius, budget)})
    return {"prior_projection": baseline, "prior_interval": calibrated_history_projection._target_range(baseline, radius, budget),
            "branches": branches, "conditioned_intervals": closed_intervals.union(b["interval"] for b in branches),
            "channels": fit["channels"], "exclusions": fit["exclusions"]}


def _display_hull(intervals, scale, offset, budget):
    if not intervals:
        return None
    values = (intervals[0][0], intervals[-1][1])
    return [flow._wire(budget.fraction(budget.fraction(q - offset) / scale), budget) for q in values]


def _evaluate(value, q, originals, result, budget, materials):
    intervention = None
    if q["format"] == INTERVENTION_REQUEST:
        intervention = q["intervention"]
        switch, _, stop = reduction.read_intervention(intervention, budget)
    wrapper = originals.adopt(value["model_digest"], "wrapper")
    model._fields(wrapper, ("format", "physical_model", "calibrations"))
    require(wrapper["format"] == calibrated_proxy_history.MODEL, "CALIBRATED_HISTORY_MODEL")
    ref = originals.adopt(wrapper["physical_model"], "physical-model")
    require(type(ref) is dict and ref.get("format") == model.CONTINUOUS_FORMAT and ref.get("target_id") == value["target_id"],
            "DISSIPATIVE_WINDOW_MODEL")
    coord = ref.get("target_coordinate")
    model._fields(coord, ("chart", "display_unit", "canonical_meaning"))
    require(model._name(coord["display_unit"]), "DISSIPATIVE_WINDOW_TARGET_UNIT")
    result.update(physical_model=wrapper["physical_model"], target_coordinate=coord, unit=coord["display_unit"])
    include_rate = q["format"] == RATE_REQUEST
    if include_rate:
        result["net_rate_unit"] = f"{coord['display_unit']}/s"
    _, scale, offset = unit(coord["chart"], budget)
    _, _, kind, observations, bounds, _, curves = calibrated_originals.read_physical(value, originals, budget)
    target = ref["probes"]["target"]
    model._fields(target, ("state", "support", "time_datum", "age", "structural_error"))
    state, window = target["state"], q["window"]
    result["target_state"] = state
    model._fields(window, ("lower", "upper", "time_unit", "time_datum"))
    require(window["time_unit"] == "s" and window["time_datum"] == target["time_datum"], "DISSIPATIVE_WINDOW_CLOCK")
    lo, hi = (continuous_forward._number(window[k], budget) for k in ("lower", "upper"))
    laws = sorted({w["dynamics"] for w in ref["worlds"].values()})
    for pin in laws:
        law = originals.document(pin)
        require(type(law) is dict and law.get("format") in reduction.LAW_FORMATS, "UNSUPPORTED_DISSIPATIVE_WINDOW_LAW")
        require(law.get("time_unit") == "s" and law.get("time_datum") == window["time_datum"], "DISSIPATIVE_WINDOW_CLOCK")
        start, end = (continuous_forward._number(law.get(k), budget) for k in ("start", "end"))
        require(start <= lo < hi <= end, "DISSIPATIVE_WINDOW_HORIZON")
        if intervention is not None:
            require(start <= switch <= lo and (stop is None or stop <= end), "DISSIPATIVE_INTERVENTION_TIME")
            states = law.get("states")
            require(type(states) is dict and intervention["state"] in states, "DISSIPATIVE_INTERVENTION_STATE")
    coupled_calibration_sensitivity.admit_calibrations(ref, kind, observations, bounds, laws, (curves,), originals, budget)

    request = fit_request(value, q["steps"], budget)
    result["fit_request_sha256"] = raw_digest(request)
    raw, projections, extra_projections = {}, {}, {}
    extra = "net_rate" if include_rate else "intervention_effect" if intervention is not None else None
    child = coupled_history.evaluate_source({"model_digest": value["model_digest"], "target_id": value["target_id"]},
                                            originals.opened, request, budget=budget, raw_projections=raw)
    result["fit_finding_sha256"] = raw_digest(canonical(child, budget.limits))
    if materials is not None:
        materials.update(child=child, raw=raw, projections=projections)
        if extra:
            materials["extra_projections"] = extra_projections
    if "diagnostic" in child:
        diagnostic = child["diagnostic"]
        raise VerificationError(diagnostic["code"], diagnostic["message"], diagnostic["path"])
    require(set(raw) == set(laws) and child["worlds"].keys() == ref["worlds"].keys(), "DISSIPATIVE_WINDOW_FIT_ROSTER")
    calibrated_originals.inherit_calibration_chains(result, child, wrapper["calibrations"])
    result["reading_error_bounds"], error_bytes = coupled_history.reading_errors(child, ref, wrapper, budget)
    by_law, sizes, before, after = {}, {}, [], []
    extra_before, extra_after = [], []
    axes = tuple(bounds)
    nodes, kept_bytes = 0, error_bytes
    for pin in laws:
        mean = reduction.reduce_law(originals.document(pin), bounds, state, window, budget,
                                    include_net_rate=include_rate, intervention=intervention)
        fit = raw[pin][3]
        projection_nodes = sum(1 + 2 * (len(b["row_labels"]) + len(axes) + 1) for b in fit["branches"])
        nodes += (2 if extra else 1) * projection_nodes
        require(nodes <= budget.limits.nodes, "RESOURCE_LIMIT", "Window mean projection certificates")
        reference = mean["window_reference"] if "window_reference" in mean else mean["equilibrium"][mean["state"]]
        projection = _project(raw[pin], axes, reference, mean["transient_error"], budget)
        rate = mean.pop("net_rate", None)
        change = mean.pop("forcing_intervention", None)
        if materials is not None:
            projections[pin] = projection
        prior = [projection["prior_interval"]]
        fitted = projection["conditioned_intervals"]
        by_law[pin] = {"dynamics": pin, "reduction": mean, "prior_mean_intervals": forward_worlds.wire_intervals(prior, budget),
                       "conditioned_mean_intervals": forward_worlds.wire_intervals(fitted, budget)}
        if extra:
            details = rate if include_rate else change
            center = details["reference"] if "reference" in details else details["equilibrium"][state]
            projected = _project(raw[pin], axes, center, details["transient_error"], budget)
            if materials is not None:
                extra_projections[pin] = projected
            prior_extra = [projected["prior_interval"]]
            fitted_extra = projected["conditioned_intervals"]
            by_law[pin].update({extra: details,
                                f"prior_{extra}_intervals": forward_worlds.wire_intervals(prior_extra, budget),
                                f"conditioned_{extra}_intervals": forward_worlds.wire_intervals(fitted_extra, budget)})
            extra_before.extend(prior_extra)
            extra_after.extend(fitted_extra)
        sizes[pin] = len(canonical(by_law[pin], budget.limits))
        kept_bytes += sizes[pin]
        require(kept_bytes <= budget.limits.bytes, "BYTE_LIMIT", "Combined dissipative window mean reductions")
        before.extend(prior)
        after.extend(fitted)

    worlds = {}
    stored_bytes = error_bytes
    inhabited = False
    for name, record in sorted(ref["worlds"].items()):
        budget.tick()
        fit_status = child["attainment_by_world"][name]["physical_fit_status"]
        worlds[name] = {**by_law[record["dynamics"]], "physical_fit_status": fit_status}
        inhabited |= fit_status == "attained"
        stored_bytes += sizes[record["dynamics"]]
        require(stored_bytes <= budget.limits.bytes, "BYTE_LIMIT", "Dissipative window mean world reports")
    before, after = closed_intervals.union(before), closed_intervals.union(after)
    hull = _display_hull(after, scale, offset, budget)
    result.update(worlds=worlds, result_kind="outer-enclosure" if after else "empty-world-class",
                  prior_mean_intervals=forward_worlds.wire_intervals(before, budget),
                  conditioned_mean_intervals=forward_worlds.wire_intervals(after, budget),
                  prior_mean_hull=_display_hull(before, scale, offset, budget), conditioned_mean_hull=hull,
                  conditioned_fit_status="inhabited" if inhabited else "unresolved" if after else "excluded",
                  assessable_conditioned_mean_hull=hull if inhabited else None)
    if extra:
        prior_extra = closed_intervals.union(extra_before)
        fitted_extra = closed_intervals.union(extra_after)
        fitted_hull = _display_hull(fitted_extra, scale, flow.ZERO, budget)
        result.update({f"prior_{extra}_intervals": forward_worlds.wire_intervals(prior_extra, budget),
                       f"conditioned_{extra}_intervals": forward_worlds.wire_intervals(fitted_extra, budget),
                       f"prior_{extra}_hull": _display_hull(prior_extra, scale, flow.ZERO, budget),
                       f"conditioned_{extra}_hull": fitted_hull,
                       f"assessable_conditioned_{extra}_hull": fitted_hull if inhabited else None})


def evaluate_source(value, store, request, *, budget=None, materials=None):
    from ..packages.measurement_inference import check_arguments

    check_arguments("dissipative_window_mean", value)
    budget = budget or Budget(Limits(input_integer_bits=256, arithmetic_bits=8192))
    require(isinstance(budget, Budget) and type(request) is bytes, "DISSIPATIVE_WINDOW_REQUEST")
    unavailable = dict.fromkeys(("prior_mean_intervals", "conditioned_mean_intervals", "prior_mean_hull",
                                 "conditioned_mean_hull", "assessable_conditioned_mean_hull"))
    result = {"format": RESULT, "model_digest": value["model_digest"], "target_id": value["target_id"],
              "request_sha256": raw_digest(request), "unit": None, "kernel_checked": False,
              "fit_request_sha256": None, "fit_finding_sha256": None, "reading_error_bounds": None,
              "reported_interval_units": "canonical-state-coordinates", "reported_hull_units": "registered-target-display-unit",
              "training_reward_eligible": False}
    originals = None
    try:
        q = decode(request, budget.limits)
        from . import dissipative_mean_criterion
        if type(q) is dict and q.get("format") in dissipative_mean_criterion.REQUESTS:
            return dissipative_mean_criterion.evaluate_source(value, store, request, budget=budget, materials=materials)
        fields = ("format", "model_digest", "target_id", "steps", "window")
        model._fields(q, (*fields, "intervention") if type(q) is dict and q.get("format") == INTERVENTION_REQUEST else fields)
        require(q["format"] in REQUESTS and all(q[k] == value[k] for k in ("model_digest", "target_id")),
                "DISSIPATIVE_WINDOW_REQUEST")
        require(type(q["steps"]) is int and 1 <= q["steps"] <= 4096, "COUPLED_HISTORY_STEP_COUNT")
        extra = None
        if q["format"] == RATE_REQUEST:
            result.update(format=RATE_RESULT, net_rate_unit=None)
            extra = "net_rate"
        elif q["format"] == INTERVENTION_REQUEST:
            result.update(format=INTERVENTION_RESULT, intervention=q["intervention"])
            extra = "intervention_effect"
        if extra:
            unavailable.update(dict.fromkeys((f"prior_{extra}_intervals", f"conditioned_{extra}_intervals",
                                             f"prior_{extra}_hull", f"conditioned_{extra}_hull",
                                             f"assessable_conditioned_{extra}_hull")))
        result.update(steps=q["steps"], window=q["window"])
        originals = calibrated_originals.Originals(store, request, budget, diagnostic="DISSIPATIVE_WINDOW")
        _evaluate(value, q, originals, result, budget, materials)
        result.update(status="OPEN", originals=sorted(originals.documents))
        canonical(result, budget.limits)
        return result
    except VerificationError as error:
        if error.status != "RESOURCE_LIMIT" and error.code != "UNRESOLVED_OBLIGATION":
            raise
        result.pop("worlds", None)
        result.pop("calibration_chains", None)
        return {**result, **unavailable, "status": error.status, "result_kind": "unresolved", "conditioned_fit_status": "unresolved",
                "diagnostic": error.diagnostic(), "originals": sorted(originals.documents) if originals is not None else []}
