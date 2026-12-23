"""Conditional error transport for the four-store catchment source contract."""
from fractions import Fraction as Q
from hashlib import sha256

from scicert.numerics.uncertainty_worlds import project_first_samples

from . import encoded, forecast_bounds, forecast_calibration, forecast_conditions
from .balance import wire
from .forecast_generator import bounded_step, derive


def _project(closing, capacity):
    """Limit growth of squared rational denominators after auditing the exact step."""
    scale = 1 << 96
    state = {k: Q(round(q * scale), scale) for k, q in closing.items()}
    state["soil"] = min(state["soil"], capacity)
    return state, {k: q-closing[k] for k, q in state.items()}


def trajectory(model, area, parameters, opening, blocks, step, generator=None, *,
               rounding=None, inputs=None, observations=None):
    """Integrate the submitted source. An hourly mean is delivered volume over 3600 s."""
    if step <= 0 or 3600 % step:
        raise ValueError("Each substep must tile a forecast hour")
    generator = generator or derive(model, parameters)
    state, errors, means = opening, [], []
    accumulated = projected_error = signed_change = Q(0)
    trace = sha256()
    for block in blocks:
        seconds = block["end"] - block["start"]
        if seconds <= 0 or seconds % 3600:
            raise ValueError("Forcing interval must contain integral hours")
        weather = {k: block[k] for k in ("precipitation", "potential_evaporation")}
        weather["duration"] = Q(step)
        operator = generator.segment(weather)
        for _ in range(seconds // 3600):
            volume = Q(0)
            if observations is not None:
                wetting = evaporation = quick = Q(0)
                before, correction = state, signed_change
            for _ in range(3600 // step):
                witness, local_error = bounded_step(model, parameters, state, weather, operator)
                if witness.residual != 0:
                    raise ValueError("Catchment mass balance is open")
                accumulated += local_error
                volume += witness.outlet
                if observations is not None:
                    wetting += witness.transfers["infiltration"]
                    evaporation += witness.transfers["evaporation"]
                    quick += witness.transfers["direct"] + witness.transfers["saturation"]
                state = witness.closing
                event = [state, witness.transfers]
                if generator.nonlinear:
                    state, delta = _project(state, generator.capacity)
                    projected_error += sum(map(abs, delta.values()), Q(0))
                    signed_change += sum(delta.values(), Q(0))
                    event.extend((delta, state))
                trace.update(encoded([{k: wire(q) for k, q in row.items()}
                                      for row in event]) + b"\n")
            if "volumes" in block:
                if inputs is None or seconds != 3600:
                    raise ValueError("Boundary jumps require hourly support and input errors")
                # The mean for this hour is already fixed. The terminal impulse
                # affects the next hour. Prior impulse errors are in inputs.
                through = 3600 * sum(inputs[len(means)].values(), Q(0)) / area
                state = forecast_conditions.jump(state, accumulated + projected_error + through,
                                                 area, block["volumes"], block["volume_errors"])
                if observations is not None:
                    # The error transported by the augmented map bounds each
                    # retained stock and each reset exterior sink. Internal
                    # gross transfers do not inherit a sink error radius.
                    pre = accumulated + projected_error + through
                    post = pre + sum(block["volume_errors"], Q(0))/area
                    observations.append({
                        "end": block["end"], "opening_m": {k: wire(v) for k,v in before.items()},
                        "closing_after_controls_m": {k: wire(v) for k,v in state.items()},
                        "closing_joint_radius_m": wire(post),
                        "projection_change_m": wire(signed_change-correction),
                        "evaporation_m": wire(evaporation), "evaporation_radius_m": wire(pre),
                        "infiltration_m": wire(wetting), "quick_input_m": wire(quick),
                        "internal_transfer_radius_m": None,
                        "scope": "conditional_four_store_depths_and_exterior_sink_only"})
                trace.update(encoded({"jump_m3": list(map(wire, block["volumes"])),
                                      "channel_after_m": wire(state["channel"]),
                                      "snow_m": {k: wire(v) for k, v in block["snow"].items()}}) + b"\n")
            means.append(area * volume / 3600)
            # Resetting an hourly accumulator cannot increase the 1-norm.
            errors.append(area * (accumulated + projected_error) / 3600)
            if rounding is not None:
                rounding.append({"signed_water_change_m": signed_change,
                                 "radius_m3_s": area * projected_error / 3600})
            if len(means) == 6:
                return means, errors, "sha256:" + trace.hexdigest()
    raise ValueError("Missing forecast hour")


def disturbance(area, opening_error, blocks, norms):
    """Integrate the source-derived forcing norms over true admissible trajectories."""
    return [sum(row.values(), Q(0)) for row in forecast_bounds.contributions(area, opening_error, blocks, norms)]


def _round_outward(value, radius):
    # Bound the denominator of published means and scoring sums. No rounded
    # value feeds a storage update, probability, crossing or policy choice.
    scale = 10**6
    center = Q(round(value * scale), scale)
    allowance = radius + abs(center - value)
    return center, Q(-(-allowance * scale // 1), scale)


def _paths(model, basin, window):
    """Preserve the same weather conditionals under each regional scenario."""
    checkpoint = window["origin"]["checkpoint"]
    if "scenarios" not in basin:
        params, opening, widths = basin["parameters"], window["opening"], checkpoint["errors"]
        generator = derive(model, params)
        initial, radius = generator.initial(opening, widths, basin["area"])
        for name, member in sorted(window["members"].items()):
            yield None, name, member, member["weight"], params, opening, widths, generator, initial, radius
        return
    if checkpoint["scenarios"].keys() != basin["scenarios"].keys():
        raise ValueError("Missing regional state. Do not renormalize the surviving paths")
    for case, mass in sorted(basin["scenarios"].items()):
        params = basin["alternatives"][case]["parameters"]
        state = checkpoint["scenarios"][case]
        opening = state["opening"]
        error = sum(state["terms"].values(), Q(0))
        generator = derive(model, params)
        # Initial discharge is a linear functional. The largest absolute
        # coefficient times the joint L1 radius bounds its error.
        initial, _ = generator.initial(opening, dict.fromkeys(opening, Q(0)), basin["area"])
        coefs = generator.coefficients["outlet"]["fixed"]
        radius = basin["area"] * error * max(abs(coefs.get(k, 0)) for k in opening)
        for name, member in sorted(window["members"].items()):
            if "schedule" in checkpoint:
                member = forecast_conditions.hourly(member, state, checkpoint["schedule"])
            yield (case, name, member, mass*member["weight"], params, opening,
                   {"history_l1": error}, generator, initial, radius)


def distribution(model, basin, window, seconds, policy=None):
    """Propagate joint paths. Marginal hour probabilities cannot be added."""
    area, threshold = basin["area"], basin["threshold"]
    requests = {}
    opening_mean = opening_radius = Q(0)
    extra_output = forecast_bounds.allowance(policy)
    blocked = "open_physical_allowances" if policy is not None and policy["open_terms"] else None
    sums, errors = [Q(0)] * 6, [Q(0)] * 6
    low, high = [None] * 6, [None] * 6
    p_lower = p_center = p_upper = Q(0)
    # Even with exact integration, the declared input allowances would
    # remain. Bound the best attainable lower and upper probabilities using
    # the valid numerical interval for each exact nominal hourly mean.
    best_lower = best_upper = exceed = Q(0)
    paths = []
    for case, name, member, weight, params, opening, uncertainty, generator, initial, initial_error in _paths(
            model, basin, window):
        initial_error += extra_output
        opening_mean += weight*initial
        opening_radius += weight*initial_error
        requests[case] = generator.request
        if case is not None and "boundary_method" in basin["alternatives"][case]:
            requests[case] = {"interior": generator.request,
                              "downstream": basin["alternatives"][case]["boundary_method"],
                              "applicability": basin["origin"]["processes"],
                              "fixed_reference_applicable": False}
        if not weight > 0:
            raise ValueError("Each member needs a positive weight")
        rounding = []
        observations = [] if "processes" in basin.get("origin", {}) else None
        parts = forecast_bounds.contributions(area, uncertainty, member["blocks"], generator.weather_norms)
        flows, radii, trace = trajectory(model, area, params, opening, member["blocks"], seconds, generator,
                                         rounding=rounding, inputs=parts, observations=observations)
        boundary = [sum(row.values(), Q(0)) for row in parts]
        budget = forecast_bounds.member(policy, initial, initial_error, parts, flows, radii, threshold,
                                        rounding=rounding)
        conditioned = "volumes" in member["blocks"][0]
        if conditioned:
            # A finite derivative across a jump requires its own justification.
            budget["instantaneous"] = {"status": "OPEN_AT_BOUNDARY_JUMPS"}
        if budget["instantaneous"]["status"] == "INCOMPATIBLE_POINTS":
            blocked = "incompatible_instantaneous_rate"
        possible, certain = [], []
        opening_image = None if budget["unbounded_terms"] else (max(Q(0), initial - initial_error), initial + initial_error)
        sampled_images = [(0, opening_image)]
        could_guarantee = always_possible = False
        for hour, (flow, radius, extra) in enumerate(zip(flows, radii, boundary, strict=True)):
            extra += extra_output
            sums[hour] += weight * flow
            errors[hour] += weight * radius
            lower = max(Q(0), flow - radius - extra)
            upper = flow + radius + extra
            if policy is not None:
                sampled_images.append((hour + 1, None if budget["unbounded_terms"] else (lower, upper)))
            could_guarantee |= flow + radius - extra >= threshold
            always_possible |= flow - radius + extra >= threshold
            if lower >= threshold:
                certain.append(hour + 1)
            if upper >= threshold:
                possible.append(hour + 1)
            low[hour] = lower if low[hour] is None else min(low[hour], lower)
            high[hour] = upper if high[hour] is None else max(high[hour], upper)
        # Ongoing floods belong in the exceedance forecast but are not new
        # crossings. An ambiguous initial state can only support the upper bound.
        if initial + initial_error < threshold and could_guarantee:
            best_lower += weight
        if initial - initial_error < threshold and always_possible:
            best_upper += weight
        if initial + initial_error < threshold and certain:
            p_lower += weight
        if max(flows) >= threshold:
            exceed += weight
            if initial < threshold:
                p_center += weight
        if initial - initial_error < threshold and possible:
            p_upper += weight
        evidence = {"member": name, "weight": wire(weight), "trace_sha256": trace, "error_budget": budget,
                    "hourly_m3_s": list(map(wire, flows)), "numerical_radius_m3_s": list(map(wire, radii)),
                    "input_radius_m3_s": list(map(wire, boundary)),
                    "first_possible_high_h": min(possible, default=None),
                    "first_guaranteed_high_by_h": min(certain, default=None)}
        if policy is not None:
            evidence["sampled_attainment"] = {
                **project_first_samples(sampled_images, (threshold, threshold), "at_or_above"),
                "support": "issued_opening_instant_and_six_hourly_mean_labels",
                "opening_label": 0,
                "scope": "conditional_one_weather_member_under_its_declared_perturbation_bounds",
                "continuous_passage": "OPEN_FROM_SAMPLED_LABELS",
            }
        if case is not None:
            evidence.update(regional_scenario=case, conditional_weather_weight=wire(member["weight"]),
                            opening_flow_m3_s=wire(initial), opening_radius_m3_s=wire(initial_error))
        if observations is not None:
            if len(observations) != 6:
                raise ValueError("Missing process observations on the six announced hours")
            evidence["process_predictions"] = observations
        if conditioned:
            evidence["conditions"] = [
                {"end": b["end"], "liquid_m_s": wire(b["precipitation"]),
                 "snow_m": {k: wire(v) for k,v in b["snow"].items()},
                 "addition_release_demand_m3": list(map(wire, b["volumes"])),
                 "volume_error_m3": list(map(wire, b["volume_errors"]))} for b in member["blocks"]]
        paths.append(evidence)
    if not paths or sum(Q(x["weight"]) for x in paths) != 1:
        raise ValueError("Incomplete probability distribution")
    projected = next((hour for hour, value in enumerate(sums, 1) if value >= threshold), None)
    means, bounds = zip(*(_round_outward(x, r) for x, r in zip(sums, errors, strict=True)), strict=True)
    scale = 10**6
    envelope = tuple((Q(lo * scale // 1, scale), Q(-(-hi * scale // 1), scale))
                     for lo, hi in zip(low, high, strict=True))
    calibration = {"status": "OPEN_CALIBRATION"} if policy is None else policy["calibration"]
    request = requests[None] if None in requests else {"regional_methods": requests}
    return {"method_request": request, "paths": paths, "hourly": means, "errors": bounds, "envelope": envelope,
            "unavailable_reason": blocked,
            "scenario_mass_scope": "one_weight_per_complete_path_not_empirical_event_probability",
            "conditional_calibration": forecast_calibration.band(calibration, means),
            "mean_publication_roundoff_m3_s": [abs(c-x) for c, x in zip(means, sums, strict=True)],
            "maximum_removable_probability_width": (p_upper-p_lower) - (best_upper-best_lower)
                if best_upper >= best_lower else p_upper-p_lower,
            "initial": opening_mean, "initial_error": opening_radius, "projected_lead_h": projected,
            "ceiling_on_guaranteed": best_lower, "floor_on_possible": best_upper,
            "exceedance_probability": exceed, "probability": p_center, "lower": p_lower, "upper": p_upper}
