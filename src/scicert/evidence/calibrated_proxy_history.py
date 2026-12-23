"""Condition shared physical histories on dated readings through registered proxy curves."""
from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.measures import unit
from ..numerics import calibrated_history_projection, continuous_forward, proxy_calibration
from ..numerics.closed_intervals import union
from ..packages.evidence import original_bytes
from . import affine_worlds, calibrated_originals, continuous_forward_worlds, finite_world_measurements as model, forward_worlds


MODEL = "scicert-calibrated-physical-history-model/1"
REQUEST = "scicert-calibrated-history-set-request/1"
RESULT = "scicert-calibrated-history-set-result/1"


def read_study(wrapper, target_id, document, budget, *, censored_channels=(), planned_channels=()):
    """Bind each measurement and transfer curve to the original physical study."""
    model._fields(wrapper, ("format", "physical_model", "calibrations"))
    require(wrapper["format"] == MODEL, "CALIBRATED_HISTORY_MODEL")
    ref = document(wrapper["physical_model"])
    require(type(ref) is dict and ref.get("format") == model.CONTINUOUS_FORMAT, "CALIBRATED_HISTORY_PHYSICAL_MODEL")
    task = {"target_id": target_id, "target_coordinate": ref.get("target_coordinate")}
    chart, observations, bounds, readings = model.read_study(ref, task, document, budget, censored_channels=censored_channels,
                                                            planned_channels=planned_channels)
    require(continuous_forward.TARGET_REMAINDER not in bounds, "CONTINUOUS_FORWARD_RESERVED_AXIS")
    pins = wrapper["calibrations"]
    require(type(pins) is dict and pins.keys() == observations.keys()
            and all(type(pin) is str for pin in pins.values()), "CALIBRATED_HISTORY_CHANNEL_ROSTER")
    reserved = readings | set(pins.values()) | {wrapper["physical_model"]}
    require(readings.isdisjoint(pins.values()), "CALIBRATED_HISTORY_ORIGINAL_ROLES")
    for world in ref["worlds"].values():
        model._fields(world, ("dynamics",))
        require(type(world["dynamics"]) is str and world["dynamics"] not in reserved,
                "CALIBRATED_HISTORY_ORIGINAL_ROLES")
    documents = {pin: document(pin) for pin in sorted(set(pins.values()))}
    return ref, chart[0], observations, dict(sorted(bounds.items())), readings, {
        name: (pin, documents[pin]) for name, pin in pins.items()}


def responses_for(law, ref, bounds, observations, curve_docs, target_kind, trajectory_reduction, budget, *,
                  prepared_chains=None):
    probes = ref["probes"]["channels"]
    ages = {name: observation[0] for name, observation in observations.items()}
    responses = continuous_forward.evaluate(
        law, bounds, {None: ref["probes"]["target"], **probes}, ages, budget, trajectory_reduction=trajectory_reduction)
    return calibrate_responses(responses, ref, curve_docs, target_kind, budget, prepared_chains=prepared_chains)


def calibrate_responses(responses, ref, curve_docs, target_kind, budget, *, prepared_chains=None):
    probes = ref["probes"]["channels"]
    target = responses[None]
    require(target.kind == target_kind, "FINITE_WORLD_TARGET_UNIT")
    channels = {}
    for name, probe in probes.items():
        channel = ref["channels"][name]
        response = responses[name]
        pin, document = curve_docs[name]
        curve = proxy_calibration.read_curve(
            document, state=probe["state"], quantity=channel["quantity"], support=channel["support"],
            time_datum=probe["time_datum"], input_kind=response.kind, output_kind=unit(channel["unit"], budget)[0],
            budget=budget, original_pin=pin, prepared_chains=prepared_chains)
        channels[name] = response, curve
    return target, channels


def _report_world(projection, prior_rows, axes, target, channels, observations, curve_docs, budget, *, attainable=True):
    def interval(bounds):
        return [affine_worlds._wire_fraction(q, budget) for q in bounds]

    def extrema(labels, certificate):
        return forward_worlds._extrema(labels, axes, certificate, budget)

    probes = {}
    for name, (response, curve) in channels.items():
        p = projection["channels"][name]
        probes[name] = {
            **continuous_forward_worlds._response_details(response, budget),
            "curve": curve_docs[name][0], "calibration_domain": interval(curve.domain),
            "calibration_output_discrepancy": affine_worlds._wire_fraction(curve.discrepancy, budget),
            "reading_age_bounds": interval(observations[name][0]), "reading_bounds": interval(observations[name][-2:]),
            "prior_input_enclosure": interval(p["prior_enclosure"]),
            "prior_nominal_extrema": extrema(prior_rows, p["prior_projection"]),
            "calibration_preimage": forward_worlds.wire_intervals(p["preimage"], budget),
            "nominal_input_bands": forward_worlds.wire_intervals(p["nominal_bands"], budget),
        }
    exact = (attainable and target.reduction_error == target.structural_error == 0 and all(
        r.reduction_error == r.structural_error == curve.discrepancy == 0 for r, curve in channels.values()))
    target_field = "identified_target_intervals" if exact else "target_enclosure_intervals"
    prior_field = "prior_target_intervals" if exact else "prior_target_enclosure_intervals"
    return {
        "result_kind": "exact-attainable-set" if exact else "outer-enclosure",
        prior_field: [interval(projection["prior_interval"])],
        target_field: forward_worlds.wire_intervals(projection["conditioned_intervals"], budget),
        "target": {**continuous_forward_worlds._response_details(target, budget),
                   "prior_nominal_extrema": extrema(prior_rows, projection["prior_projection"])},
        "channels": probes, "branches" if exact else "relaxation_branches": [
            {"bands": branch["bands"], "nominal_target_extrema": extrema(branch["row_labels"], branch["projection"]),
             "target_interval" if exact else "target_enclosure": interval(branch["interval"])}
            for branch in projection["branches"]],
        "infeasible_prefixes": [
            {"bands": branch["bands"], "contradiction": forward_worlds._weights(
                branch["row_labels"], branch["multipliers"], budget)} for branch in projection["exclusions"]],
    }


def _evaluate(wrapper, target_id, reduction, document, budget, raw_projections=None):
    ref, target_kind, observations, bounds, readings, curves = read_study(wrapper, target_id, document, budget)
    prepared_chains = proxy_calibration.PreparedChains(budget)

    def response_for(pin):
        target, channels = responses_for(document(pin), ref, bounds, observations, curves, target_kind, reduction, budget,
                                         prepared_chains=prepared_chains)
        return target, channels, {}, True

    return project_study(wrapper, ref, observations, bounds, readings, curves, response_for, budget, raw_projections)


def project_study(wrapper, ref, observations, bounds, readings, curves, response_for, budget, raw_projections=None):
    """Project all models using the original prior rows, sensor curves and coherent reading assignments."""
    axes = tuple(bounds)
    prior = affine_worlds._prior(ref, bounds, axes)
    cache, worlds, prior_intervals, conditioned, retained = {}, {}, [], [], []
    exact = True
    for name, spec in sorted(ref["worlds"].items()):
        pin = spec["dynamics"]
        if pin not in cache:
            target, channels, details, attainable = response_for(pin)
            inputs = {k: (*pair, observations[k][-2:]) for k, pair in channels.items()}
            projection = calibrated_history_projection.project(prior, axes, target, inputs, budget)
            if raw_projections is not None:
                raw_projections[pin] = prior, target, channels, projection, observations, curves
            report = _report_world(projection, tuple(prior), axes, target, channels, observations, curves, budget,
                                   attainable=attainable)
            report.update(details)
            cache[pin] = report, projection["prior_interval"], projection["conditioned_intervals"]
        report, before, after = cache[pin]
        exact &= report["result_kind"] == "exact-attainable-set"
        worlds[name] = {"dynamics": pin, **report}
        prior_intervals.append(before)
        conditioned.extend(after)
        if after:
            retained.append(name)
    intervals = union(conditioned)
    if not intervals:
        status = "empty-world-class"
    elif not exact:
        status = "outer-enclosure-model-conditional/v1"
    elif len(intervals) == 1 and intervals[0][0] == intervals[0][1]:
        status = "point-model-conditional/v1"
    else:
        status = "set-model-conditional/v1"
    finding = {"result_kind": "exact-attainable-set" if exact else "outer-enclosure", "identification_status": status,
            "prior_target_intervals" if exact else "prior_target_enclosure_intervals":
                forward_worlds.wire_intervals(union(prior_intervals), budget),
            "identified_target_intervals" if exact else "target_enclosure_intervals":
                forward_worlds.wire_intervals(intervals, budget),
            "retained_worlds" if exact else "possibly_retained_worlds": retained, "worlds": worlds,
            "nuisance_axes": list(axes), "model_identity": ref["model_id"], "physical_model": wrapper["physical_model"],
            "target_coordinate": ref["target_coordinate"], "measurement_digests": sorted(readings),
            "simulation_digests": sorted(cache), "calibrations": wrapper["calibrations"]}
    calibrated_originals.report_calibration_chains(finding, curves, budget)
    return finding


def evaluate_source(value, store, request, *, budget=None, raw_projections=None):
    from ..packages.measurement_inference import CALIBRATED, check_arguments

    check_arguments(CALIBRATED, value)
    budget = budget or Budget(Limits(input_integer_bits=256, arithmetic_bits=8192))
    q = decode(request, budget.limits)
    model._fields(q, ("format", "model_digest", "target_id", "trajectory_reduction"))
    require(q["format"] == REQUEST and all(q[k] == value[k] for k in ("model_digest", "target_id")),
            "CALIBRATED_HISTORY_REQUEST")
    reduction = q["trajectory_reduction"]
    require(reduction in (continuous_forward.ORIGIN_REDUCTION, continuous_forward.CENTERED_REDUCTION),
            "UNSUPPORTED_CONTINUOUS_FORWARD_REDUCTION")
    opened = set()

    def document(pin):
        budget.tick()
        data = original_bytes(store, pin, error_code="CALIBRATED_HISTORY_ORIGINAL", nonempty=True)
        opened.add(pin)
        return decode(data, budget.limits)

    base = {"format": RESULT, "model_digest": q["model_digest"], "target_id": q["target_id"],
            "request_sha256": raw_digest(request), "trajectory_reduction": reduction,
            "reported_units": "canonical-reference-coordinates-of-registered-charts",
            "calibration_empirically_established": False, "kernel_checked": False,
            "empirical_qualification_established": False}
    try:
        report = _evaluate(document(q["model_digest"]), q["target_id"], reduction, document, budget, raw_projections)
        result = {**base, **report, "status": "OPEN", "originals": sorted(opened)}
        # Budget the complete wire result, including worlds that reuse a simulation.
        canonical(result, budget.limits)
        return result
    except VerificationError as error:
        if error.status != "RESOURCE_LIMIT" and error.code != "UNRESOLVED_OBLIGATION":
            raise
        return {**base, "status": error.status, "result_kind": "unresolved", "originals": sorted(opened),
                "identification_status": "unresolved-model-conditional/v1", "diagnostic": error.diagnostic()}
