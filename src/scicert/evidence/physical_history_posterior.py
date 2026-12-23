"""Conditional posteriors for registered continuous affine physical histories.

The adopted statistical law makes the shared coordinates uniform on the
constrained nuisance domain. Each fitted instrument reading has a triangular
error density centered on its simulated response, with the instrument's
original absolute error as its bandwidth in canonical units. The readings
are conditionally independent given the world and the *same* coordinates.
Version 2 admits deterministic response error bounds. It encloses the
posteriors across admissible responses without assigning the errors a law.
"""
from fractions import Fraction

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.measures import unit
from ..numerics import closed_intervals, continuous_forward
from ..numerics.rational import rational
from ..packages.evidence import original_bytes
from . import affine_history_integrals, affine_worlds, continuous_history as history, finite_world_measurements as model
from . import history_discrimination

REQUEST = "scicert-physical-history-posterior-request/1"
RESULT = "scicert-physical-history-posterior-result/1"
BOUNDED_REQUEST = "scicert-physical-history-posterior-request/2"
BOUNDED_RESULT = "scicert-physical-history-posterior-result/2"
LAW = "uniform-on-constrained-nuisance-domain/conditionally-independent-triangular-readings/v1"


def _priors(scenarios, worlds):
    model._inventory(scenarios, 1)
    priors = {}
    for name, weights in scenarios.items():
        require(type(weights) is dict and weights.keys() == worlds.keys(), "PHYSICAL_POSTERIOR_PRIOR_ROSTER")
        values = {w: rational(q, 256) for w, q in weights.items()}
        require(all(p >= 0 for p in values.values()) and sum(values.values()) == 1, "PHYSICAL_POSTERIOR_PRIOR_MASS")
        priors[name] = values
    return priors


def _prior_planes(ref, bounds):
    axes = tuple(bounds)
    require(1 <= len(axes) <= 2, "UNSUPPORTED_PHYSICAL_POSTERIOR_DIMENSION")
    require(continuous_forward.TARGET_REMAINDER not in axes, "CONTINUOUS_FORWARD_RESERVED_AXIS")
    planes = []
    for label, (coefficients, upper) in affine_worlds._prior(ref, bounds, axes).items():
        if label[0] == "prior":
            # The integrator clips against c + ax + by >= 0; the original row is A.z <= upper.
            slope_y = -coefficients[1] if len(axes) == 2 else Fraction(0)
            planes.append((upper, -coefficients[0], slope_y))
    return planes


def _response(computed, expected_type):
    require(computed.kind == expected_type, "PHYSICAL_POSTERIOR_RESPONSE_UNIT")
    n = len(computed.coefficients)
    terms = {(0,) * n: computed.constant}
    for i, coefficient in enumerate(computed.coefficients):
        if coefficient:
            terms[tuple(int(i == j) for j in range(n))] = coefficient
    return history.Response(terms, computed.reduction_error, computed.structural_error)


def _histories(ref, target_type, bounds, observations, reading_pins, document, budget, trajectory_reduction):
    probes = {None: ref["probes"]["target"], **ref["probes"]["channels"]}
    original_ages = {name: observation[0] for name, observation in observations.items()}
    channel_types = {name: unit(channel["unit"], budget)[0] for name, channel in ref["channels"].items()}
    laws, histories, age_bounds = {}, {}, {}
    for world, spec in sorted(ref["worlds"].items()):
        model._fields(spec, ("dynamics",))
        pin = spec["dynamics"]
        require(type(pin) is str and pin not in reading_pins, "FINITE_WORLD_FORWARD_LEAKAGE")
        if pin not in laws:
            responses = continuous_forward.evaluate(document(pin), bounds, probes, original_ages, budget,
                                                    trajectory_reduction=trajectory_reduction)
            target = _response(responses[None], target_type)
            outputs = {name: _response(responses[name], kind) for name, kind in channel_types.items()}
            laws[pin] = (target, outputs), {name: response.age for name, response in responses.items()}
        histories[world], age_bounds[world] = laws[pin]
    return histories, sorted(laws), age_bounds


def reading_likelihood(ref, observations, withheld, budget):
    require(type(withheld) is list and all(type(k) is str and k in observations for k in withheld)
            and len(set(withheld)) == len(withheld), "PHYSICAL_POSTERIOR_WITHHELD_CHANNELS")
    channels, instruments = {}, {}
    for name, observation in observations.items():
        if isinstance(observation, model.PlannedInstrument):
            require(name in withheld, "PHYSICAL_POSTERIOR_PLANNED_REQUIRES_WITHHOLDING")
            age, width, center = observation.age, observation.half_width, None
        elif isinstance(observation, model.IntervalObservation):
            require(name in withheld, "PHYSICAL_POSTERIOR_INTERVAL_REQUIRES_CENSORING")
            age, width, center = observation.age, observation.half_width, None
        else:
            age, _, _, low, high = observation
            width = budget.fraction((high - low) / 2)
            center = None if name in withheld else budget.fraction((low + high) / 2)
        require(name in withheld or width > 0, "PHYSICAL_POSTERIOR_FITTED_BANDWIDTH")
        channel = ref["channels"][name]
        channels[name] = (channel["unit"], center, width)
        instruments[name] = {"source": channel["source"], "quantity": channel["quantity"], "support": channel["support"],
                             "time_datum": ref["probes"]["channels"][name]["time_datum"],
                             "registered_age_seconds": history._wire(age), "canonical_quantity_type": channel["unit"]["type"],
                             "triangular_half_width": history._text_q(width), "role": "withheld" if center is None else "fit"}
        if center is not None:
            instruments[name]["observed_value"] = history._text_q(center)
        elif isinstance(observation, model.PlannedInstrument):
            instruments[name]["role"] = "planned"

    return channels, instruments


def conditioning_inputs(q, ref, observations, bounds, budget):
    planes = _prior_planes(ref, bounds)
    priors = _priors(q["history_priors"], ref["worlds"])
    withheld = q["withheld_channels"]
    channels, instruments = reading_likelihood(ref, observations, withheld, budget)
    if "discrimination_channels" in q:
        history_discrimination.check_selection(q["discrimination_channels"], withheld, channels)
    study = {"model_identity": ref["model_id"], "target_coordinate": ref["target_coordinate"],
             "reported_units": "canonical-reference-coordinates-of-registered-charts",
             "nuisance_axes": list(bounds), "withheld_channels": withheld,
             "fitted_channel_count": len(channels) - len(withheld), "instruments": instruments,
             "target_time_datum": ref["probes"]["target"]["time_datum"]}
    return study, planes, priors, channels


def _conditioning(q, ref, observations, bounds, budget):
    study, planes, priors, channels = conditioning_inputs(q, ref, observations, bounds, budget)
    model._fields(q["event"], ("lower", "upper"))
    event = model._interval([q["event"]["lower"], q["event"]["upper"]])
    return {**study, "target_event": q["event"]}, planes, priors, channels, event


def _posteriors(totals, priors, withheld, enclosed, *, ordering=None):
    posterior = history._bounded_posterior if enclosed else history._exact_posterior
    reports = {scenario: posterior(totals, prior, ordering, withheld)[0] for scenario, prior in priors.items()}
    statuses = {p["status"] for p in reports.values()}
    if statuses == {"ZERO_EVIDENCE"}:
        kind = "zero-evidence"
    elif "BOUNDED" not in statuses:
        kind = "unresolved"
    elif statuses != {"BOUNDED"}:
        kind = "partially-defined-posterior"
    else:
        kind = "outer-enclosure" if enclosed else "exact-model-conditional-posterior"
    return kind, reports


def probability_across_priors(reports, field="target_event_probability"):
    """Return an unconditional-on-prior-choice enclosure only if every registered scenario is defined."""
    if any(report["status"] != "BOUNDED" for report in reports.values()):
        return None
    bounds = [tuple(map(closed_intervals.endpoint, report[field])) for report in reports.values()]
    return history._wire((min(lo for lo, _ in bounds), max(hi for _, hi in bounds)))


def _evaluate(q, value, document, budget, result):
    from . import calibrated_proxy_history

    ref = document(value["model_digest"])
    if type(ref) is dict and ref.get("format") == calibrated_proxy_history.MODEL:
        from . import calibrated_proxy_posterior
        calibrated_proxy_posterior.evaluate(q, ref, document, budget, result)
        return
    require(type(ref) is dict and ref.get("format") == model.CONTINUOUS_FORMAT,
            "UNSUPPORTED_PHYSICAL_POSTERIOR_MODEL")
    task = {"target_id": value["target_id"], "target_coordinate": ref.get("target_coordinate")}
    chart, observations, bounds, reading_pins = model.read_study(ref, task, document, budget)
    bounds = dict(sorted(bounds.items()))
    study, planes, priors, channels, event = _conditioning(q, ref, observations, bounds, budget)
    withheld = q["withheld_channels"]
    histories, law_pins, ages = _histories(ref, chart[0], bounds, observations, reading_pins, document, budget,
                                            q.get("trajectory_reduction", continuous_forward.ORIGIN_REDUCTION))
    enclosed = False
    if q["format"] == BOUNDED_REQUEST:
        result["probe_age_bounds_seconds"] = {
            world: {"target": history._wire(age[None]),
                    "channels": {name: history._wire(age[name]) for name in channels}}
            for world, age in ages.items()}
        enclosed = any(response.approximation or response.structural
                       for target, outputs in histories.values() for response in (target, *outputs.values()))
        result["propagated_error_bounds"] = {
            world: {"target": target.error_bounds(), "channels": {k: v.error_bounds() for k, v in outputs.items()}}
            for world, (target, outputs) in histories.items()}
        result["physical_response_reduction_and_structural_radii_zero"] = not enclosed
        result["integration_method"] = history.BOUNDED_METHOD if enclosed else history.EXACT_METHOD

    axes = tuple(bounds.values())
    if enclosed:
        from . import bounded_affine_history_integrals
        totals, counts = bounded_affine_history_integrals.integrate(
            axes, histories, channels, event, budget, withheld, prior_planes=planes)
        support_field = "target_support_outer_enclosure"
    else:
        totals, counts = affine_history_integrals.integrate(
            axes, histories, channels, event, budget, ordering=None, withheld=withheld, prior_planes=planes)
        support_field = "target_support_closure"

    kind, posteriors = _posteriors(totals, priors, withheld, enclosed)
    if "discrimination_channels" in q:
        uncertain = {world: {name for name, response in outputs.items() if response.approximation or response.structural}
                     for world, (_, outputs) in histories.items()}
        study["discrimination"] = history_discrimination.report(q["discrimination_channels"], withheld, channels,
                                                               totals, priors, uncertain, budget)
    budget.tick()
    result.update({**study, "status": "OPEN", "result_kind": kind,
            "physical_response_reduction_and_structural_radii_zero": not enclosed,
            "measurement_digests": sorted(reading_pins), "simulation_digests": law_pins,
            "cell_counts": counts, "histories": {k: {"dynamics": ref["worlds"][k]["dynamics"],
                "evidence": history._wire(row["evidence"]),
                support_field: history._wire(row["support"])} for k, row in totals.items()},
            "posteriors": posteriors})


def evaluate_source(value, store, request, *, budget=None):
    """Bind a posterior request to its physical study and reconstruct every original response."""
    from ..packages.measurement_inference import check_arguments

    check_arguments("history_posterior", value)
    budget = Budget(Limits(input_integer_bits=256, arithmetic_bits=8192)) if budget is None else budget
    require(isinstance(budget, Budget) and type(request) is bytes, "PHYSICAL_POSTERIOR_REQUEST")
    result = {"format": RESULT, "request_sha256": raw_digest(request), "model_digest": value["model_digest"],
              "target_id": value["target_id"], "law": LAW, "withheld_observations_used_in_likelihood": False,
              "conditional_on_submitted_history_family": True, "kernel_checked": False,
              "empirical_prior_or_likelihood_validity_established": False, "training_reward_eligible": False}
    opened = set()

    def document(pin):
        budget.tick()
        raw = original_bytes(store, pin, error_code="PHYSICAL_POSTERIOR_ORIGINAL", nonempty=True)
        doc = decode(raw, budget.limits)
        opened.add(pin)
        return doc

    token = history._budget.set(budget)
    try:
        q = decode(request, budget.limits)
        fields = {"format", "model_digest", "target_id", "law", "history_priors", "event", "withheld_channels"}
        if type(q) is dict and q.get("format") == BOUNDED_REQUEST:
            fields.update(q.keys() & {"trajectory_reduction", "discrimination_channels"})
        model._fields(q, fields)
        require(q["format"] in (REQUEST, BOUNDED_REQUEST) and q["model_digest"] == value["model_digest"]
                and q["target_id"] == value["target_id"], "PHYSICAL_POSTERIOR_REQUEST_BINDING")
        require(q["law"] == LAW, "UNSUPPORTED_PHYSICAL_POSTERIOR_LAW")
        if q["format"] == BOUNDED_REQUEST:
            trajectory_reduction = q.get("trajectory_reduction", continuous_forward.ORIGIN_REDUCTION)
            require(trajectory_reduction in (continuous_forward.ORIGIN_REDUCTION, continuous_forward.CENTERED_REDUCTION),
                    "UNSUPPORTED_CONTINUOUS_FORWARD_REDUCTION")
            result.update(format=BOUNDED_RESULT, discrepancy_probability_law_assumed=False,
                          trajectory_reduction=trajectory_reduction,
                          probe_age_bounds_domain="registered-nuisance-axis-box",
                          discrepancy_model="pointwise-additive-reduction-and-structural-error-bounds/v1",
                          empirical_coverage_established=False)
        header = result.copy()
        _evaluate(q, value, document, budget, result)
        if "calibration_digests" in result or "discrimination" in result:
            try:
                canonical({**result, "originals": sorted(opened)}, budget.limits)
            except VerificationError:
                result = header
                raise
    except VerificationError as error:
        if error.status != "RESOURCE_LIMIT" and error.code != "UNRESOLVED_OBLIGATION":
            raise
        result.pop("discrimination", None)
        result.update(status=error.status, result_kind="unresolved", diagnostic=error.diagnostic(), posteriors=None)
    finally:
        history._budget.reset(token)
    return {**result, "originals": sorted(opened)}
