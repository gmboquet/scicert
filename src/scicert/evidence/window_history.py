"""Project exact quadratic time-window functionals through the original calibrated sensor fit."""
from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..numerics import calibrated_history_projection, continuous_forward, history_window, proxy_calibration
from ..numerics.closed_intervals import union
from .calibrated_originals import Originals, read_physical
from . import affine_worlds, calibrated_proxy_history as calibrated, finite_world_measurements as model, forward_worlds


REQUEST = "scicert-window-history-set-request/1"
RESULT = "scicert-window-history-set-result/1"
EXACT = "exact-attainable-set"
OUTER = "outer-enclosure"


def read_registered(value, originals, budget):
    """Bind the window, physical histories, transfer curves and dated readings to distinct original roles."""
    wrapper, ref, kind, observations, bounds, readings, curves = read_physical(value, originals, budget)
    doc = originals.adopt(value["window_digest"], "window")
    window = history_window.read_window(doc, value["target_id"], ref, kind, budget)
    return window, wrapper, ref, kind, observations, bounds, readings, curves


def window_report(window, budget):
    """Report window and event quantities in the canonical coordinates of the registered chart."""
    return {"window_statistic": window.statistic, "window": forward_worlds.wire_intervals([window.interval], budget)[0],
            "window_structural_error": affine_worlds._wire_fraction(window.structural_error, budget),
            "state": window.state, "support": window.support, "time_datum": window.time_datum, "time_unit": "s",
            "unit": window.unit, "canonical_unit": {"type": window.unit["type"], "scale": "1/1", "offset": "0/1"},
            "registered_event": {"operator": window.operator, "threshold": affine_worlds._wire_fraction(window.threshold, budget)}}


def _satisfies(window, value):
    return value >= window.threshold if window.operator == "at-least" else value <= window.threshold


def _event(window, intervals, yes, no, budget):
    could_meet = could_miss = False
    for lo, hi in intervals:
        budget.tick()
        left, right = _satisfies(window, lo), _satisfies(window, hi)
        could_meet |= left or right
        could_miss |= not left or not right
        if could_meet and could_miss:
            break
    if not intervals:
        status = "empty-world-class"
    elif yes is not None and no is not None:
        status = "contingent"
    elif yes is not None and not could_miss:
        status = "forced"
    elif no is not None and not could_meet:
        status = "excluded"
    else:
        status = "inconclusive"
    return {"operator": window.operator, "threshold": affine_worlds._wire_fraction(window.threshold, budget),
            "status": status, "event_possible_in_enclosure": could_meet, "complement_possible_in_enclosure": could_miss,
            "satisfying_witness": yes, "violating_witness": no}


def _world_event(window, name, exact, axes, projection, fitted, budget):
    intervals = projection["conditioned_intervals"] if fitted else [projection["prior_interval"]]
    yes = no = None
    if exact:
        candidates = (enumerate(b["projection"] for b in projection["branches"]) if fitted else
                      [(None, projection["prior_projection"])])
        for index, endpoints in candidates:
            for side in ("lower", "upper"):
                budget.tick()
                value, point, _ = endpoints[side]
                passed = _satisfies(window, value)
                if (passed and yes is not None) or (not passed and no is not None):
                    continue
                witness = {"world": name, "branch_index": index, "endpoint": side,
                           "value": affine_worlds._wire_fraction(value, budget),
                           "nuisance": forward_worlds._point(axes, point, budget)}
                if passed:
                    yes = witness
                else:
                    no = witness
            if yes is not None and no is not None:
                break
    return _event(window, intervals, yes, no, budget)


def _aggregate_event(window, intervals, worlds, field, budget):
    yes = next((w[field]["satisfying_witness"] for w in worlds.values() if w[field]["satisfying_witness"]), None)
    no = next((w[field]["violating_witness"] for w in worlds.values() if w[field]["violating_witness"]), None)
    return _event(window, intervals, yes, no, budget)


def _evaluate(value, q, originals, budget, raw_projections):
    window, wrapper, ref, kind, observations, bounds, readings, curves = read_registered(
        value, originals, budget)
    axes = tuple(bounds)
    prior = affine_worlds._prior(ref, bounds, axes)
    world_laws = {n: w["dynamics"] for n, w in sorted(ref["worlds"].items())}
    laws, fits = {}, {}
    prepared_chains = proxy_calibration.PreparedChains(budget)
    for pin in sorted(set(world_laws.values())):
        law = originals.document(pin)
        # All original point probes and their instruments remain subject to the study's admission checks.
        _, channels = calibrated.responses_for(law, ref, bounds, observations, curves, kind, q["trajectory_reduction"], budget,
                                               prepared_chains=prepared_chains)
        target, profile = history_window.functional(law, bounds, window, budget)
        laws[pin] = target, channels, profile
    stored_bytes = 0
    for pin, (target, channels, profile) in laws.items():
        inputs = {k: (*pair, observations[k][-2:]) for k, pair in channels.items()}
        projection = calibrated_history_projection.project(prior, axes, target, inputs, budget)
        report = calibrated._report_world(projection, tuple(prior), axes, target, channels, observations, curves, budget)
        report["window_functional"] = profile
        stored_bytes += len(canonical(report, budget.limits))
        require(stored_bytes <= budget.limits.bytes, "BYTE_LIMIT", "Window projection certificates")
        fits[pin] = report, projection
        if raw_projections is not None:
            raw_projections[pin] = prior, target, channels, projection, observations, curves
    before, after, worlds, retained = [], [], {}, []
    exact = True
    for name, pin in world_laws.items():
        budget.tick()
        report, projection = fits[pin]
        is_exact = report["result_kind"] == EXACT
        exact &= is_exact
        worlds[name] = {"dynamics": pin, **report,
                        "prior_event": _world_event(window, name, is_exact, axes, projection, False, budget),
                        "event": _world_event(window, name, is_exact, axes, projection, True, budget)}
        before.append(projection["prior_interval"])
        after.extend(projection["conditioned_intervals"])
        if projection["conditioned_intervals"]:
            retained.append(name)
    before, after = union(before), union(after)
    if not after:
        status = "empty-world-class"
    elif not exact:
        status = "outer-enclosure-model-conditional/v1"
    elif len(after) == 1 and after[0][0] == after[0][1]:
        status = "point-model-conditional/v1"
    else:
        status = "set-model-conditional/v1"
    event = _aggregate_event(window, after, worlds, "event", budget)
    return {"result_kind": EXACT if exact else OUTER, "identification_status": status, **window_report(window, budget),
            "target_coordinate": ref["target_coordinate"],
            "prior_target_intervals" if exact else "prior_target_enclosure_intervals": forward_worlds.wire_intervals(before, budget),
            "identified_target_intervals" if exact else "target_enclosure_intervals": forward_worlds.wire_intervals(after, budget),
            "prior_event": _aggregate_event(window, before, worlds, "prior_event", budget),
            "event": event, "event_status": event["status"],
            "retained_worlds" if exact else "possibly_retained_worlds": retained,
            "worlds": worlds, "nuisance_axes": list(axes), "model_identity": ref["model_id"],
            "physical_model": wrapper["physical_model"], "measurement_digests": sorted(readings),
            "simulation_digests": sorted(laws), "calibrations": wrapper["calibrations"]}


def evaluate_source(value, store, request, *, budget=None, raw_projections=None):
    from ..packages.measurement_inference import check_arguments

    check_arguments("window_history_set", value)
    budget = budget or Budget(Limits(input_integer_bits=256, arithmetic_bits=8192))
    require(isinstance(budget, Budget) and type(request) is bytes, "HISTORY_WINDOW_REQUEST")
    keys = ("model_digest", "target_id", "window_digest")
    base = {"format": RESULT, **{k: value[k] for k in keys}, "request_sha256": raw_digest(request),
            "reported_units": "canonical-registered-state-coordinate",
            "scope": "Window extrema and means of the original quadratic state under the original shared sensor fit. "
                     "The registered absolute error bounds continuous path discrepancy throughout the window.",
            "path_discrepancy_probability_law_assigned": False, "empirical_qualification_established": False,
            "causal_identification_established": False, "training_reward_eligible": False, "kernel_checked": False}
    originals = None
    try:
        q = decode(request, budget.limits)
        model._fields(q, ("format", *keys, "trajectory_reduction"))
        require(q["format"] == REQUEST and all(value[k] == q[k] for k in keys), "HISTORY_WINDOW_REQUEST")
        require(q["trajectory_reduction"] in (continuous_forward.ORIGIN_REDUCTION, continuous_forward.CENTERED_REDUCTION),
                "UNSUPPORTED_CONTINUOUS_FORWARD_REDUCTION")
        base["trajectory_reduction"] = q["trajectory_reduction"]
        originals = Originals(store, request, budget)
        details = _evaluate(value, q, originals, budget, raw_projections)
        result = {**base, **details, "status": "OPEN", "originals": sorted(originals.documents)}
        canonical(result, budget.limits)
        return result
    except VerificationError as error:
        if error.status != "RESOURCE_LIMIT" and error.code != "UNRESOLVED_OBLIGATION":
            raise
        return {**base, "status": error.status, "result_kind": "unresolved",
                "identification_status": "unresolved-model-conditional/v1", "diagnostic": error.diagnostic(),
                "originals": sorted(originals.documents) if originals is not None else []}
