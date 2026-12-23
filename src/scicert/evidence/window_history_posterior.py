"""Posterior probability of a registered threshold on a finite physical history window."""
from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..numerics import continuous_forward, history_window, proxy_calibration
from . import calibrated_proxy_history, calibrated_proxy_integrals, calibrated_proxy_posterior
from . import continuous_history as history, finite_world_measurements as model
from . import physical_history_posterior as physical, window_history

REQUEST = "scicert-window-history-posterior-request/1"
RESULT = "scicert-window-history-posterior-result/1"


def _event_band(window, target, bounds, budget):
    """Restrict the closed half-line to a band covering every possible true response."""
    low, high = continuous_forward._age_range(target.constant, target.coefficients, bounds, budget)
    radius = budget.fraction(target.structural_error + target.reduction_error)
    if window.operator == "at-least":
        return window.threshold, max(window.threshold, budget.fraction(high + radius))
    return min(window.threshold, budget.fraction(low - radius)), window.threshold


def _integrate(q, value, originals, budget):
    window, wrapper, ref, kind, observations, bounds, readings, curves = window_history.read_registered(
        value, originals, budget)
    study, planes, priors, likelihood = physical.conditioning_inputs(q, ref, observations, bounds, budget)
    withheld = q["withheld_channels"]
    instruments = study["instruments"]
    for name, (pin, _) in curves.items():
        reading = originals.document(ref["channels"][name]["source"])
        instruments[name].update(calibration_digest=pin, registered_unit=ref["channels"][name]["unit"],
                                 original_reading_unit=reading["unit"], original_absolute_error=reading["absolute_error"])

    axes = tuple(bounds.values())
    laws, totals, worlds, counts, ages, errors = {}, {}, {}, {}, {}, {}
    all_exact = True
    prepared_chains = proxy_calibration.PreparedChains(budget)
    for name, spec in sorted(ref["worlds"].items()):
        budget.tick()
        pin = spec["dynamics"]
        if pin not in laws:
            law = originals.document(pin)
            _, channels = calibrated_proxy_history.responses_for(
                law, ref, bounds, observations, curves, kind, q["trajectory_reduction"], budget,
                prepared_chains=prepared_chains)
            target, profile = history_window.functional(law, bounds, window, budget)
            event = _event_band(window, target, bounds, budget)
            row, cells, exact = calibrated_proxy_integrals.integrate(
                axes, planes, target, channels, likelihood, event, withheld, budget)
            age_report, error_report, _ = calibrated_proxy_posterior._response_reports(
                target, channels, row["sensor_error_bounds"], instruments, curves, budget)
            laws[pin] = row, cells, exact, age_report, error_report, profile, event
        row, counts[name], exact, ages[name], errors[name], profile, event = laws[pin]
        totals[name] = row
        all_exact &= exact
        support_field = "target_support_closure" if exact else "target_support_outer_enclosure"
        worlds[name] = {"dynamics": pin, "window_functional": profile,
                        "integration_event_band": history._wire(event), "evidence": history._wire(row["evidence"]),
                        "event_mass": history._wire(row["event"]), "complement_mass": history._wire(row["complement"]),
                        support_field: [history._wire(piece) for piece in row["support_components"]]}

    result_kind, reports = physical._posteriors(totals, priors, withheld, not all_exact)
    robust = physical.probability_across_priors(reports)
    return {**study, **window_history.window_report(window, budget),
            "status": "OPEN", "result_kind": result_kind, "histories": worlds, "posteriors": reports,
            "target_event_probability_over_priors": robust, "physical_model_digest": wrapper["physical_model"],
            "measurement_digests": sorted(readings), "calibration_digests": sorted({pin for pin, _ in curves.values()}),
            "simulation_digests": sorted(laws), "probe_age_bounds_seconds": ages, "cell_counts": counts,
            "propagated_error_bounds": errors, "effective_sensor_and_target_radii_zero": all_exact,
            "integration_method": ("exact-piecewise-linear-calibrated-triangular-integration/v1" if all_exact else
                                   "integrated-piecewise-linear-calibrated-triangular-envelopes/v1")}


def evaluate_source(value, store, request, *, budget=None):
    from ..packages.measurement_inference import WINDOW_POSTERIOR, check_arguments

    check_arguments(WINDOW_POSTERIOR, value)
    budget = budget or Budget(Limits(input_integer_bits=256, arithmetic_bits=8192))
    require(isinstance(budget, Budget) and type(request) is bytes, "WINDOW_POSTERIOR_REQUEST")
    result = {"format": RESULT, **{key: value[key] for key in ("model_digest", "target_id", "window_digest")},
              "request_sha256": raw_digest(request), "law": physical.LAW, "model_format": calibrated_proxy_history.MODEL,
              "conditional_on_submitted_history_family": True, "discrepancy_probability_law_assumed": False,
              "withheld_observations_used_in_likelihood": False, "empirical_prior_or_likelihood_validity_established": False,
              "kernel_checked": False, "training_reward_eligible": False, "posteriors": None,
              "target_event_probability_over_priors": None}
    originals = None
    token = history._budget.set(budget)
    try:
        q = decode(request, budget.limits)
        keys = ("model_digest", "target_id", "window_digest")
        model._fields(q, ("format", *keys, "trajectory_reduction", "law", "history_priors", "withheld_channels"))
        require(q["format"] == REQUEST and all(q[k] == value[k] for k in keys), "WINDOW_POSTERIOR_BINDING")
        require(q["law"] == physical.LAW, "UNSUPPORTED_PHYSICAL_POSTERIOR_LAW")
        require(q["trajectory_reduction"] in (continuous_forward.ORIGIN_REDUCTION, continuous_forward.CENTERED_REDUCTION),
                "UNSUPPORTED_CONTINUOUS_FORWARD_REDUCTION")
        result["trajectory_reduction"] = q["trajectory_reduction"]
        originals = window_history.Originals(store, request, budget)
        report = {**result, **_integrate(q, value, originals, budget), "originals": sorted(originals.documents)}
        canonical(report, budget.limits)
        return report
    except VerificationError as error:
        if error.status != "RESOURCE_LIMIT" and error.code != "UNRESOLVED_OBLIGATION":
            raise
        return {**result, "status": error.status, "result_kind": "unresolved", "diagnostic": error.diagnostic(),
                "originals": sorted(originals.documents) if originals else []}
    finally:
        history._budget.reset(token)
