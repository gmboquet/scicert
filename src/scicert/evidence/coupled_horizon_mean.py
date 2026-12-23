"""Project a physical state's finite-time mean through the original shared-history reading constraints."""
from itertools import chain

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.measures import unit
from ..numerics import closed_intervals, continuous_forward, coupled_history as flow
from . import calibrated_originals, calibrated_proxy_history, coupled_calibration_sensitivity
from . import coupled_history, coupled_history_attainment, finite_world_measurements as model
from .calibrated_history_sensitivity import _Bounds
from .dissipative_window_mean import _display_hull, fit_request, project_objective


REQUEST = "scicert-coupled-horizon-mean-request/1"
RESULT = "scicert-coupled-horizon-mean-result/1"
SUBWINDOW_REQUEST = "scicert-coupled-horizon-mean-request/2"
SUBWINDOW_RESULT = "scicert-coupled-horizon-mean-result/2"
_NUMERIC = ("prior_mean", "conditioned_mean", "prior_mean_hull", "conditioned_mean_hull", "assessable_conditioned_mean_hull")


def _study(selected, window, originals, result, budget, *, subwindow):
    wrapper = originals.adopt(selected["model_digest"], "wrapper")
    model._fields(wrapper, ("format", "physical_model", "calibrations"))
    require(wrapper["format"] == calibrated_proxy_history.MODEL, "CALIBRATED_HISTORY_MODEL")
    ref = originals.adopt(wrapper["physical_model"], "physical-model")
    require(type(ref) is dict and ref.get("format") == model.CONTINUOUS_FORMAT and
            ref.get("target_id") == selected["target_id"], "COUPLED_HORIZON_MEAN_MODEL")
    coord = ref.get("target_coordinate")
    model._fields(coord, ("chart", "display_unit", "canonical_meaning"))
    require(model._name(coord["display_unit"]), "COUPLED_HORIZON_MEAN_UNIT")
    result.update(physical_model=wrapper["physical_model"], target_coordinate=coord, unit=coord["display_unit"])
    _, scale, offset = unit(coord["chart"], budget)
    _, _, kind, observations, bounds, _, curves = calibrated_originals.read_physical(selected, originals, budget)
    target = ref["probes"]["target"]
    model._fields(target, ("state", "support", "time_datum", "age", "structural_error"))
    state = target["state"]
    roster = {name: record["dynamics"] for name, record in sorted(ref["worlds"].items())}
    result.update(target_state=state, registered_worlds=roster, calibrations=wrapper["calibrations"])
    model._fields(window, ("lower", "upper", "time_unit", "time_datum"))
    lo, hi = (continuous_forward._number(window[k], budget) for k in ("lower", "upper"))
    require(lo < hi and window["time_unit"] == "s" and window["time_datum"] == target["time_datum"],
            "COUPLED_HORIZON_MEAN_WINDOW")
    laws = sorted(set(roster.values()))
    for pin in laws:
        law = originals.document(pin)
        require(type(law) is dict and law.get("format") in flow.FORMATS, "UNSUPPORTED_COUPLED_HORIZON_MEAN_LAW")
        require(law.get("time_datum") == window["time_datum"] and law.get("time_unit") == "s", "COUPLED_HORIZON_MEAN_WINDOW")
        if subwindow:
            start, end = (continuous_forward._number(law.get(k), budget) for k in ("start", "end"))
            require(start <= lo and hi <= end, "COUPLED_HORIZON_MEAN_WINDOW")
        else:
            require(law.get("start") == window["lower"] and law.get("end") == window["upper"], "COUPLED_HORIZON_MEAN_WINDOW")
    coupled_calibration_sensitivity.admit_calibrations(ref, kind, observations, bounds, laws, (curves,), originals, budget)
    return wrapper, ref, tuple(bounds), (lo, hi), scale, offset


def _world(material, axes, window_bounds, state_mean, fitted_attainment, budget):
    prior, old, channels, _, _, _ = material
    constant = closed_intervals.endpoint(state_mean["affine_constant"])
    coefficients = tuple(closed_intervals.endpoint(state_mean["affine_coefficients"][name]) for name in axes)
    error = closed_intervals.endpoint(state_mean["solver_error"])
    # This is a functional of the latent state trajectory. The dated target's age and additive offset do not enter it.
    mean = continuous_forward.Response(old.kind, constant, coefficients, window_bounds, error, flow.ZERO)
    projected = project_objective(material, axes, constant, coefficients, error, budget)
    witnesses = coupled_history_attainment.compute(prior, axes, mean, channels, projected, budget,
                                                  previous=(old, fitted_attainment))
    prior_band = witnesses["prior_branch"]["attained_target_interval"]
    before = _Bounds(closed_intervals.components([prior_band] if prior_band is not None else []),
                     [projected["prior_interval"]])
    after = _Bounds(closed_intervals.components(witnesses["attainable_lower_bound"]), projected["conditioned_intervals"])
    status = "inhabited" if witnesses["attained_branches"] else "unresolved" if after.upper else "excluded"
    return projected, witnesses, before, after, status


def _union(records, budget):
    budget.tick(1 + sum(len(b.lower) + len(b.upper) for b in records))
    return _Bounds(closed_intervals.union(chain.from_iterable(b.lower for b in records)),
                   closed_intervals.union(chain.from_iterable(b.upper for b in records)))


def _evaluate(selected, request, originals, result, budget, materials):
    subwindow = request["format"] == SUBWINDOW_REQUEST
    wrapper, ref, axes, window_bounds, scale, offset = _study(selected, request["window"], originals, result, budget,
                                                              subwindow=subwindow)
    fit = fit_request(selected, request["steps"], budget)
    result["fit_request_sha256"] = raw_digest(fit)
    raw, state_means = {}, {}
    child = coupled_history.evaluate_source(selected, originals.opened, fit, budget=budget, raw_projections=raw,
                                            target_means=state_means, mean_window=window_bounds if subwindow else None)
    result["fit_finding_sha256"] = raw_digest(canonical(child, budget.limits))
    projections, attainment = {}, {}
    if materials is not None:
        materials.update(child=child, raw=raw, projections=projections, attainment=attainment)
    if "diagnostic" in child:
        error = child["diagnostic"]
        raise VerificationError(error["code"], error["message"], error["path"])
    roster = result["registered_worlds"]
    require(child["format"] == coupled_history.SET_BOUNDS_RESULT and child["request_sha256"] == result["fit_request_sha256"]
            and child["steps"] == request["steps"] and all(child[k] == v for k, v in selected.items())
            and all(child[k] == result[k] for k in ("physical_model", "target_coordinate", "calibrations"))
            and child["originals"] == sorted(originals.documents) and raw.keys() == state_means.keys() == set(roster.values())
            and {name: row["dynamics"] for name, row in child["worlds"].items()} == roster,
            "COUPLED_HORIZON_MEAN_FIT_ROSTER")
    calibrated_originals.inherit_calibration_chains(result, child, wrapper["calibrations"])
    result["reading_error_bounds"], byte_count = coupled_history.reading_errors(child, ref, wrapper, budget)
    fitted_attainment = {pin: child["attainment_by_world"][name] for name, pin in roster.items()}
    before, after, cases = [], [], {}
    nodes = certificate_bytes = 0
    for pin in sorted(state_means):
        budget.tick()
        material = raw[pin] if materials is not None else raw.pop(pin)
        state_mean = state_means[pin]
        require(state_mean["state"] == result["target_state"] and set(state_mean["affine_coefficients"]) == set(axes),
                "COUPLED_HORIZON_MEAN_STATE")
        nodes += sum(1 + 2 * (len(b["row_labels"]) + len(axes) + 1) for b in material[3]["branches"])
        require(nodes <= budget.limits.nodes, "RESOURCE_LIMIT", "Horizon mean projection certificates")
        projected, witnesses, prior, fitted, status = _world(material, axes, window_bounds, state_mean,
                                                             fitted_attainment[pin], budget)
        certificate_bytes += len(canonical(witnesses, budget.limits))
        require(certificate_bytes <= budget.limits.bytes, "BYTE_LIMIT", "Combined horizon mean attainment certificates")
        if materials is not None:
            projections[pin], attainment[pin] = projected, witnesses
        before.append(prior)
        after.append(fitted)
        row = {"dynamics": pin, "state_mean": state_mean, "prior_mean": prior.wire(budget),
               "conditioned_mean": fitted.wire(budget), "fit_status": status}
        cases[pin] = row, len(canonical(row, budget.limits))
    worlds = {}
    for name, pin in roster.items():
        budget.tick()
        row, size = cases[pin]
        byte_count += len(name) + size + 4
        require(byte_count <= budget.limits.bytes, "BYTE_LIMIT", "Combined horizon mean world reports")
        worlds[name] = row
    prior, fitted = _union(before, budget), _union(after, budget)
    inhabited = any(row["fit_status"] == "inhabited" for row in worlds.values())
    hull = _display_hull(fitted.upper, scale, offset, budget)
    result.update(worlds=worlds, prior_mean=prior.wire(budget), conditioned_mean=fitted.wire(budget),
                  prior_mean_hull=_display_hull(prior.upper, scale, offset, budget), conditioned_mean_hull=hull,
                  assessable_conditioned_mean_hull=hull if inhabited else None,
                  fit_status="inhabited" if inhabited else "unresolved" if fitted.upper else "excluded",
                  result_kind=("empty-world-class" if not fitted.upper else
                               "exact-attainable-set" if fitted.lower == fitted.upper else "outer-enclosure"))


def evaluate_source(value, store, request, *, budget=None, materials=None):
    from ..packages.measurement_inference import check_arguments

    check_arguments("coupled_horizon_mean", value)
    budget = budget or Budget(Limits(input_integer_bits=256, arithmetic_bits=8192))
    require(isinstance(budget, Budget) and type(request) is bytes, "COUPLED_HORIZON_MEAN_REQUEST")
    selected = {k: value[k] for k in ("model_digest", "target_id")}
    result = {"format": RESULT, **selected, "request_sha256": raw_digest(request), "unit": None,
              "fit_request_sha256": None, "fit_finding_sha256": None, "reading_error_bounds": None,
              "reported_interval_units": "canonical-state-coordinates", "reported_hull_units": "registered-target-display-unit",
              "kernel_checked": False, "training_reward_eligible": False}
    originals = None
    try:
        q = decode(request, budget.limits)
        model._fields(q, ("format", "model_digest", "target_id", "steps", "window"))
        require(q["format"] in (REQUEST, SUBWINDOW_REQUEST) and all(q[k] == v for k, v in selected.items()),
                "COUPLED_HORIZON_MEAN_REQUEST")
        if q["format"] == SUBWINDOW_REQUEST:
            result["format"] = SUBWINDOW_RESULT
        require(type(q["steps"]) is int and 1 <= q["steps"] <= 4096, "COUPLED_HISTORY_STEP_COUNT")
        result.update(steps=q["steps"], window=q["window"])
        originals = calibrated_originals.Originals(store, request, budget, diagnostic="COUPLED_HORIZON_MEAN")
        _evaluate(selected, q, originals, result, budget, materials)
        result.update(status="OPEN", originals=sorted(originals.documents))
        canonical(result, budget.limits)
        return result
    except VerificationError as error:
        if error.status != "RESOURCE_LIMIT" and error.code != "UNRESOLVED_OBLIGATION":
            raise
        result.pop("worlds", None)
        result.pop("calibration_chains", None)
        return {**result, **dict.fromkeys(_NUMERIC), "status": error.status, "result_kind": "unresolved",
                "fit_status": "unresolved", "diagnostic": error.diagnostic(),
                "originals": sorted(originals.documents) if originals is not None else []}
