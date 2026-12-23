"""Project simulated histories onto target values after conditioning on all timed readings."""
from ..core.errors import require
from ..core.measures import unit
from ..numerics.closed_intervals import union
from ..numerics import affine_forward, affine_projection
from . import affine_worlds as affine, finite_world_measurements as model


def wire_intervals(intervals, budget):
    return [[affine._wire_fraction(q, budget) for q in component] for component in intervals]


def _weights(rows, weights, budget):
    return [{"constraint": list(label), "weight": affine._wire_fraction(w, budget)}
            for label, w in zip(rows, weights, strict=True) if w]


def _point(axes, point, budget):
    return {k: affine._wire_fraction(q, budget) for k, q in zip(axes, point, strict=True)}


def _extrema(rows, axes, projection, budget):
    return {side: {"value": affine._wire_fraction(value, budget), "nuisance": _point(axes, point, budget),
                   "multipliers": _weights(rows, weights, budget)}
            for side, (value, point, weights) in projection.items()}


def evaluate(ref, observations, bounds, sources, target_type, attachment, budget):
    axes = tuple(sorted(bounds))
    # Keep the target's internal key distinct from every scientific channel label.
    probes = {None: ref["probes"]["target"], **ref["probes"]["channels"]}

    def evaluate_law(law):
        responses = affine_forward.evaluate(law, axes, probes, budget)
        return {key: (*row, 0) for key, row in responses.items()}, None

    return project_study(ref, observations, bounds, sources, target_type, attachment, budget,
                         axes=axes, evaluate_law=evaluate_law)


def project_study(ref, observations, bounds, sources, target_type, attachment, budget, *, axes, evaluate_law):
    """Project every history using one common domain and joint measurement system."""
    dimension = len(axes)
    prior = affine._prior(ref, bounds, axes)
    prior_result = affine._solve(prior, dimension, budget)
    require("point" in prior_result, "FINITE_WORLD_EMPTY_PRIOR")
    channel_types = {name: unit(channel["unit"], budget)[0] for name, channel in ref["channels"].items()}
    world_models, worlds, witnesses, outputs, priors, uncertainty = {}, {}, {}, {}, {}, {}
    for name, entry in sorted(ref["worlds"].items()):
        model._fields(entry, ("dynamics",))
        pin = entry["dynamics"]
        require(type(pin) is str, "FINITE_WORLD_FORWARD_ORIGINAL")
        if pin not in world_models:
            require(pin not in sources, "FINITE_WORLD_FORWARD_LEAKAGE")
            world_models[pin] = evaluate_law(attachment(pin))
        responses, dependencies = world_models[pin]
        if dependencies is not None:
            uncertainty[name] = dependencies
        ty, offset, coefficients, _ = responses[None]
        require(ty == target_type, "FINITE_WORLD_TARGET_UNIT")
        coeffs = tuple(coefficients)
        rows = prior.copy()
        for channel, (_, _, _, measured_lo, measured_hi) in sorted(observations.items()):
            channel_type, center, a, radius = responses[channel]
            require(channel_type == channel_types[channel], "FINITE_WORLD_FORWARD_CHANNEL_UNIT")
            rows["channel", channel, "upper"] = (a, budget.fraction(measured_hi - center + radius))
            rows["channel", channel, "lower"] = (tuple(-v for v in a), budget.fraction(center - measured_lo + radius))
        objective = (offset, coeffs)
        if objective not in priors:
            priors[objective] = affine_projection.project(tuple(prior.values()), dimension, *objective, budget=budget)
        unc = priors[objective]
        feasible = affine._solve(rows, dimension, budget)
        witness = {"dynamics": pin, "feasible_point": None, "excluded_by": [], "joint_exclusion": None,
                   "contradiction": None, "target_extrema": None}
        interval = projected = None
        if "point" in feasible:
            projected = affine_projection.project(tuple(rows.values()), dimension, *objective, budget=budget)
            interval = (projected["lower"][0], projected["upper"][0])
            witness.update(feasible_point=_point(axes, feasible["point"], budget),
                           target_extrema=_extrema(rows, axes, projected, budget))
        else:
            singles, joint = affine._exclusions(rows, feasible, observations, dimension, budget)
            witness.update(excluded_by=singles, joint_exclusion=joint,
                           contradiction=_weights(rows, feasible["multipliers"], budget))
        worlds[name] = {"world_id": name, "baseline_compatible": True, "feasible": interval is not None,
                        "variables": axes, "affine_rows": rows, "certificate": feasible, "prior_certificate": prior_result,
                        "excluded_by": witness["excluded_by"], "joint_exclusion": witness["joint_exclusion"],
                        "dynamics": pin, "objective": objective, "projection": projected, "interval": interval,
                        "prior_projection": unc, "prior_interval": (unc["lower"][0], unc["upper"][0])}
        witnesses[name] = witness
        outputs[name] = {label: {"constant": affine._wire_fraction(base, budget), "coefficients": _point(axes, a, budget)}
                         for label, (_, base, a, _) in responses.items() if label is not None}
    retained = [name for name, w in worlds.items() if w["feasible"]]
    intervals = union(worlds[w]["interval"] for w in retained)
    prior_intervals = union(w["prior_interval"] for w in worlds.values())
    single = len(intervals) == 1 and intervals[0][0] == intervals[0][1]
    fact = {"status": ("empty-world-class" if not intervals else
                       "point-model-conditional/v1" if single else "set-model-conditional/v1"),
            "reference_format": ref["format"], "model_identity": ref["model_id"],
            "study_sampling": "supplied-measurements", "measurement_witnesses": witnesses, "retained_worlds": retained,
            "identified_intervals": intervals, "prior_intervals": prior_intervals,
            "identified_target_intervals": wire_intervals(intervals, budget), "prior_target_intervals": wire_intervals(prior_intervals, budget),
            "prior_feasible_point": _point(axes, prior_result["point"], budget),
            "simulation_digests": sorted(world_models), "simulated_channels": outputs}
    if uncertainty:
        fact["uncertainty_dependencies"] = uncertainty
    return fact, worlds, sorted(sources)


def finding(fact):
    """The public projection fields included in source findings and signed decision rows."""
    fields = ["simulation_digests", "simulated_channels"]
    if fact.get("result_kind") == "outer-enclosure":
        fields.extend(("target_enclosure_intervals", "prior_target_enclosure_intervals"))
    else:
        fields.extend(("identified_target_intervals", "prior_target_intervals"))
    if "result_kind" in fact:
        fields.extend(("result_kind", "uncertainty_dependencies"))
    fields.extend(name for name in ("stage_reduction_method", "planned_instrument_digests",
                                   "planned_observation_forecasts", "future_outcomes_used_for_fit") if name in fact)
    return {k: fact[k] for k in fields}
