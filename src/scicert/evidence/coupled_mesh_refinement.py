"""Combine two nested Euler meshes for each original physical world and its dated readings."""
from dataclasses import dataclass
from itertools import chain

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..numerics import closed_intervals
from ..numerics.rational import format_q
from . import calibrated_originals, coupled_calibration_sensitivity, coupled_history, finite_world_measurements as model
from .calibrated_history_sensitivity import _Bounds, _intersection, _outside


REQUEST = "scicert-refined-coupled-history-set-request/1"
RESULT = "scicert-refined-coupled-history-set-result/1"
_TARGET_ERRORS = ("state", "age_bounds", "solver_error", "chronology_error", "reduction_error", "structural_error")


@dataclass
class _Run:
    prior: _Bounds
    fitted: _Bounds
    inhabited: bool


def _components(wire, budget):
    budget.tick(1 + len(wire))
    return closed_intervals.components(wire)


def _run_bounds(world, attainment, budget):
    exact = world["result_kind"] == "exact-attainable-set"
    require(exact or world["result_kind"] == "outer-enclosure", "COUPLED_REFINEMENT_CHILD")
    before = world["prior_target_intervals" if exact else "prior_target_enclosure_intervals"]
    after = world["identified_target_intervals" if exact else "target_enclosure_intervals"]
    prior_band = attainment["prior_branch"]["attained_target_interval"]
    return _Run(_Bounds(_components([] if prior_band is None else [prior_band], budget), _components(before, budget)),
                _Bounds(_components(attainment["attainable_lower_bound"], budget), _components(after, budget)),
                attainment["physical_fit_status"] == "attained")


def _mesh(phase, steps, selected, reader, wrapper, ref, budget, materials, result, retained_bytes):
    request = canonical({"format": coupled_history.SET_BOUNDS_REQUEST, **selected, "steps": steps}, budget.limits)
    summary = {"steps": steps, "request_sha256": raw_digest(request)}
    result["meshes"][phase] = summary
    raw = {} if materials is not None else None
    child = coupled_history.evaluate_source(selected, reader.opened, request, budget=budget, raw_projections=raw)
    encoded = canonical(child, budget.limits)
    summary["finding_sha256"] = raw_digest(encoded)
    retained_bytes += len(encoded)
    del encoded
    if "diagnostic" in child:
        diagnostic = child["diagnostic"]
        raise VerificationError(diagnostic["code"], diagnostic["message"], diagnostic["path"])
    require(retained_bytes <= budget.limits.bytes, "BYTE_LIMIT", "Combined coupled mesh findings")
    require(child["format"] == coupled_history.SET_BOUNDS_RESULT and
            child["request_sha256"] == summary["request_sha256"] and child["steps"] == steps and
            all(child[k] == v for k, v in selected.items()) and child["physical_model"] == wrapper["physical_model"] and
            child["originals"] == result["originals"] and child["calibrations"] == wrapper["calibrations"] and
            ref["worlds"].keys() == child["worlds"].keys() == child["attainment_by_world"].keys(), "COUPLED_REFINEMENT_CHILD")
    if phase == "fine":
        require(result.get("calibration_chains") == child.get("calibration_chains"), "COUPLED_REFINEMENT_CHILD")
    calibrated_originals.inherit_calibration_chains(result, child, wrapper["calibrations"])
    readings, _ = coupled_history.reading_errors(child, ref, wrapper, budget)
    targets, bounds = {}, {}
    for name, original in sorted(ref["worlds"].items()):
        budget.tick()
        pin = original["dynamics"]
        world = child["worlds"][name]
        require(world["dynamics"] == pin, "COUPLED_REFINEMENT_CHILD")
        if pin in bounds:
            continue
        trace = child["ode_traces"][pin]
        targets[pin] = {k: trace["target"][k] for k in _TARGET_ERRORS}
        for channel, row in readings[pin].items():
            budget.tick()
            row.update(age_bounds=trace["channels"][channel]["age_bounds"],
                       reading_age_bounds=world["channels"][channel]["reading_age_bounds"])
        bounds[pin] = _run_bounds(world, child["attainment_by_world"][name], budget)
    summary.update(reading_error_bounds=readings, target_error_bounds=targets,
                   prior_target=child["prior_target"], conditioned_target=child["conditioned_target"])
    if materials is not None:
        materials[phase] = request, child, raw
    return bounds, retained_bytes


def _combine(coarse, fine, budget):
    budget.tick(1 + len(coarse.lower) + len(fine.lower))
    lower = closed_intervals.union(chain(coarse.lower, fine.lower))
    upper = _intersection(coarse.upper, fine.upper, budget)
    require(_intersection(lower, upper, budget) == lower, "COUPLED_REFINEMENT_INCONSISTENT_BOUNDS")
    return _Bounds(lower, upper)


def _aggregate(records, budget):
    budget.tick(1 + sum(len(bounds.lower) + len(bounds.upper) for bounds in records))
    return _Bounds(closed_intervals.union(chain.from_iterable(b.lower for b in records)),
                   closed_intervals.union(chain.from_iterable(b.upper for b in records)))


def _finish(ref, coarse, fine, result, budget):
    worlds, cache, prior_bounds, fitted_bounds = {}, {}, [], []
    inhabited = False
    size = len(canonical(result, budget.limits))
    for name, spec in sorted(ref["worlds"].items()):
        budget.tick()
        pin = spec["dynamics"]
        if pin not in cache:
            first, second = coarse[pin], fine[pin]
            prior = _combine(first.prior, second.prior, budget)
            fitted = _combine(first.fitted, second.fitted, budget)
            witnessed = first.inhabited or second.inhabited
            require((not witnessed or fitted.upper) and (not fitted.lower or witnessed), "COUPLED_REFINEMENT_INCONSISTENT_FIT")
            row = {"dynamics": pin, "prior_target": prior.wire(budget), "conditioned_target": fitted.wire(budget),
                   "fit_status": "inhabited" if witnessed else "unresolved" if fitted.upper else "excluded"}
            cache[pin] = row, len(canonical(row, budget.limits))
            prior_bounds.append(prior)
            fitted_bounds.append(fitted)
            inhabited |= witnessed
        row, row_bytes = cache[pin]
        size += row_bytes + len(name) + 4
        require(size <= budget.limits.bytes, "BYTE_LIMIT", "Combined world refinement bounds")
        worlds[name] = row
    prior, fitted = _aggregate(prior_bounds, budget), _aggregate(fitted_bounds, budget)
    for mesh in result["meshes"].values():
        effects = {}
        for field, combined in (("prior_target", prior), ("conditioned_target", fitted)):
            child = mesh[field]
            previous_lower = _components(child["attainable_lower_bound"], budget)
            previous_upper = _components(child["attainable_upper_bound"], budget)
            gained = _outside(combined.lower, previous_lower, budget)
            excluded = _outside(previous_upper, combined.upper, budget)
            effects[field] = {"newly_attained_value": None if gained is None else format_q(gained),
                              "newly_excluded_value": None if excluded is None else format_q(excluded)}
        mesh["refinement_effects"] = effects
    result.update(worlds=worlds, prior_target=prior.wire(budget), conditioned_target=fitted.wire(budget),
                  fit_status="inhabited" if inhabited else "unresolved" if fitted.upper else "excluded",
                  result_kind=("empty-world-class" if not fitted.upper else
                               "exact-attainable-set" if fitted.lower == fitted.upper else "outer-enclosure"))


def evaluate_source(value, store, request, *, budget=None, materials=None):
    from ..packages.measurement_inference import check_arguments

    check_arguments("refined_coupled_history_set", value)
    budget = budget or Budget(Limits(input_integer_bits=256, arithmetic_bits=8192))
    require(isinstance(budget, Budget) and type(request) is bytes, "COUPLED_REFINEMENT_REQUEST")
    selected = {k: value[k] for k in ("model_digest", "target_id")}
    result = {"format": RESULT, **selected, "request_sha256": raw_digest(request), "physical_model": None,
              "meshes": {}, "originals": [], "status": "OPEN", "kernel_checked": False, "training_reward_eligible": False}
    phase, reader = "admission", None
    try:
        q = decode(request, budget.limits)
        model._fields(q, ("format", "model_digest", "target_id", "coarse_steps", "fine_steps"))
        require(q["format"] == REQUEST and all(q[k] == v for k, v in selected.items()), "COUPLED_REFINEMENT_REQUEST")
        coarse, fine = q["coarse_steps"], q["fine_steps"]
        require(type(coarse) is int and type(fine) is int and 1 <= coarse < fine <= 4096 and fine % coarse == 0,
                "COUPLED_REFINEMENT_NESTED_STEPS")
        result.update(coarse_steps=coarse, fine_steps=fine)
        reader = calibrated_originals.Originals(store, request, budget, diagnostic="COUPLED_REFINEMENT")
        wrapper, ref, kind, observations, bounds, _, curves = calibrated_originals.read_physical(selected, reader, budget)
        result.update(physical_model=wrapper["physical_model"], target_coordinate=ref["target_coordinate"],
                      calibrations=wrapper["calibrations"], originals=sorted(reader.documents),
                      registered_worlds={name: row["dynamics"] for name, row in ref["worlds"].items()})
        laws = {row["dynamics"] for row in ref["worlds"].values()}
        coupled_calibration_sensitivity.admit_calibrations(ref, kind, observations, bounds, laws, (curves,), reader, budget)
        runs, retained_bytes = {}, 0
        for phase, steps in (("coarse", coarse), ("fine", fine)):
            runs[phase], retained_bytes = _mesh(phase, steps, selected, reader, wrapper, ref, budget,
                                                materials, result, retained_bytes)
        phase = "combination"
        _finish(ref, runs["coarse"], runs["fine"], result, budget)
        canonical(result, budget.limits)
        return result
    except VerificationError as error:
        if error.status != "RESOURCE_LIMIT" and error.code != "UNRESOLVED_OBLIGATION":
            raise
        # Keep each available child identity even if the joined evidence exceeds its report budget.
        meshes = {k: {f: row[f] for f in ("steps", "request_sha256", "finding_sha256") if f in row}
                  for k, row in result["meshes"].items()}
        result.pop("calibration_chains", None)
        return {**result, "meshes": meshes, "originals": sorted(reader.documents) if reader is not None else [],
                "status": error.status, "result_kind": "unresolved", "fit_status": "unresolved",
                "prior_target": None, "conditioned_target": None, "worlds": {},
                "incomplete_phase": phase, "diagnostic": error.diagnostic()}
