"""Project staged physical alternatives on one joint age and calibration domain."""

from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import VerificationError, require
from ..core.measures import unit
from ..numerics import affine_projection, staged_continuous_forward as staged
from ..numerics.closed_intervals import union
from ..numerics.continuous_forward import TARGET_REMAINDER
from . import affine_worlds as affine
from . import finite_world_measurements as model
from . import forward_worlds as forward


Q = Fraction
_CODE = "STAGED_CONTINUOUS_WORLDS"


def _affine_range(rows, constant, coefficients, budget):
    if not any(coefficients):
        return (constant, constant), None
    projection = affine_projection.project(tuple(rows.values()), len(coefficients), constant, coefficients, budget=budget)
    return (projection["lower"][0], projection["upper"][0]), projection


def _age_rows(rows, prefix, probe, lo, hi, budget):
    coeff = (*probe.age_coefficients, Q(0))
    rows[(*prefix, "age-upper")] = coeff, budget.fraction(hi - probe.age_constant)
    rows[(*prefix, "age-lower")] = tuple(-x for x in coeff), budget.fraction(probe.age_constant - lo)


def _age_support(rows, probe, budget):
    return _affine_range(rows, probe.age_constant, (*probe.age_coefficients, Q(0)), budget)


def _selection(assignment):
    return {"target_stage": assignment[None].name if None in assignment else None,
            "channel_stages": {name: stage.name for name, stage in assignment.items() if name is not None}}


def _stage_choices(stages, lo, hi):
    choices = [stage for stage in stages if max(lo, stage.start) <= min(hi, stage.end)]
    # A fixed junction belongs to both adjacent closed cells. Their shared
    # state is exact there, so use the earlier stage for that singleton.
    return choices[:1] if lo == hi else choices


def _phase_cells(prior, probes, stages, axes, initial, budget):
    """Enumerate closed stage cells and record infeasible prefixes by dual witness."""
    cells = [({}, prior, initial)]
    pruned, coverage = [], []
    prior_ages = {}
    for label, probe in probes.items():
        ages, certificate = _age_support(prior, probe, budget)
        require(stages[0].start <= ages[0] <= ages[1] <= stages[-1].end,
                _CODE + "_TRAJECTORY_HORIZON", path=label or "target")
        prior_ages[label] = ages, certificate

    for label, probe in probes.items():
        next_cells = []
        for selected, rows, feasible in cells:
            (lo, hi), age_certificate = prior_ages[label] if rows is prior else _age_support(rows, probe, budget)
            choices = _stage_choices(stages, lo, hi)
            require(choices, _CODE + "_PHASE_COVERAGE")
            prefix = ("phase", "target") if label is None else ("phase", "channel", label)
            coverage.append({
                **_selection(selected), "probe": list(prefix[1:]),
                "age_seconds": forward.wire_intervals(((lo, hi),), budget)[0],
                "age_extrema": None if age_certificate is None else forward._extrema(rows, axes, age_certificate, budget),
                "admissible_stages": [stage.name for stage in choices],
            })
            for stage in choices:
                budget.tick()
                assignment = {**selected, label: stage}
                if len(choices) == 1 and stage.start <= lo <= hi <= stage.end:
                    next_cells.append((assignment, rows, feasible))
                    continue
                branch = rows.copy()
                _age_rows(branch, prefix, probe, stage.start, stage.end, budget)
                certificate = affine._solve(branch, len(axes), budget)
                if "point" in certificate:
                    next_cells.append((assignment, branch, certificate))
                else:
                    pruned.append({**_selection(assignment),
                                   "contradiction": forward._weights(branch, certificate["multipliers"], budget)})
        cells = next_cells
        require(cells, _CODE + "_PHASE_COVERAGE")
    return cells, pruned, coverage


def _radius(response, budget):
    return budget.fraction(response.quadratic_error + response.forcing_age_error + response.structural_error)


def _rows_for_readings(prior, probes, responses, observations, channel_types, budget):
    conditioned = prior.copy()
    for name, (age, _, _, measured_lo, measured_hi) in observations.items():
        response = responses[name]
        require(response.kind == channel_types[name], _CODE + "_CHANNEL_UNIT", path=name)
        _age_rows(conditioned, ("channel", name), probes[name], *age, budget)
        radius = _radius(response, budget)
        coefficients = (*response.coefficients, Q(0))
        conditioned["channel", name, "reading-upper"] = coefficients, budget.fraction(measured_hi + radius - response.constant)
        conditioned["channel", name, "reading-lower"] = tuple(-x for x in coefficients), budget.fraction(
            response.constant - measured_lo + radius)
    return conditioned


def _serialize_responses(responses, axes, observations, budget):
    channels, channels_error = {}, {}
    for name, response in responses.items():
        detail = {
            "nominal_age_seconds": forward.wire_intervals((response.age,), budget)[0],
            "forcing_rate_bounds": forward.wire_intervals((response.forcing_rate,), budget)[0],
            "quadratic_reduction_error": affine._wire_fraction(response.quadratic_error, budget),
            "forcing_age_product_error": affine._wire_fraction(response.forcing_age_error, budget),
            "structural_error": affine._wire_fraction(response.structural_error, budget),
        }
        if name is None:
            target_error = detail
        else:
            age, _, _, measured_lo, measured_hi = observations[name]
            channels_error[name] = {**detail,
                "original_age_seconds": forward.wire_intervals((age,), budget)[0],
                "original_reading_bounds": forward.wire_intervals(((measured_lo, measured_hi),), budget)[0],
            }
            channels[name] = {
                "constant": affine._wire_fraction(response.constant, budget),
                "coefficients": forward._point(axes, (*response.coefficients, Q(0)), budget),
            }
    return channels, {"target": target_error, "channels": channels_error}


def _whole_subset_feasible(cells, names, budget):
    for cell in cells:
        rows = affine._subset(cell["affine_rows"], names)
        if "point" in affine._solve(rows, len(cell["variables"]), budget):
            return True
    return False


def _subset_evidence(cells, names, budget):
    """Retain one feasible point, or a dual contradiction for every stage cell."""
    excluded = []
    for index, cell in enumerate(cells):
        rows = affine._subset(cell["affine_rows"], names)
        certificate = affine._solve(rows, len(cell["variables"]), budget)
        if "point" in certificate:
            return {"cell": index, "point": certificate["point"]}
        excluded.append(certificate["multipliers"])
    return {"multipliers": excluded}


def witnessed_joint_exclusion(world, names, budget=None):
    """Verify the proposed minimal contradiction across *all* stage assignments."""
    selected = set(names)
    if world["feasible"] or len(selected) < 2 or not selected <= world["channel_names"]:
        return False
    if selected == set(world["joint_exclusion"] or ()):
        return True
    budget = Budget() if budget is None else budget
    cells = world["staged_cells"]
    return (not _whole_subset_feasible(cells, selected, budget)
            and all(_whole_subset_feasible(cells, selected - {name}, budget) for name in sorted(selected)))


def _contradiction(cells, observations, budget):
    # The union of the observed terms in each checked dual already excludes
    # every phase cell, although different cells can use different channels.
    supported = set()
    for cell in cells:
        supported.update(affine._support(cell["affine_rows"], cell["certificate"]["multipliers"]))
    require(supported, _CODE + "_EMPTY_PRIOR")
    # An omitted reading has zero coefficient in each original dual. Restrict
    # each vector to the same row order as the reduced systems.
    known = frozenset(supported)
    cache = {known: {"multipliers": [
        tuple(weight for role, weight in zip(cell["affine_rows"], cell["certificate"]["multipliers"], strict=True)
              if role[0] != "channel" or role[1] in known)
        for cell in cells
    ]}}

    def evidence(names):
        key = frozenset(names)
        if key not in cache:
            cache[key] = _subset_evidence(cells, key, budget)
        return cache[key]

    for name in sorted(known):
        trial = supported - {name}
        if trial and "multipliers" in evidence(trial):
            supported = trial
    singleton_evidence = {name: evidence({name}) for name in sorted(observations)}
    singles = [name for name, witness in singleton_evidence.items() if "multipliers" in witness]
    joint = sorted(supported) if len(supported) > 1 else None
    witness = {"singletons": singleton_evidence, "joint": None}
    if joint is not None:
        omissions = {name: evidence(supported - {name}) for name in joint}
        require(all("point" in omitted for omitted in omissions.values()), _CODE + "_MINIMAL_CONTRADICTION")
        witness["joint"] = {"excluded": evidence(supported), "omissions": omissions}
    return singles, joint, witness


def _interval(projection):
    return projection["lower"][0], projection["upper"][0]


def _future_cells(when, probe, instrument, channel_type, axes, pieces, budget):
    """Project a planned observation from fitted states without adding a fit constraint."""
    forecasts, support_witnesses, complete = [], [], True
    dim = len(axes)
    for cell_index, cell in enumerate(pieces):
        fitted = cell["affine_rows"]
        if cell["interval"] is None:
            continue
        (lo, hi), age_certificate = _age_support(fitted, probe, budget)
        design_lo, design_hi = instrument.age
        admissible_lo = max(lo, design_lo, when[0].start)
        admissible_hi = min(hi, design_hi, when[-1].end)
        complete &= lo == admissible_lo and hi == admissible_hi
        stage_witnesses = []
        support_witnesses.append({
            "fitted_cell": cell_index,
            "fitted_age_seconds": (lo, hi),
            "fitted_age_certificate": age_certificate,
            "stages": stage_witnesses,
        })
        if admissible_lo > admissible_hi:
            continue
        for stage in _stage_choices(when, admissible_lo, admissible_hi):
            window = max(admissible_lo, stage.start), min(admissible_hi, stage.end)
            rows = fitted.copy()
            _age_rows(rows, ("forecast", stage.name), probe, *window, budget)
            rate, slopes = stage.states[probe.state][3]
            rate_range, rate_certificate = _affine_range(rows, rate, (*slopes, Q(0)), budget)
            response = staged.model_response(probe, stage, window, rate_range, budget)
            require(response.kind == channel_type, _CODE + "_FORECAST_UNIT")
            radius = budget.fraction(_radius(response, budget) + instrument.half_width)
            projected = affine_projection.project(tuple(rows.values()), dim, response.constant,
                                                  (*response.coefficients, radius), budget=budget)
            stage_witnesses.append({
                "stage": stage.name,
                "row_roles": tuple(rows),
                "forcing_certificate": rate_certificate,
            })
            forecasts.append((_interval(projected), {
                "stage": stage.name, "age_seconds": forward.wire_intervals((window,), budget)[0],
                "forcing_rate_bounds": forward.wire_intervals((rate_range,), budget)[0],
                "quadratic_reduction_error": affine._wire_fraction(response.quadratic_error, budget),
                "forcing_age_product_error": affine._wire_fraction(response.forcing_age_error, budget),
                "structural_error": affine._wire_fraction(response.structural_error, budget),
                "instrument_error": affine._wire_fraction(instrument.half_width, budget),
                "reading_extrema": forward._extrema(rows, axes, projected, budget),
            }))
    support = union(interval for interval, _ in forecasts)
    return {"status": "NO_ADMITTED_FORECAST_SUPPORT" if not support else "OUTER_ENCLOSURE" if complete else "PARTIAL_AGE_SUPPORT",
            "reading_enclosure": forward.wire_intervals(support, budget),
            "stage_projections": [row for _, row in forecasts]}, support_witnesses


def _cell_reports(phases, probes, axes, observations, channel_types, target_type, budget):
    internals, report = [], []
    enclosed = False
    for selected, prior, _ in phases:
        budget.tick()
        responses, support_proofs = {}, {}
        for name, probe in probes.items():
            stage = selected[name]
            rate, slopes = stage.states[probe.state][3]
            rate_support, rate_certificate = _affine_range(prior, rate, (*slopes, Q(0)), budget)
            age_support, age_certificate = _age_support(prior, probe, budget)
            responses[name] = staged.model_response(probe, stage, age_support, rate_support, budget)
            support_proofs[name] = {
                "age": None if age_certificate is None else forward._extrema(prior, axes, age_certificate, budget),
                "forcing": None if rate_certificate is None else forward._extrema(prior, axes, rate_certificate, budget),
            }
        target = responses[None]
        require(target.kind == target_type, _CODE + "_TARGET_UNIT")
        exact = not any(row.quadratic_error or row.forcing_age_error or row.structural_error for row in responses.values())
        enclosed |= not exact
        target_radius = _radius(target, budget)
        objective = target.constant, (*target.coefficients, target_radius)
        dimension = len(axes)
        prior_result = affine_projection.project(tuple(prior.values()), dimension, *objective, budget=budget)
        rows = _rows_for_readings(prior, probes, responses, observations, channel_types, budget)
        certificate = affine._solve(rows, dimension, budget)
        projected = None
        if "point" in certificate:
            projected = affine_projection.project(tuple(rows.values()), dimension, *objective, budget=budget)
        channels, uncertainties = _serialize_responses(responses, axes, observations, budget)
        internals.append({
            "variables": axes, "prior_rows": prior, "affine_rows": rows, "certificate": certificate,
            "objective": objective, "support_extrema": {"target": support_proofs[None],
                "channels": {name: support_proofs[name] for name in observations}},
            "interval": _interval(projected) if projected is not None else None,
            "prior_interval": _interval(prior_result),
        })
        report.append({
            **_selection(selected), "response_scope": "exact" if exact else "outer-enclosure",
            "prior_target_extrema": forward._extrema(prior, axes, prior_result, budget),
            "target_extrema": None if projected is None else forward._extrema(rows, axes, projected, budget),
            "contradiction": None if projected is not None else forward._weights(rows, certificate["multipliers"], budget),
            "simulated_channels": channels, "uncertainty_dependencies": uncertainties,
        })
    return internals, report, enclosed


def evaluate(ref, observations, bounds, sources, target_type, attachment, budget):
    """Return exact branch unions when all radii vanish, otherwise an outer projection."""
    require(TARGET_REMAINDER not in bounds, _CODE + "_RESERVED_AXIS")
    model._inventory(ref["nuisance_constraints"], 0)
    for row in ref["nuisance_constraints"].values():
        model._fields(row, ("coefficients", "upper"))
        require(type(row["coefficients"]) is dict and TARGET_REMAINDER not in row["coefficients"], _CODE + "_RESERVED_AXIS")
    bounds = dict(sorted(bounds.items()))
    projection_bounds = {**bounds, TARGET_REMAINDER: (Q(-1), Q(1))}
    axes = tuple(projection_bounds)
    prior = affine._prior(ref, projection_bounds, axes)
    base = affine._solve(prior, len(axes), budget)
    require("point" in base, _CODE + "_EMPTY_PRIOR")
    channel_types = {name: unit(row["unit"], budget)[0] for name, row in ref["channels"].items()}
    planned = {name: item for name, item in observations.items() if isinstance(item, model.PlannedInstrument)}
    readings = {name: item for name, item in observations.items() if name not in planned}
    raw_probes = {None: ref["probes"]["target"], **{name: ref["probes"]["channels"][name] for name in sorted(readings)}}
    worlds, witnesses, simulations, errors = {}, {}, {}, {}
    law_cache = {}
    enclosed = False
    for name, record in sorted(ref["worlds"].items()):
        model._fields(record, ("dynamics",))
        pin = record["dynamics"]
        require(type(pin) is str and pin not in sources, _CODE + "_LAW_ORIGINAL", path=name)
        if pin not in law_cache:
            trajectory = staged.read_trajectory(attachment(pin), bounds, budget)
            probes = {label: staged.read_probe(probe, trajectory, bounds, budget, target=label is None)
                      for label, probe in raw_probes.items()}
            phases, pruned, coverage = _phase_cells(prior, probes, trajectory.stages, axes, base, budget)
            cells, reports, inexact = _cell_reports(phases, probes, axes, readings, channel_types, target_type, budget)
            law_cache[pin] = cells, reports, pruned, coverage, inexact, trajectory
        cells, reports, pruned, coverage, inexact, _ = law_cache[pin]
        enclosed |= inexact
        intervals = union(cell["interval"] for cell in cells if cell["interval"] is not None)
        unconditioned = union(cell["prior_interval"] for cell in cells)
        excluded, joint, conflict = ([], None, None) if intervals else _contradiction(cells, readings, budget)
        worlds[name] = {
            "world_id": name, "baseline_compatible": True, "feasible": bool(intervals),
            "staged_cells": cells, "stage_coverage": coverage, "intervals": intervals, "prior_intervals": unconditioned,
            "joint_exclusion": joint, "excluded_by": excluded, "channel_names": frozenset(readings),
            "conflict_witnesses": conflict,
        }
        witnesses[name] = {"dynamics": pin, "excluded_by": excluded, "joint_exclusion": joint,
                           "pruned_stage_prefixes": pruned, "stage_cells": [
            {role: value for role, value in row.items() if role not in ("simulated_channels", "uncertainty_dependencies")}
            for row in reports
        ]}
        simulations[name] = [row["simulated_channels"] for row in reports]
        errors[name] = [row["uncertainty_dependencies"] for row in reports]
    retained = [name for name, world in worlds.items() if world["feasible"]]
    intervals = union(interval for world in worlds.values() for interval in world["intervals"])
    unconditioned = union(interval for world in worlds.values() for interval in world["prior_intervals"])
    result = {
        "reference_format": ref["format"], "model_identity": ref["model_id"], "study_sampling": "supplied-measurements",
        "measurement_witnesses": witnesses, "retained_worlds": retained, "prior_feasible_point": forward._point(axes, base["point"], budget),
        "simulation_digests": sorted(law_cache), "simulated_channels": simulations, "uncertainty_dependencies": errors,
        "stage_reduction_method": staged.METHOD,
    }
    if planned:
        result.update(
            planned_instrument_digests=sorted(ref["channels"][name]["source"] for name in planned),
            future_outcomes_used_for_fit=False,
        )
        try:
            predictions, forecast_support = {}, {}
            for pin, (cells, _, _, _, _, trajectory) in law_cache.items():
                predictions[pin], forecast_support[pin] = {}, {}
                for label, instrument in sorted(planned.items()):
                    probe = staged.read_probe(ref["probes"]["channels"][label], trajectory, bounds, budget)
                    require(trajectory.stages[0].states[probe.state][0] == channel_types[label], _CODE + "_FORECAST_UNIT")
                    forecast, trace = _future_cells(trajectory.stages, probe, instrument, channel_types[label],
                                                    axes, cells, budget)
                    predictions[pin][label], forecast_support[pin][label] = forecast, trace
        except VerificationError as error:
            if error.status != "RESOURCE_LIMIT" and error.code != "UNRESOLVED_OBLIGATION":
                raise
            result["planned_observation_forecasts"] = {"status": "UNRESOLVED", "diagnostic": error.diagnostic()}
        else:
            result["planned_observation_forecasts"] = {
                "status": "CONDITIONAL_ENCLOSURES",
                "worlds": {name: predictions[row["dynamics"]] for name, row in sorted(ref["worlds"].items())},
            }
            for name, world in sorted(ref["worlds"].items()):
                worlds[name]["planned_forecast_witnesses"] = forecast_support[world["dynamics"]]
    if enclosed:
        result.update(result_kind="outer-enclosure", status="outer-enclosure-model-conditional/v1" if intervals else "empty-world-class",
                      enclosed_intervals=intervals, prior_enclosed_intervals=unconditioned,
                      target_enclosure_intervals=forward.wire_intervals(intervals, budget),
                      prior_target_enclosure_intervals=forward.wire_intervals(unconditioned, budget))
    else:
        singleton = len(intervals) == 1 and intervals[0][0] == intervals[0][1]
        result.update(result_kind="exact-attainable-set", status=("empty-world-class" if not intervals else
                      "point-model-conditional/v1" if singleton else "set-model-conditional/v1"),
                      identified_intervals=intervals, prior_intervals=unconditioned,
                      identified_target_intervals=forward.wire_intervals(intervals, budget),
                      prior_target_intervals=forward.wire_intervals(unconditioned, budget))
    return result, worlds, sorted(sources)
