"""Condition calibrated physical histories on original dated-horizon inequalities."""
from scicert.core.codec import canonical
from scicert.core.errors import require
from scicert.evidence import affine_worlds, calibrated_proxy_history as calibrated
from scicert.evidence import continuous_forward_worlds, coupled_history, coupled_history_attainment, forward_worlds
from scicert.numerics import affine_feasibility, calibrated_history_projection, chronology_projection, closed_intervals
from scicert.numerics import coupled_history as flow

from . import stratigraphic_clock, stratigraphic_reading_conflict


def _responses(q, law, ref, bounds, observations, curves, target_kind, budget):
    if "steps" in q:
        probes = {None: ref["probes"]["target"], **ref["probes"]["channels"]}
        observed_ages = {name: row[0] for name, row in observations.items()}
        responses, trace = flow.evaluate(law, bounds, probes, observed_ages, budget, steps=q["steps"])
        target, channels = calibrated.calibrate_responses(responses, ref, curves, target_kind, budget)
        return target, channels, trace
    target, channels = calibrated.responses_for(law, ref, bounds, observations, curves, target_kind,
                                               q["trajectory_reduction"], budget)
    return target, channels, None


def _dependencies(q, ref, target, channels, observations, curve_docs, budget, trace):
    def metadata(name, response, event):
        probe = ref["probes"]["target"] if name is None else ref["probes"]["channels"][name]
        details = continuous_forward_worlds._response_details(response, budget)
        if trace is not None:
            profile = trace["target"] if name is None else trace["channels"][name]
            details.update(solver_error=profile["solver_error"], chronology_error=profile["chronology_error"])
        return {**details, "event": event, "state": probe["state"], "support": probe["support"],
                "time_datum": probe["time_datum"]}

    readings = {}
    for name, (response, curve) in channels.items():
        pin, doc = curve_docs[name]
        age, _, _, low, high = observations[name]
        readings[name] = {**metadata(name, response, q["channel_events"][name]),
                          "source": ref["channels"][name]["source"], "curve": pin,
                          "input_unit": doc["input_unit"], "output_unit": doc["output_unit"],
                          "reading_age_bounds": [affine_worlds._wire_fraction(v, budget) for v in age],
                          "reading_bounds": [affine_worlds._wire_fraction(v, budget) for v in (low, high)],
                          "calibration_output_discrepancy": affine_worlds._wire_fraction(curve.discrepancy, budget)}
    return {"target": metadata(None, target, q["target_event"]), "channels": readings}


def _condition(date_support, include_heldout, parameter_order, axes, prior_rows, world_pins, laws,
               observations, curve_docs, exact, charge, budget, raw_cells=None, *, attained=False, capture_pin=None):
    support = date_support["fit_and_heldout_support" if include_heldout else "fit_support"] or []
    vertices = {cell["calibration_cell"]: cell["vertices"] for cell in support}
    priors, fitted, cells = [], [], []
    witnesses = "world_witnesses" if exact else "relaxation_witnesses"
    for cell in date_support["affine_cells"]:
        index = cell["calibration_cell"]
        planes = cell["fit_rows"] + cell["withheld_rows"] if include_heldout else cell["fit_rows"]
        dated = chronology_projection.lift_rows(axes, planes, parameter_order, budget)
        rows = {**prior_rows, **dated}
        feasible = affine_feasibility.solve(tuple(rows.values()), len(axes), budget=budget)
        record = {"calibration_cell": index, "vertices": vertices.get(index, []), "chronology_rows": planes}
        if "multipliers" in feasible:
            record["dated_prior_contradiction"] = forward_worlds._weights(rows, feasible["multipliers"], budget)
        charge(record)
        record[witnesses] = {}
        if attained:
            record["attainment_by_world"] = {}
        cells.append(record)
        raw_worlds = {}
        if raw_cells is not None:
            raw_cells.append((rows, feasible, raw_worlds))
        if "multipliers" in feasible:
            # This contradiction applies to every world before any proxy observation.
            continue

        # Coverage and inverse images are established on the physical *and* dated
        # prior. Infeasible calibration cells impose no coverage obligations.
        by_law, attained_by_law = {}, {}
        for name, pin in world_pins.items():
            if pin not in by_law:
                target, channels, inputs, zero_defect = laws[pin]
                projection = calibrated_history_projection.project(rows, axes, target, inputs, budget)
                if raw_cells is not None and (capture_pin is None or capture_pin == pin):
                    raw_worlds[pin] = projection
                by_law[pin] = calibrated._report_world(projection, rows, axes, target, channels,
                                                       observations, curve_docs, budget,
                                                       attainable=zero_defect is not False)
                if zero_defect is not None:
                    by_law[pin]["euler_path_solves_registered_equations"] = zero_defect
                if attained:
                    attained_by_law[pin] = coupled_history_attainment.compute(
                        rows, axes, target, channels, projection, budget)
                priors.append(projection["prior_interval"])
                fitted.extend(projection["conditioned_intervals"])
            world = {"dynamics": pin, **by_law[pin]}
            charge(world)
            record[witnesses][name] = world
            if attained:
                attainment = attained_by_law[pin]
                charge(attainment)
                record["attainment_by_world"][name] = attainment
    return closed_intervals.union(priors), closed_intervals.union(fitted), cells


def _bracket(lower, upper, budget):
    lower = forward_worlds.wire_intervals(closed_intervals.union(lower), budget)
    upper = forward_worlds.wire_intervals(closed_intervals.union(upper), budget)
    return {"attainable_lower_bound": lower, "attainable_upper_bound": upper, "exact": lower == upper}


def _attained_intervals(cells, *, prior):
    for cell in cells:
        for witness in cell["attainment_by_world"].values():
            if prior:
                band = witness["prior_branch"]["attained_target_interval"]
                if band is not None:
                    yield from closed_intervals.components([band])
            else:
                yield from closed_intervals.components(witness["attainable_lower_bound"])


def _world_fit(cells, worlds, channels, exact, budget):
    """A reading can have a separate witness in any dated cell of the same world."""
    witness_key = "world_witnesses" if exact else "relaxation_witnesses"
    output = {}
    for world in worlds:
        witnesses = dict.fromkeys(channels)
        feasible = False
        attained, possible = [], []
        for cell in cells:
            budget.tick()
            witness = cell["attainment_by_world"].get(world)
            if witness is None:
                continue
            feasible = True
            index = cell["calibration_cell"]
            outer = cell[witness_key][world]
            key = ("identified_target_intervals" if outer["result_kind"] == "exact-attainable-set"
                   else "target_enclosure_intervals")
            if outer[key]:
                possible.append(index)
            if witness["attained_branches"]:
                attained.append(index)
            for name, reading in witness["individual_witnesses"].items():
                if reading is not None and witnesses[name] is None:
                    witnesses[name] = index
        if attained:
            status = "attained"
        elif possible:
            status = "unresolved"
        elif not feasible:
            status = "no-dated-prior"
        elif all(index is not None for index in witnesses.values()):
            status = "individually-attainable-jointly-incompatible"
        else:
            status = "excluded"
        output[world] = {"status": status, "attained_cells": attained, "possible_cells": possible,
                         "individual_witness_cells": witnesses}
    return output


def _union_brackets(reports, field, budget):
    bounds = [r[field] for r in reports]
    return _bracket((band for b in bounds for band in closed_intervals.components(b["attainable_lower_bound"])),
                    (band for b in bounds for band in closed_intervals.components(b["attainable_upper_bound"])), budget)


def roster_attainment(result, reports, budget):
    def publish(phase, archives):
        phase["prior_target"] = _union_brackets(archives.values(), "prior_target", budget)
        phase["conditioned_target"] = _union_brackets(archives.values(), "conditioned_target", budget)
        phase["witnessed_archive_histories"] = []
        phase["unresolved_archive_histories"] = []
        for name, archive in archives.items():
            states = {row["status"] for row in archive["physical_fit_by_world"].values()}
            if "attained" in states:
                phase["witnessed_archive_histories"].append(name)
            elif "unresolved" in states:
                phase["unresolved_archive_histories"].append(name)

    publish(result, reports)
    if "heldout_validation" in result:
        publish(result["heldout_validation"], {k: v["heldout_validation"] for k, v in reports.items()})


def fit_history(q, wrapper, sections, events, date_support, parameter_order, document, budget, *,
                validate_heldout=False, raw_projection=None, reading_conflict=None):
    """Project all proxy branches with the same chronology, calibration and deposition coordinates."""
    from .stratigraphic_identification import COUPLED_BOUNDS_REQUESTS, _interval_result

    attained = q["format"] in COUPLED_BOUNDS_REQUESTS
    ref, target_kind, observations, bounds, readings, curves = calibrated.read_study(
        wrapper, q["target_id"], document, budget)
    stratigraphic_clock.bind_probes(ref, q["chronology"], sections, events, parameter_order,
                                   q["target_event"], q["channel_events"])
    axes = tuple(bounds)
    prior_rows = affine_worlds._prior(ref, bounds, axes)
    base = affine_feasibility.solve(tuple(prior_rows.values()), len(axes), budget=budget)
    require("point" in base, "FINITE_WORLD_EMPTY_PRIOR")
    require("affine_cells" in date_support, "STRATIGRAPHIC_CALIBRATED_CHRONOLOGY_ROWS")

    world_pins = {name: spec["dynamics"] for name, spec in sorted(ref["worlds"].items())}
    conflict_pin, conflict_phase = None, None
    if reading_conflict is not None:
        require(reading_conflict["world"] in world_pins and set(reading_conflict["readings"]) <= observations.keys(),
                "STRATIGRAPHIC_READING_CONFLICT")
        conflict_pin = world_pins[reading_conflict["world"]]
        conflict_phase = reading_conflict["phase"]
    capture_pin = conflict_pin if raw_projection is None else None
    # A cell can reuse one law across many named worlds. Account for every
    # serialized copy while producing the witnesses, including held-out cells.
    witness_bytes = 0

    def charge(record):
        nonlocal witness_bytes
        witness_bytes += len(canonical(record, budget.limits))
        require(witness_bytes <= budget.limits.bytes, "BYTE_LIMIT", "Stratigraphic projection certificates")
        budget.tick()

    laws, dependencies, traces = {}, {}, {}
    exact = True
    for pin in sorted(set(world_pins.values())):
        target, channels, trace = _responses(q, document(pin), ref, bounds, observations, curves, target_kind, budget)
        zero_defect = None
        if trace is not None:
            charge(trace)
            traces[pin] = trace
            zero_defect = all(stage["defect_slope_bound"] == "0/1" for stage in trace["mesh"])
        inputs = {name: (*pair, observations[name][-2:]) for name, pair in channels.items()}
        laws[pin] = target, channels, inputs, zero_defect
        dependencies[pin] = _dependencies(q, ref, target, channels, observations, curves, budget, trace)
        exact &= zero_defect is not False and target.reduction_error == target.structural_error == 0 and all(
            r.reduction_error == r.structural_error == curve.discrepancy == 0 for r, curve in channels.values())

    def control_ids(field):
        return sorted({plane["constraint"][1] for cell in date_support["affine_cells"] for plane in cell[field]
                       if plane["constraint"][0] == "dated-control"})

    fit_cases = [] if raw_projection is not None or conflict_phase == "fitted" else None
    prior, conditioned, cells = _condition(
        date_support, False, parameter_order, axes, prior_rows, world_pins, laws, observations, curves,
        exact, charge, budget, fit_cases, attained=attained, capture_pin=capture_pin)
    if raw_projection is not None:
        raw_projection.update(worlds=world_pins, fit=fit_cases)
        if "steps" in q:
            raw_projection["ode_traces"] = traces
    method = ({"steps": q["steps"], "solver_method": coupled_history.METHOD, "ode_traces": traces}
              if "steps" in q else {"trajectory_reduction": q["trajectory_reduction"]})
    report = {**_interval_result(prior, conditioned, exact, budget), "cells": cells,
              "model_identity": ref["model_id"], "physical_model": wrapper["physical_model"],
              **method, "target_coordinate": ref["target_coordinate"],
              "fitted_dated_controls": control_ids("fit_rows"),
              "nuisance_axes": list(axes), "measurement_digests": sorted(readings), "simulation_digests": sorted(laws),
              "calibrations": wrapper["calibrations"], "calibration_empirically_established": False,
              "uncertainty_dependencies": {name: {"dynamics": pin, **dependencies[pin]} for name, pin in world_pins.items()}}
    if attained:
        report["prior_target"] = _bracket(_attained_intervals(cells, prior=True), prior, budget)
        report["conditioned_target"] = _bracket(_attained_intervals(cells, prior=False), conditioned, budget)
        report["physical_fit_by_world"] = _world_fit(cells, world_pins, observations, exact, budget)
    validated = None
    if validate_heldout:
        withheld_cases = [] if raw_projection is not None or conflict_phase == "heldout" else None
        _, validated, validation_cells = _condition(date_support, True, parameter_order, axes, prior_rows, world_pins,
                                                   laws, observations, curves, exact, charge, budget, withheld_cases,
                                                   attained=attained, capture_pin=capture_pin)
        if raw_projection is not None:
            raw_projection["withheld"] = withheld_cases
        report["heldout_validation"] = {**_interval_result(conditioned, validated, exact, budget),
                                        "withheld_dated_controls": control_ids("withheld_rows"), "cells": validation_cells}
        if attained:
            followup = report["heldout_validation"]
            followup["prior_target"] = report["conditioned_target"]
            followup["conditioned_target"] = _bracket(_attained_intervals(validation_cells, prior=False), validated, budget)
            followup["physical_fit_by_world"] = _world_fit(validation_cells, world_pins, observations, exact, budget)
    if reading_conflict is not None:
        phase_cells, phase_cases = (cells, fit_cases) if conflict_phase == "fitted" else (validation_cells, withheld_cases)
        indices = [cell["calibration_cell"] for cell in phase_cells]
        responses = {name: response for name, (response, _) in laws[conflict_pin][1].items()}
        review, certificates = stratigraphic_reading_conflict.evaluate(
            reading_conflict, axes, responses, conflict_pin, indices, phase_cases, charge, budget,
            retain_certificates=raw_projection is not None)
        report["reading_conflict"] = review
        if raw_projection is not None:
            raw_projection["reading_conflict"] = certificates
    canonical(report, budget.limits)
    return report, prior, conditioned, validated
