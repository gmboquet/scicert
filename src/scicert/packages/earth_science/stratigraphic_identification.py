"""Condition continuous physical studies on fitted age-depth histories.

Each calibration cell retains its entire polygon in the original calibration and
deposition coordinates. The same columns govern the clock, physical trajectories
and proxy observations. The source selects the chronology and physical measurement
model by digest or selects a complete roster of history-specific models. The
independently adopted request maps every physical channel to its event. The prior
target includes the fitted dated controls. The conditioned target adds all physical
measurements. No distribution over histories, cells or discrepancies is used.
"""
from dataclasses import replace
from itertools import chain

from scicert.core.budget import Budget, Limits
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.evidence import calibrated_originals, chronology_proxy, coupled_history
from scicert.evidence import finite_world_measurements, forward_worlds, joint_chronology
from scicert.numerics import chronology_projection, closed_intervals, continuous_forward
from scicert.packages.evidence import original_bytes

from . import stratigraphic_clock, stratigraphic_discrimination, stratigraphic_reading_conflict


REQUEST = "scicert-stratigraphic-identification-request/1"
RESULT = "scicert-stratigraphic-identification-result/1"
AFFINE_REQUEST = "scicert-stratigraphic-identification-request/2"
AFFINE_RESULT = "scicert-stratigraphic-identification-result/2"
HISTORY_SET_REQUEST = "scicert-stratigraphic-history-set-request/1"
HISTORY_SET_RESULT = "scicert-stratigraphic-history-set-result/1"
AFFINE_HISTORY_SET_REQUEST = "scicert-stratigraphic-history-set-request/2"
AFFINE_HISTORY_SET_RESULT = "scicert-stratigraphic-history-set-result/2"
CALIBRATED_REQUEST = "scicert-stratigraphic-identification-request/3"
CALIBRATED_RESULT = "scicert-stratigraphic-identification-result/3"
CALIBRATED_HISTORY_SET_REQUEST = "scicert-stratigraphic-history-set-request/3"
CALIBRATED_HISTORY_SET_RESULT = "scicert-stratigraphic-history-set-result/3"
COUPLED_REQUEST = "scicert-stratigraphic-identification-request/4"
COUPLED_RESULT = "scicert-stratigraphic-identification-result/4"
COUPLED_HISTORY_SET_REQUEST = "scicert-stratigraphic-history-set-request/4"
COUPLED_HISTORY_SET_RESULT = "scicert-stratigraphic-history-set-result/4"
COUPLED_BOUNDS_REQUEST = "scicert-stratigraphic-identification-request/5"
COUPLED_BOUNDS_RESULT = "scicert-stratigraphic-identification-result/5"
COUPLED_HISTORY_SET_BOUNDS_REQUEST = "scicert-stratigraphic-history-set-request/5"
COUPLED_HISTORY_SET_BOUNDS_RESULT = "scicert-stratigraphic-history-set-result/5"
COUPLED_BOUNDS_REQUESTS = (COUPLED_BOUNDS_REQUEST, COUPLED_HISTORY_SET_BOUNDS_REQUEST)
COUPLED_BOUNDS_RESULTS = (COUPLED_BOUNDS_RESULT, COUPLED_HISTORY_SET_BOUNDS_RESULT)
COUPLED_REQUESTS = (COUPLED_REQUEST, COUPLED_HISTORY_SET_REQUEST, *COUPLED_BOUNDS_REQUESTS)
COUPLED_RESULTS = (COUPLED_RESULT, COUPLED_HISTORY_SET_RESULT, *COUPLED_BOUNDS_RESULTS)
HISTORY_MODELS = "scicert-stratigraphic-history-models/1"


def _projection(projected, world, budget):
    if projected is None:
        return None, None
    result, labels = projected
    if "multipliers" in result:
        return None, {"contradiction": forward_worlds._weights(labels, result["multipliers"], budget)}
    interval = (result["lower"][0], result["upper"][0])
    return interval, {"extrema": forward_worlds._extrema(labels, world["variables"], result, budget)}


def _condition(date_support, worlds, parameter_order, exact, budget, *, validate_heldout=False):
    include_prior = not validate_heldout
    support_key = "fit_and_heldout_support" if validate_heldout else "fit_support"
    fitted = date_support[support_key]
    affine = "affine_cells" in date_support
    vertices = {cell["calibration_cell"]: cell["vertices"] for cell in fitted} if affine else None
    project = chronology_projection.project_rows if affine else chronology_projection.project_cell
    source_cells = date_support["affine_cells"] if affine else fitted
    priors, conditioned, cells = [], [], []
    for cell in source_cells:
        index = cell["calibration_cell"]
        polygon = vertices.get(index, []) if affine else cell["vertices"]
        if affine:
            constraints = cell["fit_rows"] + cell["withheld_rows"] if validate_heldout else cell["fit_rows"]
        else:
            constraints = [tuple(closed_intervals.endpoint(v) for v in vertex) for vertex in polygon]
        histories = {}
        for name, world in worlds.items():
            prior_result, fit_result = project(world, constraints, parameter_order, budget, include_prior=include_prior)
            prior, prior_witness = _projection(prior_result, world, budget)
            fit, fit_witness = _projection(fit_result, world, budget)
            if prior is not None:
                priors.append(prior)
            if fit is not None:
                conditioned.append(fit)
            histories[name] = {"conditioned": fit_witness}
            if include_prior:
                histories[name]["prior"] = prior_witness
        cells.append({"calibration_cell": index, "vertices": polygon,
                      **({"chronology_rows": constraints} if affine else {}),
                      "world_witnesses" if exact else "relaxation_witnesses": histories})
    return closed_intervals.union(priors), closed_intervals.union(conditioned), cells


def _interval_result(prior, conditioned, exact, budget):
    if not conditioned:
        status = "empty-world-class"
    elif not exact:
        status = "outer-enclosure-model-conditional/v1"
    elif len(conditioned) == 1 and conditioned[0][0] == conditioned[0][1]:
        status = "point-model-conditional/v1"
    else:
        status = "set-model-conditional/v1"
    prior_key = "prior_target_intervals" if exact else "prior_target_enclosure_intervals"
    conditioned_key = "identified_target_intervals" if exact else "target_enclosure_intervals"
    return {prior_key: forward_worlds.wire_intervals(prior, budget),
            conditioned_key: forward_worlds.wire_intervals(conditioned, budget),
            "result_kind": "exact-attainable-set" if exact else "outer-enclosure",
            "identification_status": status}


def _fit_history(q, pin, sections, events, date_support, parameter_order, document, budget,
                 *, validate_heldout=False, raw_projection=None, reading_conflict=None):
    ref = document(pin)
    if q["format"] in (CALIBRATED_REQUEST, CALIBRATED_HISTORY_SET_REQUEST, *COUPLED_REQUESTS):
        from .calibrated_stratigraphic_history import fit_history
        return fit_history(q, ref, sections, events, date_support, parameter_order, document, budget,
                           validate_heldout=validate_heldout, raw_projection=raw_projection,
                           reading_conflict=reading_conflict)
    require(type(ref) is dict and ref.get("format") == finite_world_measurements.CONTINUOUS_FORMAT
            and ref.get("target_id") == q["target_id"] and type(ref.get("target_coordinate")) is dict,
            "STRATIGRAPHIC_STUDY")
    stratigraphic_clock.bind_probes(ref, q["chronology"], sections, events, parameter_order,
                                     q["target_event"], q["channel_events"])
    task = {"target_id": q["target_id"], "target_coordinate": ref["target_coordinate"]}
    fact, worlds, readings = finite_world_measurements.verify(ref, task, document, budget=budget)
    exact = fact["result_kind"] == "exact-attainable-set"
    require(exact or fact["result_kind"] == "outer-enclosure", "STRATIGRAPHIC_RESULT_KIND")
    budget.tick()
    prior, conditioned, cells = _condition(date_support, worlds, parameter_order, exact, budget)
    report = {**_interval_result(prior, conditioned, exact, budget), "cells": cells,
              "target_coordinate": task["target_coordinate"], "measurement_digests": readings,
              "simulation_digests": fact["simulation_digests"],
              "uncertainty_dependencies": fact["uncertainty_dependencies"]}
    validated = None
    if validate_heldout:
        _, validated, validation_cells = _condition(date_support, worlds, parameter_order, exact, budget,
                                                    validate_heldout=True)
        report["heldout_validation"] = {**_interval_result(conditioned, validated, exact, budget),
                                         "cells": validation_cells}
    return report, prior, conditioned, validated


def _models(roster, sections):
    joint_chronology._fields(roster, ("format", "models"))
    models = roster["models"]
    require(roster["format"] == HISTORY_MODELS and type(models) is dict and models.keys() == sections.keys(),
            "STRATIGRAPHIC_HISTORY_ROSTER")
    return models


class _ArchiveBudget(Budget):
    """Share the study's work meter while limiting new archives to remaining output space."""

    def __init__(self, study):
        self.study = study
        self.limits = study.limits
        self.remaining_bytes = study.limits.bytes
        self.remaining_nodes = study.limits.nodes
        self.remaining_raw_nodes = study.limits.nodes

    def tick(self, n=1):
        self.study.tick(n)

    def fraction(self, q):
        return self.study.fraction(q)

    def begin_archive(self):
        require(self.remaining_bytes > 0, "BYTE_LIMIT", "Combined archive reports")
        require(self.remaining_nodes > 0, "RESOURCE_LIMIT", "Combined archive reports")
        self.limits = replace(self.study.limits, bytes=self.remaining_bytes, nodes=self.remaining_nodes)

    def _charge_nodes(self, roots, remaining, *, shared):
        seen = set()
        pending = [iter(roots)]
        work = 0
        while pending:
            try:
                item = next(pending[-1])
            except StopIteration:
                pending.pop()
                continue
            if isinstance(item, (dict, tuple, list)):
                if shared:
                    if id(item) in seen:
                        continue
                    seen.add(id(item))
                pending.append(chain(item.keys(), item.values()) if isinstance(item, dict) else iter(item))
            remaining -= 1
            require(remaining >= 0, "RESOURCE_LIMIT", "Combined archive report and projection nodes")
            work += 1
            if work == 256:
                self.tick(work)
                work = 0
        self.tick(work)
        return remaining

    def retain(self, name, report, raw=None):
        # Include the archive name and separator. The enclosing study is also
        # checked as a whole after its aggregate fields have been assembled.
        self.remaining_bytes -= len(canonical({name: report}, self.limits)) - 1
        self.remaining_nodes = self._charge_nodes((name, report), self.remaining_nodes, shared=False)
        if raw is None:
            return
        require(raw["ode_traces"] is report["ode_traces"], "STRATIGRAPHIC_ODE_TRACE_BINDING")
        # The mesh belongs to the wire report. Only the additional certificate
        # material (including dense endpoint and dual vectors) needs a raw budget.
        self.remaining_raw_nodes = self._charge_nodes((raw["worlds"], raw["fit"], raw.get("withheld", ())),
                                                      self.remaining_raw_nodes, shared=True)


def _fit_roster(q, roster, sections, events, dated, document, budget, raw_projections, conflict, pair):
    reports, prior, conditioned, possible = {}, [], [], []
    validated, possible_after_validation = [], []
    controls = dated.get("selected_heldout_controls")
    if conflict is not None:
        require(conflict["archive"] in roster and (conflict["phase"] != "heldout" or controls),
                "STRATIGRAPHIC_READING_CONFLICT")
    if pair is not None:
        require(all(candidate["archive"] in roster for candidate in pair), stratigraphic_discrimination.BINDING)
    exact = True
    coordinate = readings = None
    laws = set()
    archive_budget = _ArchiveBudget(budget) if q["format"] in COUPLED_REQUESTS else None
    for history, pin in sorted(roster.items()):
        if archive_budget is not None:
            archive_budget.begin_archive()
        raw = raw_projections.setdefault(history, {}) if raw_projections is not None else None
        report, before, after, checked = _fit_history(
            q, pin, sections[history], events, dated["histories"][history],
            dated["parameter_order"], document, archive_budget or budget, validate_heldout=controls is not None,
            raw_projection=raw,
            reading_conflict=conflict if conflict is not None and conflict["archive"] == history else None)
        entry = {"model": pin, **report}
        if archive_budget is not None:
            archive_budget.retain(history, entry, raw)
        if coordinate is None:
            coordinate = report["target_coordinate"]
            readings = report["measurement_digests"]
        require(report["target_coordinate"] == coordinate, "STRATIGRAPHIC_SHARED_TARGET")
        require(report["measurement_digests"] == readings, "STRATIGRAPHIC_SHARED_READINGS")
        if after:
            possible.append(history)
        if checked:
            possible_after_validation.append(history)
            validated.extend(checked)
        prior.extend(before)
        conditioned.extend(after)
        laws.update(report["simulation_digests"])
        exact &= report["result_kind"] == "exact-attainable-set"
        reports[history] = entry
    retained_key = "retained_archive_histories" if exact else "possibly_retained_archive_histories"
    conditioned = closed_intervals.union(conditioned)
    result = {**_interval_result(closed_intervals.union(prior), conditioned, exact, budget),
              "histories": reports, retained_key: possible, "target_coordinate": coordinate,
              "measurement_digests": readings, "simulation_digests": sorted(laws)}
    if controls is not None:
        result["heldout_validation"] = {
            **_interval_result(conditioned, closed_intervals.union(validated), exact, budget),
            "controls": {key: dated["controls"][key] for key in controls},
            retained_key: possible_after_validation,
            "excluded_since_fit": sorted(set(possible) - set(possible_after_validation)),
            "independent_acquisition_established": False,
        }
    if q["format"] in COUPLED_BOUNDS_REQUESTS:
        from .calibrated_stratigraphic_history import roster_attainment
        roster_attainment(result, reports, budget)
    if conflict is not None:
        result["reading_conflict"] = reports[conflict["archive"]]["reading_conflict"]
    if pair is not None:
        stratigraphic_discrimination.report(result, reports, pair)
    return result


def evaluate_source(value, store, request, *, history_set=False, released_control=None,
                    budget=None, raw_projections=None):
    """Open the original studies and compute support after dated-control and proxy fit."""
    q = decode(request, joint_chronology.LIMITS)
    selection = ("models",) if history_set else ("model", "archive_history")
    optional = ("heldout_controls",) if history_set and type(q) is dict and "heldout_controls" in q else ()
    calibrated = type(q) is dict and q.get("format") in (CALIBRATED_REQUEST, CALIBRATED_HISTORY_SET_REQUEST)
    coupled = type(q) is dict and q.get("format") in COUPLED_REQUESTS
    if calibrated:
        optional += ("trajectory_reduction",)
    if coupled:
        optional += ("steps",)
    if type(q) is dict and q.get("format") in COUPLED_BOUNDS_REQUESTS and "reading_conflict" in q:
        optional += ("reading_conflict",)
    if (history_set and type(q) is dict and q.get("format") == COUPLED_HISTORY_SET_BOUNDS_REQUEST
            and "heldout_discrimination" in q):
        optional += ("heldout_discrimination",)
    joint_chronology._fields(q, ("format", "chronology", "target_event", "target_id", "channel_events",
                                 *selection, *optional))
    require(released_control is None or (history_set and "heldout_controls" not in q), "STRATIGRAPHIC_HELDOUT_SELECTION")
    formats = ({HISTORY_SET_REQUEST: HISTORY_SET_RESULT, AFFINE_HISTORY_SET_REQUEST: AFFINE_HISTORY_SET_RESULT,
                CALIBRATED_HISTORY_SET_REQUEST: CALIBRATED_HISTORY_SET_RESULT,
                COUPLED_HISTORY_SET_REQUEST: COUPLED_HISTORY_SET_RESULT,
                COUPLED_HISTORY_SET_BOUNDS_REQUEST: COUPLED_HISTORY_SET_BOUNDS_RESULT} if history_set else
               {REQUEST: RESULT, AFFINE_REQUEST: AFFINE_RESULT, CALIBRATED_REQUEST: CALIBRATED_RESULT,
                COUPLED_REQUEST: COUPLED_RESULT, COUPLED_BOUNDS_REQUEST: COUPLED_BOUNDS_RESULT})
    require(type(q["format"]) is str and q["format"] in formats
            and q["chronology"] == value["chronology_digest"]
            and all(q[k] == value[k] for k in ("target_event", "target_id")), "STRATIGRAPHIC_REQUEST")
    if calibrated:
        require(q["trajectory_reduction"] in (continuous_forward.ORIGIN_REDUCTION, continuous_forward.CENTERED_REDUCTION),
                "UNSUPPORTED_CONTINUOUS_FORWARD_REDUCTION")
    if coupled:
        require(type(q["steps"]) is int and 1 <= q["steps"] <= 4096, "COUPLED_HISTORY_STEP_COUNT")
    if history_set:
        require(q["models"] == value["models_digest"]
                and ("heldout_controls" not in q or type(q["heldout_controls"]) is list), "STRATIGRAPHIC_REQUEST")
    else:
        require(q["model"] == value["model_digest"] and q["archive_history"] == value["archive_history"],
                "STRATIGRAPHIC_REQUEST")
        joint_chronology._id(q["archive_history"])
    conflict = stratigraphic_reading_conflict.read_query(q, history_set=history_set)
    pair = stratigraphic_discrimination.read_pair(q)
    affine = q["format"] not in (HISTORY_SET_REQUEST, REQUEST)
    base = {"format": formats[q["format"]], "request": raw_digest(request),
              "chronology": q["chronology"], **{k: q[k] for k in selection}, "target_event": q["target_event"],
              "target_id": q["target_id"], "channel_events": q["channel_events"],
              "time_datum": stratigraphic_clock.TIME_DATUM, "conditioning": "fit-dated-controls-and-proxy-readings",
              "prior_conditioning": "physical-model-prior-intersected-with-fit-dated-controls",
              "reported_target_units": "canonical-reference-units-of-target-chart",
              "kernel_checked": False, "empirical_qualification_established": False,
              "training_reward_eligible": False}
    if calibrated or coupled:
        base["conditioning"] = "fit-dated-controls-and-calibrated-proxy-readings"
    if calibrated:
        base["trajectory_reduction"] = q["trajectory_reduction"]
    if coupled:
        base.update(steps=q["steps"], solver_method=coupled_history.METHOD)
    budget = budget or Budget(Limits(input_integer_bits=256, arithmetic_bits=8192) if coupled
                              else Limits(input_integer_bits=256))
    reader = calibrated_originals.BoundedOriginals(store, budget, diagnostic="STRATIGRAPHIC") if coupled else None
    opened = reader.opened if reader is not None else set()
    pending_raw = {} if coupled and raw_projections is not None else raw_projections

    def original(key):
        if reader is not None:
            return reader.original(key)
        budget.tick()
        data = original_bytes(store, key, error_code="STRATIGRAPHIC_ORIGINAL", nonempty=True)
        opened.add(key)
        return data

    def document(key):
        return reader.document(key) if reader is not None else decode(original(key))

    try:
        if reader is not None:
            dated, sections, events = chronology_proxy._bounded_chronology(
                reader, q["chronology"], selected_heldout=q.get("heldout_controls"), released_control=released_control)
        else:
            dated, sections, events = chronology_proxy._chronology(original, original(q["chronology"]),
                                                                   selected_heldout=q.get("heldout_controls"),
                                                                   released_control=released_control, include_cell_rows=affine)
        if history_set:
            roster = _models(document(q["models"]), sections)
            report = _fit_roster(q, roster, sections, events, dated, document, budget, pending_raw, conflict, pair)
        else:
            history = q["archive_history"]
            require(history in sections, "STRATIGRAPHIC_ARCHIVE_HISTORY")
            raw = pending_raw.setdefault(history, {}) if pending_raw is not None else None
            report, _, _, _ = _fit_history(q, q["model"], sections[history], events,
                                          dated["histories"][history], dated["parameter_order"], document, budget,
                                          raw_projection=raw, reading_conflict=conflict)
            if coupled and raw is not None:
                _ArchiveBudget(budget).retain(history, report, raw)
        result = {**base, **report, "parameter_order": dated["parameter_order"], "dated_controls": dated["controls"]}
        if released_control is not None:
            result["heldout_validation"]["derived_chronology_request"] = dated["request_sha256"]
        if calibrated or coupled:
            canonical({**result, "status": "OPEN", "originals": sorted(opened)}, budget.limits)
        if coupled and pending_raw is not None:
            for name, material in pending_raw.items():
                raw_projections[name] = material
    except VerificationError as error:
        if error.status != "RESOURCE_LIMIT" and error.code != "UNRESOLVED_OBLIGATION":
            raise
        return {**base, "status": error.status, "result_kind": "unresolved", "originals": sorted(opened),
                "identification_status": "unresolved-model-conditional/v1", "diagnostic": error.diagnostic()}
    return {**result, "status": "OPEN", "originals": sorted(opened)}
