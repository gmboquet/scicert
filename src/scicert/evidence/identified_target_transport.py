"""Affine target transport over a common source-bound historical fit.

The source and destination are probes of the same trajectories under the
same original measurements and nuisance constraints. The verifier replays
both target projections and checks the affine relation at every compatible
assignment. Intervals and estimate errors are in the reference coordinate.
"""
from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.measures import measure_type
from ..numerics import affine_projection, closed_intervals
from ..numerics.rational import format_q, rational
from . import finite_world_measurements as model, forward_worlds
from .calibrated_originals import BoundedOriginals
from .finite_target_map import verify_finite_target_map as verify_finite_target_map
from .vector_observations import _digest


OPERATOR = "identified_target_transport"
REQUEST = "scicert-identified-target-transport-request/1"
RESULT = "scicert-identified-target-transport-result/1"
ARGUMENTS = ("source_request_digest", "destination_request_digest", "scale", "offset",
             "source_estimate", "source_absolute_error")


def check_arguments(value, limits=None):
    limits = limits or Limits(input_integer_bits=256)
    _digest(value["source_request_digest"])
    _digest(value["destination_request_digest"])
    scale, offset, estimate, error = (rational(value[k], limits.input_integer_bits) for k in ARGUMENTS[2:])
    require(scale != 0 and error >= 0, "IDENTIFIED_TRANSPORT_MAP")
    return scale, offset, estimate, error


def _endpoint(pin, originals):
    from ..packages.measurement_inference import REQUEST as IDENTIFICATION_REQUEST

    request = originals.document(pin)
    model._fields(request, ("format", "model_digest", "target_id"))
    require(request["format"] == IDENTIFICATION_REQUEST, "IDENTIFIED_TRANSPORT_TARGET_REQUEST")
    _digest(request["model_digest"])
    ref = originals.document(request["model_digest"])
    require(type(ref) is dict and ref.get("format") in model.FORWARD_FORMATS
            and ref.get("target_id") == request["target_id"] and type(ref.get("target_coordinate")) is dict,
            "IDENTIFIED_TRANSPORT_TARGET_MODEL")
    return request, ref


def _context(ref):
    model._fields(ref.get("probes"), ("channels", "target"))
    return {**{k: v for k, v in ref.items() if k not in ("target_id", "target_coordinate", "probes")},
            "probes": ref["probes"]["channels"]}


def _replay(request, ref, originals, budget):
    task = {"target_id": request["target_id"], "target_coordinate": ref["target_coordinate"]}
    fact, worlds, observations = model.verify(ref, task, originals.document, budget=budget)
    kind = fact.get("result_kind", "exact-attainable-set")
    require(kind in ("exact-attainable-set", "outer-enclosure"), "UNRESOLVED_OBLIGATION")
    exact = kind == "exact-attainable-set"
    components = fact["identified_intervals" if exact else "enclosed_intervals"]
    report = {"model_digest": request["model_digest"], **task, "identification_status": fact["status"],
              "result_kind": kind,
              "target_intervals": forward_worlds.wire_intervals(components, budget),
              "measurement_digests": observations, "simulation_digests": fact["simulation_digests"]}
    if "uncertainty_dependencies" in fact:
        report["uncertainty_dependencies"] = fact["uncertainty_dependencies"]
    return report, worlds, components


def _image(interval, scale, offset, budget):
    endpoints = (budget.fraction(scale*q + offset) for q in interval)
    return tuple(sorted(endpoints))


def _check_world(source, destination, scale, offset, budget):
    require(all(source[key] == destination[key] for key in ("dynamics", "variables", "affine_rows", "feasible")),
            "IDENTIFIED_TRANSPORT_WORLD_BINDING")
    row = {"dynamics": source["dynamics"], "compatible": source["feasible"]}
    if not source["feasible"]:
        return row
    axes, rows = source["variables"], source["affine_rows"]
    a, p = source["objective"]
    b, q = destination["objective"]
    difference = budget.fraction(b - scale*a - offset)
    coefficients = tuple(budget.fraction(y - scale*x) for x, y in zip(p, q, strict=True))
    proof = None
    if any(coefficients):
        extrema = affine_projection.project(tuple(rows.values()), len(axes), difference, coefficients, budget=budget)
        require(extrema["lower"][0] == extrema["upper"][0] == 0, "IDENTIFIED_TRANSPORT_POINTWISE_MAP")
        proof = forward_worlds._extrema(rows, axes, extrema, budget)
    else:
        require(difference == 0, "IDENTIFIED_TRANSPORT_POINTWISE_MAP")
    before, after = source["interval"], destination["interval"]
    require(_image(before, scale, offset, budget) == after, "IDENTIFIED_TRANSPORT_INTERVAL_MAP")
    return {**row, "source_interval": [format_q(v) for v in before], "destination_interval": [format_q(v) for v in after],
            "map_witness": {"difference_constant": format_q(difference),
                            "difference_coefficients": forward_worlds._point(axes, coefficients, budget),
                            "conditioned_difference_extrema": proof}}


def _evaluate(request, result, originals, budget, scale, offset, estimate, error):
    source, source_model = _endpoint(request["source_request_digest"], originals)
    destination, destination_model = _endpoint(request["destination_request_digest"], originals)
    require(canonical(_context(source_model), budget.limits) == canonical(_context(destination_model), budget.limits),
            "IDENTIFIED_TRANSPORT_CONDITIONING")
    reports, worlds, intervals = {}, {}, {}
    for side, question, ref in (("source", source, source_model), ("destination", destination, destination_model)):
        reports[side], worlds[side], intervals[side] = _replay(question, ref, originals, budget)
    source_coordinate = reports["source"]["target_coordinate"]
    destination_coordinate = reports["destination"]["target_coordinate"]
    require(source_coordinate["canonical_meaning"] == destination_coordinate["canonical_meaning"]
            and measure_type(source_coordinate["chart"]["type"]) == measure_type(destination_coordinate["chart"]["type"]),
            "IDENTIFIED_TRANSPORT_QUANTITY")
    result.update(endpoints=reports)
    if any(row["result_kind"] == "outer-enclosure" for row in reports.values()):
        return {**result, "reason": "OUTER_ENCLOSURE_MEMBERSHIP_UNRESOLVED"}
    require(worlds["source"].keys() == worlds["destination"].keys(), "IDENTIFIED_TRANSPORT_WORLD_BINDING")
    comparisons = {name: _check_world(row, worlds["destination"][name], scale, offset, budget)
                   for name, row in worlds["source"].items()}
    result.update(worlds=comparisons)
    before, after = intervals["source"], intervals["destination"]
    if not before:
        return {**result, "reason": "EMPTY_SHARED_WORLD_CLASS"}
    require(closed_intervals.union(_image(part, scale, offset, budget) for part in before) == after,
            "IDENTIFIED_TRANSPORT_INTERVAL_MAP")
    require(max(abs(estimate-before[0][0]), abs(estimate-before[-1][1])) <= error, "IDENTIFIED_TRANSPORT_SOURCE_ERROR")
    return {**result, "transport_relation_checked": True, "reason": None, "result_kind": "exact-attainable-set",
            "destination_target_intervals": forward_worlds.wire_intervals(after, budget),
            "destination_estimate": format_q(budget.fraction(scale*estimate + offset)),
            "destination_absolute_error": format_q(budget.fraction(abs(scale)*error))}


def evaluate(request_raw, *, adopted_digest, attachments, limits=None):
    budget = Budget(limits or Limits(input_integer_bits=256))
    require(type(request_raw) is bytes and raw_digest(request_raw) == adopted_digest, "IDENTIFIED_TRANSPORT_REQUEST_PIN")
    request = decode(request_raw, budget.limits)
    model._fields(request, ("format", *ARGUMENTS))
    require(request["format"] == REQUEST, "IDENTIFIED_TRANSPORT_REQUEST")
    parameters = check_arguments(request, budget.limits)
    originals = BoundedOriginals(attachments, budget, diagnostic="IDENTIFIED_TRANSPORT")
    originals.total = len(request_raw)
    result = {"format": RESULT, "status": "OPEN", "request_sha256": adopted_digest, "result_kind": "unresolved",
              **{key: request[key] for key in ARGUMENTS}, "transport_relation_checked": False,
              "destination_target_intervals": None, "authority": "model-conditional", "kernel_checked": False,
              "causal_identification_established": False, "empirical_qualification_established": False,
              "training_reward_eligible": False}
    try:
        result = _evaluate(request, result, originals, budget, *parameters)
        canonical(result, budget.limits)
    except VerificationError as error:
        if error.status != "RESOURCE_LIMIT" and error.code != "UNRESOLVED_OBLIGATION":
            raise
        result = {**result, "status": error.status, "result_kind": "unresolved", "transport_relation_checked": False,
                  "reason": error.code, "diagnostic": error.diagnostic(), "destination_target_intervals": None}
        result.pop("destination_estimate", None)
        result.pop("destination_absolute_error", None)
    return {**result, "originals": sorted(originals.opened)}


def evaluate_source(value, store, request_raw):
    request = decode(request_raw)
    require(type(request) is dict and all(canonical(request.get(key)) == canonical(value[key]) for key in ARGUMENTS),
            "SCIENTIFIC_IDENTIFIED_TRANSPORT_TARGET")
    return evaluate(request_raw, adopted_digest=raw_digest(request_raw), attachments=store)
