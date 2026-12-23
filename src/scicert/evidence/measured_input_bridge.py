"""Bind original sampler draws and typed measurements to the public input bridge."""

from collections.abc import Mapping

from ..api import verify
from ..core.budget import Budget
from ..core.codec import canonical, decode, digest, raw_digest
from ..core.errors import require
from ..core.measures import q, reading, unit
from ..core.proof_program import elaborate, outcome
from ..numerics.rational import format_q
from .geolean_handoff_common import fields, original_reader, verify_source_index


SELECTION = "scicert-measured-input-bridge-selection/1"
SAMPLER = "scicert-input-bridge-sampler/1"
DRAW = "scicert-input-bridge-sampler-draw/1"
CHART = "scicert-input-bridge-coordinate-chart/1"
MEASUREMENTS = "scicert-input-bridge-measurements/1"
MEASUREMENT = "scicert-input-bridge-measurement/1"
RESULT = "scicert-measured-input-bridge-preparation/1"
ROLES = ("program", "request", "sampler", "measurements", "chart")


def _raw(reference, read, budget):
    pin = verify_source_index(reference, read, budget, prefix="MEASURED_BRIDGE")
    return read(pin, reference["bytes"])


def _document(reference, read, budget, kind, keys):
    code = "MEASURED_BRIDGE_DOCUMENT"
    value = fields(decode(_raw(reference, read, budget), budget.limits), ("format", *keys), code)
    require(value["format"] == kind, code)
    return value


def _coordinate_charts(axes, dimension, budget):
    code = "MEASURED_BRIDGE_CHART"
    require(type(axes) is list and len(axes) == dimension, code)
    charts = []
    for axis in axes:
        fields(axis, ("reference_unit", "permitted_units"), code)
        reference_type, scale, offset = unit(axis["reference_unit"], budget)
        require(scale == 1 and offset == 0 and type(axis["permitted_units"]) is list, code)
        allowed = set()
        for defined in [axis["reference_unit"], *axis["permitted_units"]]:
            require(unit(defined, budget)[0] == reference_type, code)
            allowed.add(canonical(defined, budget.limits))
        charts.append(allowed)
    return charts


def _coordinate(input_value, measured, expected, limits, coordinate_box, budget):
    require(type(measured) is dict and canonical(measured.get("unit"), budget.limits) in limits["units"],
            "MEASURED_BRIDGE_UNIT")
    _, actual = reading(measured, budget)
    require(actual == q(expected, budget), "MEASURED_BRIDGE_RECORDED_COORDINATE")
    ideal = q(input_value, budget)
    lower, upper = (q(coordinate_box[key], budget) for key in ("lower", "upper"))
    require(lower <= ideal <= upper and lower <= actual <= upper, "MEASURED_BRIDGE_COORDINATE_DOMAIN")
    error = budget.fraction(abs(actual - ideal))
    require(error <= limits["error"], "MEASURED_BRIDGE_ENCLOSURE")
    return format_q(error)


def _pairs(sampler, measurements, charts, report, errors, read, budget):
    model = report["procedure"]["base"]["family"]["model"]
    box = model["parameter_box"]
    draws, records = sampler["draws"], measurements["records"]
    require(type(draws) is list and type(records) is list and len(draws) == len(records) == len(report["inputs"]),
            "MEASURED_BRIDGE_ROSTER")
    coordinate_limits = [{"units": axis, "error": q(error, budget)} for axis, error in zip(charts, errors, strict=True)]
    pairs = []
    for ordinal, (draw_ref, recorded_ref, row) in enumerate(zip(draws, records, report["inputs"], strict=True)):
        draw = _document(draw_ref, read, budget, DRAW, ("ordinal", "ideal"))
        measured = _document(recorded_ref, read, budget, MEASUREMENT, ("ordinal", "draw", "readings"))
        require(type(draw["ordinal"]) is int and type(measured["ordinal"]) is int
                and draw["ordinal"] == measured["ordinal"] == ordinal and measured["draw"] == draw_ref,
                "MEASURED_BRIDGE_PAIR")
        ideal, readings = draw["ideal"], measured["readings"]
        require(type(ideal) is list and type(readings) is list and len(ideal) == len(readings) == len(box),
                "MEASURED_BRIDGE_PAIR")
        shifts = [_coordinate(a, b, c, limits, axis, budget) for a, b, c, limits, axis in
                  zip(ideal, readings, row, coordinate_limits, box, strict=True)]
        pairs.append({"draw": draw_ref, "measurement": recorded_ref, "coordinate_errors": shifts})
    return pairs


def _prepare(selection_raw, adopted_digest, originals, budget):
    limits = budget.limits
    require(type(selection_raw) is bytes and isinstance(originals, Mapping), "MEASURED_BRIDGE_BYTES")
    require(len(selection_raw) <= limits.bytes, "BYTE_LIMIT")
    require(raw_digest(selection_raw) == adopted_digest, "MEASURED_BRIDGE_SELECTION")
    selected = fields(decode(selection_raw, limits), ("format", "maximum_risk", *ROLES), "MEASURED_BRIDGE_SELECTION")
    require(selected["format"] == SELECTION, "MEASURED_BRIDGE_SELECTION")
    read = original_reader(originals.__getitem__, frozenset((adopted_digest,)), prefix="MEASURED_BRIDGE")
    packet, request = (_raw(selected[role], read, budget) for role in ("program", "request"))
    program = elaborate(packet, request, originals, budget)
    goal = program.goal()["claim"]
    require(goal["tag"] == "atom" and goal["profile"] in ("input-bridge/v1", "failure-budget/v1"), "MEASURED_BRIDGE_PROFILE")
    evidence = outcome(program, budget)
    require(evidence["observed_record_arithmetic_established"] is True, "MEASURED_BRIDGE_PROCEDURE")
    bridge = goal["claim"]["bridge"] if goal["profile"] == "failure-budget/v1" else goal["claim"]
    report = bridge["report"]
    procedure = digest(report["procedure"], limits)
    sampler = _document(selected["sampler"], read, budget, SAMPLER, ("procedure", "ideal_law", "authority", "draws"))
    measurements = _document(selected["measurements"], read, budget, MEASUREMENTS,
                             ("procedure", "sampler", "chart", "authority", "records"))
    chart = _document(selected["chart"], read, budget, CHART, ("procedure", "axes", "authority"))
    require(all(item["procedure"] == procedure for item in (sampler, measurements, chart))
            and sampler["ideal_law"] == evidence["sampling_law"]["identity"]
            and measurements["sampler"] == selected["sampler"] and measurements["chart"] == selected["chart"],
            "MEASURED_BRIDGE_PROCEDURE")
    for item in (sampler, measurements, chart):
        verify_source_index(item["authority"], read, budget, prefix="MEASURED_BRIDGE")
    bounds = evidence["input_bridge"]
    charts = _coordinate_charts(chart["axes"], len(bounds["coordinate_errors"]), budget)
    pairs = _pairs(sampler, measurements, charts, report, bounds["coordinate_errors"], read, budget)
    risk = q(evidence["observed_mean_report"]["risk"], budget)
    require(0 <= risk <= q(selected["maximum_risk"], budget) <= 1, "MEASURED_BRIDGE_RISK")
    return {
        "format": RESULT, "status": "OPEN", "selection_sha256": adopted_digest,
        "originals": {role: selected[role] for role in ROLES}, "procedure_digest": procedure,
        "root": program.goal()["expected"], "sampler_measurement_pairs": pairs,
        "bounds": bounds, "coverage_lower": format_q(1 - risk), "risk_budget": evidence.get("risk_budget"),
        "observed_mean_report": evidence["observed_mean_report"], "application_conditions": evidence["application_conditions"],
        "physical_acquisition_established": False, "acquisition_law_conformance_established": False,
        "realized_target_membership_established": False,
    }, packet, request


def prepare_measured_input_bridge(selection_raw, *, adopted_digest, originals, budget=None):
    """Check recorded coordinate conversion and the selected mathematical risk budget."""
    prepared, _, _ = _prepare(selection_raw, adopted_digest, originals, budget or Budget())
    return prepared


def verify_measured_input_bridge(selection_raw, *, adopted_digest, originals, proof_backend=None, budget=None):
    """Bind the exact prepared bounds to the ordinary public proof receipt."""
    budget = budget or Budget()
    prepared, packet, request = _prepare(selection_raw, adopted_digest, originals, budget)
    receipt = verify(packet, requested_claim=request, attachments=originals, proof_backend=proof_backend,
                     limits=budget.limits)
    public = receipt.get("outcome")
    require(type(public) is dict and receipt.get("source_digest") == prepared["originals"]["program"]["sha256"]
            and public.get("request_sha256") == prepared["originals"]["request"]["sha256"]
            and public.get("root") == prepared["root"] and public.get("input_bridge") == prepared["bounds"]
            and public.get("observed_mean_report") == prepared["observed_mean_report"]
            and public.get("risk_budget") == prepared["risk_budget"], "MEASURED_BRIDGE_PUBLIC_RECEIPT")
    return {**prepared, "public_receipt": receipt}
