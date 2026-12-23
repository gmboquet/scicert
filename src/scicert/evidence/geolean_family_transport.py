"""Prepare the selected GeoLean competing-history transport originals for formal intake."""

from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q, rational
from .geolean_handoff_common import LIMITS, MAX_ORIGINAL_BYTES, fields, original_reader
from .workload_measurement import _digest


ADOPTION = "scicert-geolean-history-transport-adoption/1"
FORMAT = "scicert-geolean-history-transport-inputs/1"
TASK = "GL-W45-SCI02-HANDOFF"
TARGET = "geolean-history-common-output/1"
REQUEST = "geolean-competing-history-robust-transport/1"
REPORT = "geolean-competing-history-robust-result/1"
WARRANT = "geolean-competing-history-error-warrant/1"
CHANNELS = ("forcing", "boundary", "discrepancy", "coupling", "solver", "approximation")
DUAL = ("candidate", "model", "law", "witness", "request", "report")
UPSTREAM = ["GL-W41-A01", "GL-W44-A01"]
_CODE = "HISTORY_TRANSPORT"
_MAX_MEMBERS = 512


def _reference(value):
    fields(value, ("sha256", "bytes"), _CODE + "_REFERENCE")
    require(_digest(value["sha256"]) and type(value["bytes"]) is int and 0 < value["bytes"] <= MAX_ORIGINAL_BYTES,
            _CODE + "_REFERENCE")
    return value


def _document(raw, format_id, keys):
    value = fields(raw, ("format", *keys), _CODE + "_DOCUMENT")
    require(value["format"] == format_id, _CODE + "_DOCUMENT", format_id)
    return value


def _name(value):
    require(type(value) is str and 0 < len(value) <= 160 and value == value.strip(), _CODE + "_LABEL")
    return value


def _roster(value, keys):
    require(type(value) is list and 0 < len(value) <= _MAX_MEMBERS, _CODE + "_ROSTER")
    names = []
    for row in value:
        fields(row, ("history", "prior", *keys), _CODE + "_ROSTER")
        names.append((_name(row["history"]), _name(row["prior"])))
    require(len(set(names)) == len(names), _CODE + "_ROSTER")
    return names


def _same(left, right):
    return _reference(left) == _reference(right)


def _dual_inputs(read, refs):
    fields(refs, DUAL, _CODE + "_DUAL")
    request = _document(read(refs["request"]), "geolean-partitioned-dual-request/1",
                        ("profile", "candidate", "model", "law", "witness", "maximum_upper", "maximum_gap"))
    report = _document(read(refs["report"]), "geolean-partitioned-dual-report/1",
                       ("selected", "dual", "numerical_radius", "result"))
    require(request["profile"] == "partitioned-global-dual" and report["selected"] == request
            and all(_same(request[key], refs[key]) for key in ("candidate", "model", "law", "witness")),
            _CODE + "_DUAL")
    read(refs["candidate"], decode_document=False)
    model = _document(read(refs["model"]), "geolean-piecewise-quadratic-model/1", ("candidate", "domain", "cells"))
    law = _document(read(refs["law"]), "geolean-continuous-moment-class/1",
                    ("family", "model", "domain", "moment", "target"))
    witness = _document(read(refs["witness"]), "geolean-partitioned-dual-witness/1",
                        ("model", "law", "atoms", "feasible", "gap"))
    require(_same(model["candidate"], refs["candidate"]) and _same(law["model"], refs["model"])
            and law["family"] == "all_probability_laws_fixed_affine_moment" and law["domain"] == model["domain"]
            and _same(witness["model"], refs["model"]) and _same(witness["law"], refs["law"]),
            _CODE + "_DUAL")
    require(type(model["cells"]) is list and model["cells"] and type(witness["atoms"]) is list and witness["atoms"],
            _CODE + "_DUAL")
    cells = {}
    for cell in model["cells"]:
        fields(cell, ("original", "domain", "objective"), _CODE + "_DUAL")
        original = _reference(cell["original"])
        read(original, decode_document=False)
        require(original["sha256"] not in cells, _CODE + "_DUAL")
        cells[original["sha256"]] = original
    for atom in witness["atoms"]:
        fields(atom, ("original", "point", "weight", "cell", "value"), _CODE + "_DUAL")
        cell = _reference(atom["cell"])
        require(cells.get(cell["sha256"]) == cell, _CODE + "_DUAL")
        read(atom["original"], decode_document=False)
    projected = fields(report["result"], ("dual_upper", "feasible", "gap", "end_to_end_upper"), _CODE + "_DUAL")
    upper = rational(projected["dual_upper"], 256)
    radius = rational(report["numerical_radius"], 256)
    require(radius >= 0 and upper + radius == rational(projected["end_to_end_upper"], 256),
            _CODE + "_DUAL")
    return upper, radius


def _member(read, selection, output, adoption, target_ref):
    history, prior = selection["history"], selection["prior"]
    require(_same(selection["target"], target_ref), _CODE + "_TARGET")
    dual = selection["dual"]
    nominal, approximation = _dual_inputs(read, dual)
    require(nominal == rational(output["dual_upper"], 256), _CODE + "_DUAL")
    warrants = fields(selection["warrants"], CHANNELS, _CODE + "_WARRANT")
    budget = fields(output["budget"], CHANNELS, _CODE + "_WARRANT")
    execution = _reference(adoption["execution"])
    read(execution, decode_document=False)
    radii = {}
    for index, channel in enumerate(CHANNELS):
        original = _document(read(warrants[channel]), WARRANT, ("history", "prior", "target", "candidate",
                             "dual_request", "execution", "channel", "from_stage", "to_stage", "radius"))
        require((original["history"], original["prior"], original["channel"]) == (history, prior, channel)
                and type(original["from_stage"]) is int and type(original["to_stage"]) is int
                and (original["from_stage"], original["to_stage"]) == (index, index + 1)
                and _same(original["target"], target_ref) and _same(original["candidate"], dual["candidate"])
                and _same(original["dual_request"], dual["request"]) and _same(original["execution"], execution),
                _CODE + "_WARRANT", channel)
        radius = rational(original["radius"], 256)
        require(radius >= 0 and radius == rational(budget[channel], 256), _CODE + "_WARRANT_RADIUS", channel)
        radii[channel] = radius
    physical = nominal + sum(radii.values())
    require(radii["approximation"] == approximation and physical == rational(output["physical_upper"], 256),
            _CODE + "_MEMBER_BOUND")
    return physical


def prepare(adoption_raw, adopted_digest, original, *, unavailable=()):
    """Bind the registered target, full member roster, six warrants and conditional upper bound."""
    require(type(adoption_raw) is bytes and raw_digest(adoption_raw) == adopted_digest,
            _CODE + "_ADOPTION_PIN")
    blocked = frozenset(unavailable)
    require(adopted_digest not in blocked, _CODE + "_ADOPTION_PIN")
    adoption = _document(decode(adoption_raw, LIMITS), ADOPTION, ("target", "request", "report", "executions"))
    resolve = original_reader(original, blocked, prefix=_CODE)
    inventory = {}

    def read(reference, *, decode_document=True):
        ref = _reference(reference)
        raw = resolve(ref["sha256"], ref["bytes"])
        require(len(raw) == ref["bytes"], _CODE + "_REFERENCE", ref["sha256"])
        inventory[ref["sha256"]] = ref["bytes"]
        return decode(raw, LIMITS) if decode_document else raw

    target_ref = adoption["target"]
    target = _document(read(target_ref), TARGET, ("quantity", "support", "unit", "window"))
    for key in ("quantity", "support", "unit", "window"):
        _name(target[key])
    request = _document(read(adoption["request"]), REQUEST, ("target", "members", "maximum_upper"))
    report = _document(read(adoption["report"]), REPORT, ("selected", "outputs", "family_upper"))
    require(_same(request["target"], target_ref) and report["selected"] == request, _CODE + "_TARGET")
    names = _roster(request["members"], ("target", "dual", "warrants"))
    require(len({history for history, _ in names}) >= 2 and
            _roster(report["outputs"], ("budget", "dual_upper", "physical_upper")) == names and
            _roster(adoption["executions"], ("execution",)) == names, _CODE + "_ROSTER")
    upper = max(_member(read, selected, output, execution, target_ref) for selected, output, execution in
                zip(request["members"], report["outputs"], adoption["executions"], strict=True))
    require(upper == rational(report["family_upper"], 256) <= rational(request["maximum_upper"], 256),
            _CODE + "_FAMILY_BOUND")
    return {
        "format": FORMAT, "requested_handoff": TASK, "adoption_sha256": adopted_digest,
        "target": target, "original_target": target_ref, "original_request": adoption["request"],
        "original_report": adoption["report"], "member_executions": adoption["executions"],
        "reported_family_upper": format_q(upper), "required_upstream": list(UPSTREAM),
        "originals": {key: inventory[key] for key in sorted(inventory)},
        "formal_handoff_authenticated": False, "independent_physical_warrants_established": False,
    }
