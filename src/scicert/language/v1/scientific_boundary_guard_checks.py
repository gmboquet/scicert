"""Declared scalar guard diagnostics on a pinned pre-switch ODE enclosure."""

from scicert.campaign.scientific_provenance import Source, is_pin
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require
from scicert.numerics import nonlinear_coupling as ode
from scicert.numerics.threshold_time import REQUEST, verify_threshold_time

from .ast import export
from .compiler import digest, validate_compilation
from .scientific_support import elements, fields, label, need, time


_BASIS = "scicert-scientific-before-switch-ode-basis/1"
_DIAGNOSTIC = "scicert-scientific-boundary-guard-diagnostic/1"
_MATERIALS = ("model_original", "trajectory_request", "trajectory", "before_switch_basis")
_MAX_CHECKS = 16


def clock_datum(clock):
    """Bind the exact physical origin and clock of an SI-second ODE."""
    return raw_digest(canonical({"format": "scicert-scientific-clock-datum/1", "clock": clock["clock"],
                                 "epoch": clock["epoch"], "time_unit": "s"}))


def lower_guard_checks(node, rows, members, declared):
    """Select exact scalar guard segments of the registered method."""
    entries = elements(node)
    need("guarded" in declared and 1 <= len(entries) <= _MAX_CHECKS, "BOUNDARY_GUARD_DIAGNOSTIC",
         "declare the locate strategy and one to sixteen selected guard checks", node)
    selected = set()
    checks = []
    for entry in entries:
        spec = fields(entry, {"model", "face", "port", "interval", *_MATERIALS})
        member, face, port = (label(spec[key]) for key in ("model", "face", "port"))
        need(member in members, "BOUNDARY_GUARD_DIAGNOSTIC_SUBJECT",
             "select a model of the assurance system", spec["model"])
        item = rows[member]
        model = item["model"]
        boundary = model.get("boundary_contract", {})
        clock = time(spec["interval"])
        match = [(condition, segment) for row in boundary.get("faces", []) if row["face"] == face
                 for condition in row["conditions"] if condition["port_name"] == port
                 for segment in condition["segments"] if segment["time"] == clock and "event" in segment]
        need(len(match) == 1 and isinstance(match[0][1]["event"]["trigger"], dict),
             "BOUNDARY_GUARD_DIAGNOSTIC_SUBJECT", "select one exact first-attainment state guard segment", entry)
        condition, segment = match[0]
        event = segment["event"]
        need(event["when_false"].get("status") != "INFEASIBLE_MIXED_RELATION",
             "BOUNDARY_GUARD_DIAGNOSTIC_BEFORE_ARM", "the before-switch arm is infeasible", entry)
        trigger = event["trigger"]
        state = trigger["state"]
        model_clock = model["space_time"]["time"]
        need(trigger["state_support"]["space"]["kind"] == "scalar", "BOUNDARY_GUARD_DIAGNOSTIC_SPACE",
             "a lumped ODE cannot stand for a located state point or distributed boundary trace", entry)
        need(clock["endpoints"] == "closed" and clock["seconds"][0] == model_clock["seconds"][0],
             "BOUNDARY_GUARD_DIAGNOSTIC_TIME",
             "the checked IVP requires a closed guard window beginning at the model's declared opening", spec["interval"])
        key = item["identity"], face, port, tuple(clock["seconds"])
        need(key not in selected, "BOUNDARY_GUARD_DIAGNOSTIC_SUBJECT", "select each guard segment once", entry)
        selected.add(key)
        materials = {key: label(spec[key]) for key in _MATERIALS}
        need(all(map(is_pin, materials.values())) and len(set(materials.values())) == len(_MATERIALS),
             "BOUNDARY_GUARD_DIAGNOSTIC_ORIGINAL", "pin four distinct authored diagnostic originals", entry)
        state_port = next(row["contract_identity"] for row in model["ports"] if row["name"] == state)
        opening = boundary["opening"][state]
        basis = {"format": _BASIS, "scope": "declared_pre_switch_lumped_ode",
                 "graph_model": item["identity"], "face": face, "boundary_port": condition["port"],
                 "source_before_arm": digest({"kind": condition["kind"],
                                              "condition": {k: v for k, v in event["when_false"].items() if k != "at"}}),
                 "state": state, "state_port": state_port, "state_support": trigger["state_support"],
                 "clock": clock, "time_datum": clock_datum(clock), "time_unit": "s",
                 "initial_si": opening["value_si"], "admissible_si": opening["admissible_si"],
                 "unit": trigger["dimension"], "direction": trigger["direction"],
                 "threshold_si": trigger["threshold_si"], "maximum_time_width_s": trigger["maximum_time_width_s"],
                 "ode_originals": {key: materials[key] for key in _MATERIALS if key != "before_switch_basis"}}
        checks.append({"identity": digest({"basis": basis, "before_switch_basis": materials["before_switch_basis"]}),
                       "status": "OPEN_GUARD_DIAGNOSTIC_ORIGINALS", "basis": basis,
                       "originals": materials, "at": export(entry.span)})
    return checks


def _checked(check, attachments):
    original = check["originals"]
    ode_model, trajectory_request, trajectory, declaration = (attachments[original[key]] for key in _MATERIALS)
    basis = check["basis"]
    require(declaration == canonical(basis), "SCI_RSI_BOUNDARY_GUARD_BEFORE_SWITCH")
    model = decode(ode_model, ode.LIMITS)
    require(type(model) is dict and model.get("time_unit") == basis["time_unit"]
            and model.get("time_datum") == basis["time_datum"], "SCI_RSI_BOUNDARY_GUARD_CLOCK")
    names, _, _, _ = ode._model(model)
    state = basis["state"]
    require(state in names, "SCI_RSI_BOUNDARY_GUARD_STATE")
    coordinate = model["states"][names.index(state)]
    require(coordinate["unit"] == basis["unit"] and coordinate["domain"] == basis["admissible_si"],
            "SCI_RSI_BOUNDARY_GUARD_COORDINATE")
    request = decode(trajectory_request, ode.LIMITS)
    require(type(request) is dict and request.get("horizon") == basis["clock"]["seconds"],
            "SCI_RSI_BOUNDARY_GUARD_HORIZON")
    require(type(request.get("initial_intervals")) is dict and request["initial_intervals"].get(state) == basis["initial_si"],
            "SCI_RSI_BOUNDARY_GUARD_OPENING")
    query = canonical({"format": REQUEST, "model": original["model_original"],
                       "trajectory_request": original["trajectory_request"], "state": state, "unit": basis["unit"],
                       "direction": basis["direction"], "threshold": basis["threshold_si"],
                       "maximum_time_width": basis["maximum_time_width_s"]})
    outcome = verify_threshold_time(ode_model, trajectory, trajectory_request=trajectory_request,
                                    request=query, expected_request_digest=raw_digest(query))
    return _receipt({**check, "status": "CHECKED_CONDITIONAL_ODE_DIAGNOSTIC", "first_attainment": outcome})


def _receipt(value):
    return {**value, "receipt_sha256": raw_digest(canonical(value))}


def execute_guard_diagnostics(source, artifact, *, attachments=None, dependencies=()):
    """Reverify the diagnostic only, with no graph execution or causal authority."""
    compiled = validate_compilation(source, artifact, dependencies)
    graph = compiled["scientific"]
    rows = {row["identity"]: row for row in graph["nodes"]}
    study = rows[graph["study"]]
    prediction, = (edge["producer"] for edge in study["reference_sites"] if edge["field"] == "prediction")
    method = rows[rows[prediction]["experiment"]["method"]]
    checks = method["method"].get("boundary_admissibility", {}).get("guard_checks", [])
    require(bool(checks), "SCI_RSI_BOUNDARY_GUARD_NOT_DECLARED")
    report = {"format": _DIAGNOSTIC, "compilation": compiled["identity"], "method": method["identity"],
              "prediction": prediction, "causal_subject_binding": "OPEN",
              "pre_switch_physics": "OPEN", "independent_replay": "OPEN", "method_applicability": "OPEN",
              "dynamic_carry_established": False, "execution_authorized": False}
    if attachments is None:
        return _receipt({**report, "status": "OPEN_GUARD_DIAGNOSTIC_ORIGINALS", "checks": checks})
    expected = {pin for check in checks for pin in check["originals"].values()}
    graph_lineage = frozenset().union(*(Source.from_wire(row["source_contract"]).lineage
                                       for row in graph["nodes"] if "source_contract" in row))
    require(expected.isdisjoint(graph_lineage), "SCI_RSI_BOUNDARY_GUARD_DATASET_SCOPE")
    require(type(attachments) is dict and attachments.keys() == expected, "SCI_RSI_BOUNDARY_GUARD_ORIGINAL_ROSTER")
    require(all(type(raw) is bytes and len(raw) <= ode.LIMITS.bytes and raw_digest(raw) == pin
                for pin, raw in attachments.items()), "SCI_RSI_BOUNDARY_GUARD_ORIGINAL")
    require(all(canonical(decode(raw, ode.LIMITS), ode.LIMITS) == raw for raw in attachments.values()),
            "SCI_RSI_BOUNDARY_GUARD_ORIGINAL_CANONICAL")
    return _receipt({**report, "status": "CHECKED_CONDITIONAL_ODE_DIAGNOSTICS",
                     "checks": [_checked(check, attachments) for check in checks]})
