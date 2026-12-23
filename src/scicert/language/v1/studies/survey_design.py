"""Source-defined measurement supports, feasible survey designs and abstention."""
from dataclasses import replace
from fractions import Fraction as Q

from scicert.core.codec import raw_digest
from ..checker import check
from ..physical_source import _record, _text
from ..runtime import RecordValue, _execute_checked
from . import _source
from .balance import require
from .equations import SCALAR, TIME
from .experiment import count, fields
from .inverse import LIMITS, exact, number
from .portable import valid_path
from .survey_choice import initial

PROFILE = "survey-design/v1"
SCOPED = {"function", "record", "let", "enum"}


def _label(node):
    value = _text(node)
    require(value and len(value) <= 200 and value.strip() == value, "Supply a specific nonempty label", node)
    return value


def _laws(module, node, asset):
    declarations = tuple(n for n in module.declarations if n.kind != "scientific")
    bindings = []
    if node.kind == "string":
        require(_text(node) == "local", "Use local equations or pinned pure definitions", node)
    else:
        spec = fields(node, "source sha256 definitions")
        filename = _label(spec["source"])
        pin = _label(spec["sha256"])
        require(valid_path(filename) and "/" not in filename and filename.endswith(".sci")
                and len(pin) == 71 and pin.startswith("sha256:"), "Require local source and digest", node)
        raw = asset(filename, node)
        require(raw_digest(raw) == pin, "Observation model source changed", node)
        library = _source(raw)
        selected = spec["definitions"]
        require(selected.kind == "array" and 1 <= len(selected["items"]) <= 24, "Choose only needed definitions", node)
        names = [_label(item) for item in selected["items"]]
        linked = tuple(n for n in library.declarations if n.get("name") in names)
        require(len(names) == len(linked) and set(names) == {n["name"] for n in linked},
                "Missing or repeated source definitions", node)
        declarations = linked + declarations
        bindings = [dict(source=filename, sha256=pin, name=n["name"], line=n.span.line) for n in linked]
    require(all(n.kind in SCOPED and (n.kind != "function" or n["effects"] == ("pure",))
                for n in declarations), "Only pure prediction definitions may enter survey design", node)
    checked = check(replace(module, declarations=declarations))
    return checked, bindings


def _reading(checked, world, location, level, node):
    result = _execute_checked(checked, {}, "response", LIMITS,
                              dict(world=world, location=Q(location), level=Q(level)))
    value = result.value
    require(type(value) is RecordValue and value.name == "Reading" and value.fields.keys() == {"low", "high"},
            "Return a Reading with low and high endpoints", node)
    a, b = value.fields["low"], value.fields["high"]
    require(type(a) is Q and type(b) is Q and a <= b,
            "Use ordered rational bounds in the declared readout unit", node)
    return [a, b], result.steps


def plan(module, asset):
    declarations = [n for n in module.declarations if n.kind == "scientific"]
    require(len(declarations) == 1, "Declare one survey design study")
    study = declarations[0]
    spec = fields(study, "assurance use basis worlds readout_unit cost_unit budget exposure_limit "
                         "start deadline clearance placements outcomes")
    require(_text(spec["assurance"]) == PROFILE, "Wrong survey profile", study)
    worlds = {name: _label(value) for name, value in _record(spec["worlds"]).items()}
    candidates = _record(spec["placements"])
    require(2 <= len(worlds) <= 16 and 1 <= len(candidates) <= 32,
            "Give 2–16 explanations and 1–32 possible placements", study)
    use, unit, currency, file = (_label(spec[key]) for key in ("use", "readout_unit", "cost_unit", "outcomes"))
    require(valid_path(file) and file.endswith(".csv") and "/" not in file, "Name a separate results CSV", study)
    budget, limit = (number(spec[k], SCALAR) for k in ("budget", "exposure_limit"))
    start, deadline = (number(spec[k], TIME) for k in ("start", "deadline"))
    require(min(budget, limit) >= 0 and start <= deadline, "Invalid resources or survey window", study)
    checked, bindings = _laws(module, spec["basis"], asset)
    margin = spec["clearance"]
    if margin.kind == "name":
        clearance = _execute_checked(checked, {}, margin["name"], LIMITS).value
    else:
        clearance = number(margin, SCALAR)
    require(type(clearance) is Q and clearance >= 0, "Use a nonnegative rational clearance", margin)
    placements, work = {}, 0
    for key, item in candidates.items():
        row = fields(item, "place location level ready duration expires access safety exposure cost lineage")
        place, group, access, safety = (_label(row[k]) for k in ("place", "lineage", "access", "safety"))
        require(access in {"available", "unknown", "unavailable", "prohibited"} and
                safety in {"cleared", "unsafe", "unknown"}, "Explicit access and safety status required", item)
        ready, duration, expires = (number(row[k], TIME) for k in ("ready", "duration", "expires"))
        charge, exposure = (number(row[k], SCALAR) for k in ("cost", "exposure"))
        require(ready <= expires and duration > 0 and min(exposure, charge) >= 0,
                "Invalid placement time, cost or exposure", item)
        location, level = (count(row[k], 0, 9999) for k in ("location", "level"))
        readings = {}
        for world in worlds:
            readings[world], steps = _reading(checked, world, location, level, item)
            work += steps
            require(work <= 400000, "Reduce the survey model work", item)
        placements[key] = dict(place=place, location=location, level=level, ready_s=ready, duration_s=duration,
                               expires_s=expires, access=access, safety=safety, cost=charge, exposure=exposure,
                               lineage=group, readings=readings, line=item.span.line)
    return dict(use=use, worlds=worlds, placements=placements, clearance=clearance, start_s=start,
                deadline_s=deadline, budget=budget, exposure_limit=limit, readout_unit=unit, cost_unit=currency,
                outcomes=file, bindings=bindings, prediction_steps=work)


def issue(design):
    state = initial(design)
    return exact(dict(profile=PROFILE, status=state["status"], issuance="prediction_only", use=design["use"],
                      design=design, choice=state, field_action_authorized=False,
                      scope="Conditional distinction on receipt of a valid observation. "
                            "No probability, permission, field effectiveness or authority is inferred."))


def describe(result):
    state = result["choice"]
    lines = [result["use"], f'  {state["reason"]}  surviving explanations {", ".join(state["active"]) or "none"}']
    for name, option in state["options"].items():
        block = ", ".join(option["blocked"])
        line = result["design"]["placements"][name]["line"]
        note = block or f'{option["guaranteed_pair_exclusions"]} separated pairs'
        lines.append(f'  {name}  line {line}  {note}')
    return lines + ["  " + ("Tied choices " + ", ".join(state["tied"]) if state["tied"] else "Abstain"),
                    "  Field action is not authorized."]
