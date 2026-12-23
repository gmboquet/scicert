"""Source-level count checks for a finite outward-normal characteristic spectrum."""

from dataclasses import dataclass

from .ast import Node, export
from .modules import _expression_path
from .scientific_boundary_normal_forms import DIAGONAL_TRANSPORT, SPEED_DIMENSION, lower_normal_forms, outward_diagonal_slab
from .scientific_schedule import ExactInterval, quantity_bounds, require_partition, segment_interval, wire_bounds
from .scientific_support import elements, fields, label, need


@dataclass(frozen=True)
class _SpectrumSegment:
    span: ExactInterval
    source: Node
    clock: dict
    modes: tuple[dict, ...]


def _faces(rows, participants):
    result = {}
    for member in participants:
        model = rows[member]["model"]
        boundary = model.get("boundary_contract")
        if boundary is None:
            continue
        ports = {port["name"]: port for port in model["ports"]}
        states = sum(port["role"] == "state" for port in ports.values())
        for face in boundary["faces"]:
            # A coupling output exports the resulting flux. It is not an
            # independent relation imposed on its source exterior trace.
            imposed = [condition for condition in face["conditions"]
                       if ports[condition["port_name"]]["role"] == "input"]
            result[member, face["face"]] = {"time": model["space_time"]["time"], "states": states,
                                            "imposed": imposed, "face": face}
    return result


def _declared_speeds(node, modes):
    result = {}
    for value in elements(node):
        component = fields(value, {"mode", "speed"})
        name = label(component["mode"])
        need(name in modes and name not in result, "BOUNDARY_CHARACTERISTIC_MODE",
             "bind each declared characteristic mode once per segment", component["mode"])
        source = component["speed"]
        result[name] = quantity_bounds(source, SPEED_DIMENSION, "BOUNDARY_CHARACTERISTIC_SPEED"), source
    need(result.keys() == modes, "BOUNDARY_CHARACTERISTIC_MODE",
         "a characteristic speed is required for every declared mode", node)
    return result


def _mode(name, bounds, at):
    lower, upper = bounds
    classification = "INCOMING" if upper < 0 else "OUTGOING" if lower > 0 else "OPEN_CHARACTERISTIC_SIGN"
    return {"mode": name, "speed_m_s": wire_bounds(bounds), "sign": classification,
            "strict_incoming_possible": lower < 0, "glancing_possible": lower <= 0 <= upper, "at": at}


def _spectrum(node, clock, span, modes, face, form):
    found = []
    for entry in elements(node):
        record = (fields(entry, {"interval", "speeds"}) if form is None
                  else fields(entry, {"interval"}, {"speeds"}))
        interval, support = segment_interval(record["interval"], clock, span, "BOUNDARY_CHARACTERISTIC_TIME")
        supplied = _declared_speeds(record["speeds"], modes) if "speeds" in record else {}
        if form is None:
            speeds = [_mode(name, bounds, export(source.span)) for name, (bounds, source) in supplied.items()]
        else:
            speeds = []
            for name, (bounds, origin) in outward_diagonal_slab(form, face, interval, record["interval"]).items():
                if supplied:
                    claimed, source = supplied[name]
                    need(claimed == bounds, "BOUNDARY_CHARACTERISTIC_DERIVED_SPEED",
                         f"the declared speed of {name} differs from its outward diagonal enclosure", source)
                speeds.append({**_mode(name, bounds, origin["at"]), "normal_form_operand": origin})
        found.append(_SpectrumSegment(interval, record["interval"], support, tuple(speeds)))
    return found


def _active_roster(face, segments):
    """Sweep each fixed port calendar against the method's ordered speed slabs."""
    imposed = [[] for _ in segments]
    for condition in face["imposed"]:
        calendar = [(ExactInterval.read(row["time"]), row.get("activation") != "inactive")
                    for row in condition["segments"]]
        cursor = 0
        for ports, segment in zip(imposed, segments, strict=True):
            while cursor < len(calendar) and not calendar[cursor][0].intersects(segment.span):
                cursor += 1
            need(cursor < len(calendar), "BOUNDARY_CHARACTERISTIC_ACTIVATION_CUT",
                 "a characteristic slab has no matching condition calendar", segment.source)
            active = calendar[cursor][1]
            while cursor + 1 < len(calendar) and calendar[cursor + 1][0].intersects(segment.span):
                cursor += 1
                need(calendar[cursor][1] == active, "BOUNDARY_CHARACTERISTIC_ACTIVATION_CUT",
                     f"a slab must cut at the activation of {condition['port_name']} and use its endpoint owner",
                     segment.source)
            if active:
                ports.append(condition["port"])
    return imposed


def boundary_characteristic_contract(node, rows, participants, normal_forms=None):
    """Check the necessary count without assuming certified modes or full rank."""
    expected = _faces(rows, participants)
    options = elements(node)
    need(bool(expected) and all(rows[member]["model"].get("boundary_contract") is not None for member in participants),
         "BOUNDARY_CHARACTERISTIC_SUPPORT", "the method requires rectangular boundary contracts on all its models", node)
    forms = {} if normal_forms is None else lower_normal_forms(normal_forms, rows, participants)
    result = []
    seen = set()
    for entry in options:
        record = fields(entry, {"model", "face", "basis", "modes", "segments"})
        model = _expression_path(record["model"])
        need(model is not None and len(model) == 1 and model[0] in participants,
             "BOUNDARY_CHARACTERISTIC_FACE", "select a model in the bound method system", record["model"])
        identity = model[0], label(record["face"])
        need(identity in expected and identity not in seen, "BOUNDARY_CHARACTERISTIC_FACE",
             "bind one declared exterior face only once", record["face"])
        seen.add(identity)
        face = expected[identity]
        modes = [label(mode) for mode in elements(record["modes"])]
        need(face["states"] > 0 and len(set(modes)) == len(modes) == face["states"],
             "BOUNDARY_CHARACTERISTIC_MODE", "declare one distinct normal mode per model state", record["modes"])
        form = forms.get(identity[0])
        basis = label(record["basis"])
        need((basis == DIAGONAL_TRANSPORT) == (form is not None), "BOUNDARY_NORMAL_FORM_SELECTION",
             "use the registered diagonal on each of its model's faces and only on those faces", record["basis"])
        if form is not None:
            need(set(modes) == set(form["states"]), "BOUNDARY_NORMAL_FORM_STATE",
                 "derived modes must name exactly the registered diagonal states", record["modes"])
        clock = face["time"]
        span = ExactInterval.read(clock)
        segments = _spectrum(record["segments"], clock, span, set(modes), face["face"], form)
        require_partition(segments, span, f"{identity[0]}.{identity[1]}", record["segments"], "BOUNDARY_CHARACTERISTIC")
        counts = []
        potential = [condition["port"] for condition in face["imposed"]]
        scheduled = face["face"].get("treatment") == "characteristic_schedule"
        rosters = _active_roster(face, segments) if scheduled else [potential] * len(segments)
        for segment, roster in zip(segments, rosters, strict=True):
            imposed = len(roster)
            definite = sum(mode["sign"] == "INCOMING" for mode in segment.modes)
            possible = sum(mode["strict_incoming_possible"] for mode in segment.modes)
            decided = all(mode["sign"] != "OPEN_CHARACTERISTIC_SIGN" for mode in segment.modes)
            if decided:
                need(definite == imposed, "BOUNDARY_CHARACTERISTIC_COUNT",
                     f"face {identity[1]} has {imposed} imposed scalar relations for {definite} incoming modes",
                     segment.source)
            row = {"time": segment.clock, "modes": list(segment.modes), "strict_incoming_count": [definite, possible],
                   "imposed_count": imposed, "status": "COUNT_MATCHED" if decided else "OPEN_CHARACTERISTIC_SIGN",
                   "at": export(segment.source.span)}
            if scheduled:
                row["imposed_ports"] = roster
                row["inactive_ports"] = [port for port in potential if port not in roster]
            counts.append(row)
        scope = ({"activation": "FIXED_CLOCK_DECLARATION", "potential_imposed_ports": potential} if scheduled
                 else {"imposed_ports": potential})
        if form is not None:
            scope.update(spectrum_derivation="EXACT_DECLARED_DIAGONAL_NORMAL_FORM", physical_mapping=form["physical_mapping"])
        result.append({"model": rows[identity[0]]["identity"], "face": identity[1], "basis": basis,
                       "outward_axis": face["face"]["outward_cartesian_axis"],
                       "outward_sign": face["face"]["outward_cartesian_sign"], **scope,
                       "segments": counts, "spectrum_evidence": "OPEN_CHARACTERISTIC_EVIDENCE",
                       "condition_rank": "OPEN_BOUNDARY_RELATION_RANK", "at": export(entry.span)})
    missing = sorted(expected.keys() - seen)
    need(not missing, "BOUNDARY_CHARACTERISTIC_UNCOVERED",
         "no characteristic schedule for " + ", ".join(f"{model}.{face}" for model, face in missing), node)
    contract = {"status": "OPEN_CHARACTERISTIC_METHOD", "faces": result}
    if forms:
        contract["normal_forms"] = list(forms.values())
    return contract
