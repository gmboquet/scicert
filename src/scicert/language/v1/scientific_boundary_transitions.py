"""Declare exact boundary transitions and expose pre-solve obligations."""

from .ast import export
from .exact_wire import format_rational, parse_rational
from .modules import _expression_path
from .scientific_boundary_characteristics import boundary_characteristic_contract
from .scientific_boundary_guards import opening_activity
from .scientific_schedule import ExactInterval, quantity_bounds, wire_bounds
from .scientific_support import elements, fields, label, need, time


_CAPABILITIES = {
    "trace": "validate",
    "scheduled": "split",
    "guarded": "locate",
    "jump": "account",
    "mixed": "solve_trace",
    "interface": "realize",
    "characteristics": "count_incoming",
}


def _jump_input(node, timing, state_port, ports, used):
    selection = _expression_path(node)
    source = ports.get(selection[0]) if selection is not None and len(selection) == 1 else None
    need(source is not None and source["role"] == "input" and source["unit"] is not None
         and source["term"]["fields"].get("value") is None and selection[0] not in used,
         "BOUNDARY_JUMP_SOURCE", "bind a distinct explicit quantity input to one jump contribution", node)
    need(source["unit"]["dimension"] == state_port["unit"]["dimension"], "UNIT",
         "a contribution needs the jumped state's extensive quantity dimension", node)
    support = source["support"]
    need(support["time"] == timing and support["frame"] == state_port["support"]["frame"]
         and support["space"] == state_port["support"]["space"], "BOUNDARY_JUMP_SOURCE_SUPPORT",
         "a jump source must use the exact jump point and state footprint", node)
    used.add(selection[0])
    return selection[0]


def _jump_exchanges(node, timing, changes, ports, used):
    result, contributions, seen = [], {}, set()
    for entry in elements(node):
        spec = fields(entry, {"id", "from", "to", "source", "amount"})
        name = label(spec["id"])
        left, right = (_expression_path(spec[key]) for key in ("from", "to"))
        need(name not in seen and left and right and len(left) == len(right) == 1 and left != right
             and all(path[0] in changes and changes[path[0]]["kind"] == "jump" for path in (left, right)),
             "BOUNDARY_JUMP_EXCHANGE", "select two distinct jumping states and a unique internal exchange", entry)
        donor, receiver = ports[left[0]], ports[right[0]]
        need(donor["unit"]["dimension"] == receiver["unit"]["dimension"]
             and donor["support"] == receiver["support"], "BOUNDARY_JUMP_EXCHANGE",
             "a shared impulse needs states of the same dimension on exactly the same support", entry)
        source = _jump_input(spec["source"], timing, donor, ports, used)
        magnitude = quantity_bounds(spec["amount"], donor["unit"]["dimension"], "BOUNDARY_JUMP_EXCHANGE")
        need(magnitude[0] >= 0, "BOUNDARY_JUMP_EXCHANGE",
             "the directed magnitude is nonnegative from donor to receiver", spec["amount"])
        record = {"id": name, "source_port": source, "from_state": left[0], "to_state": right[0],
                  "magnitude_si": wire_bounds(magnitude), "at": export(entry.span)}
        for path, coefficient in ((left, -1), (right, 1)):
            signed = tuple(sorted(coefficient * value for value in magnitude))
            contributions.setdefault(path[0], []).append(
                {"kind": "internal_exchange", "exchange": name, "source_port": source, "coefficient": coefficient,
                 "amount_si": wire_bounds(signed), "at": record["at"]})
        result.append(record)
        seen.add(name)
    return result, contributions


def _jump_sources(row, timing, port, ports, used, internal, change):
    if "terms" not in row:
        return {"status": "OPEN_JUMP_SOURCE_TERMS", "terms": internal}
    terms = list(internal)
    for entry in elements(row["terms"]):
        spec = fields(entry, {"source", "amount"})
        source = _jump_input(spec["source"], timing, port, ports, used)
        bounds = quantity_bounds(spec["amount"], port["unit"]["dimension"], "BOUNDARY_JUMP_SOURCE")
        direction = ("addition" if bounds[0] >= 0 else "removal" if bounds[1] <= 0 else "signed")
        terms.append({"kind": "external_impulse", "source_port": source, "amount_si": wire_bounds(bounds),
                      "direction": direction, "at": export(entry.span)})
    need(bool(terms), "BOUNDARY_JUMP_SOURCE", "declare at least one explicit source or internal contribution", row["terms"])
    amounts = [tuple(map(parse_rational, term["amount_si"])) for term in terms]
    low, high = sum(a for a, _ in amounts), sum(b for _, b in amounts)
    increment = tuple(map(parse_rational, change["increment_si"]))
    need(increment[0] <= low <= high <= increment[1], "BOUNDARY_JUMP_SOURCE_BALANCE",
         "the declared jump increment must enclose the sum of its source term bounds", row["terms"])
    before = tuple(map(parse_rational, change["before_si"]))
    after = tuple(map(parse_rational, change["after_si"]))
    possible = max(low, after[0] - before[1]), min(high, after[1] - before[0])
    need(possible[0] <= possible[1], "BOUNDARY_JUMP_SOURCE_BALANCE",
         "the signed source sum cannot connect the declared before and after inventories", row["after"])
    return {"status": "OPEN_JUMP_SOURCE_ORIGINALS", "sum_si": wire_bounds((low, high)),
            "compatible_increment_si": wire_bounds(possible), "terms": terms}


def _jump_states(node, opening, ports, timing, exchanges):
    changes, jump_rows, used = {}, {}, set()
    for raw in elements(node):
        lead = fields(raw, {"state", "kind"}, {"before", "after", "increment", "cause", "terms"})
        reference = _expression_path(lead["state"])
        need(reference is not None and len(reference) == 1 and reference[0] in opening and reference[0] not in changes,
             "BOUNDARY_JUMP_STATE", "select one initialized model state exactly once", lead["state"])
        state, = reference
        kind = label(lead["kind"])
        if kind == "carry":
            fields(raw, {"state", "kind"})
            changes[state] = {"state": state, "kind": "carry", "at": export(raw.span)}
            continue
        need(kind == "jump", "BOUNDARY_JUMP_STATE", "give carry or jump for this state", lead["kind"])
        row = fields(raw, {"state", "kind", "before", "after", "increment", "cause"}, {"terms"})
        dimension = ports[state]["unit"]["dimension"]
        before, after, increment = (quantity_bounds(row[key], dimension, "BOUNDARY_JUMP_STATE")
                                    for key in ("before", "after", "increment"))
        minimum, maximum = map(parse_rational, opening[state][1]["admissible_si"])
        for field, bounds in (("before", before), ("after", after)):
            need(minimum <= bounds[0] <= bounds[1] <= maximum, "BOUNDARY_JUMP_STATE",
                 f"the {field} state enclosure lies outside the admissible range for {state}", row[field])
        projected = before[0] + increment[0], before[1] + increment[1]
        need(max(projected[0], after[0]) <= min(projected[1], after[1]),
             "BOUNDARY_JUMP_BALANCE", f"the declared jump cannot reach the after-state of {state}", row["after"])
        exact = before[0] == before[1] and increment[0] == increment[1] and after[0] == after[1]
        changes[state] = {"state": state, "kind": "jump", "before_si": wire_bounds(before), "after_si": wire_bounds(after),
                          "increment_si": wire_bounds(increment), "cause": label(row["cause"]),
                          "bounds": "CONSISTENT_EXACT" if exact else "OPEN_JOINT_BOUNDS", "at": export(raw.span)}
        jump_rows[state] = row
    need(changes.keys() == opening.keys(), "BOUNDARY_JUMP_STATE",
         "a reset must declare carry or jump for every initialized state", node)
    need(bool(jump_rows), "BOUNDARY_JUMP_STATE", "a reset needs at least one changed state; use carry otherwise", node)
    pairs, contributions = ([], {}) if exchanges is None else _jump_exchanges(exchanges, timing, changes, ports, used)
    for state, row in jump_rows.items():
        changes[state]["sources"] = _jump_sources(row, timing, ports[state], ports, used, contributions.get(state, []),
                                                   changes[state])
    return list(changes.values()), pairs


def _declared(node, clock, opening, ports):
    span = ExactInterval.read(clock)
    declared = {}
    for entry in elements(node):
        check = fields(entry, {"time", "kind"}, {"states", "exchanges"})
        timing = time(check["time"])
        need(timing["kind"] == "point" and timing["clock"] == clock["clock"] and timing["epoch"] == clock["epoch"],
             "BOUNDARY_TRANSITION_TIME", "a disposition must select an exact point on the model clock", check["time"])
        instant = parse_rational(timing["seconds"][0])
        need(span.start < instant < span.end, "BOUNDARY_TRANSITION_TIME",
             "a two-sided disposition needs an interior model time", check["time"])
        need(instant not in declared, "BOUNDARY_SWITCH",
             "only one state disposition is allowed at a model instant", check["time"])
        kind = label(check["kind"])
        need(kind in {"carry", "jump"} and ("states" in check) == (kind == "jump")
             and (kind == "jump" or "exchanges" not in check),
             "BOUNDARY_TRANSITION", "declare a state carry or an explicit jump roster", check["kind"])
        decision = {"kind": kind, "status": "OPEN_JUMP_ACCOUNTING" if kind == "jump" else "OPEN_STATE_TRANSFER_METHOD",
                    "at": export(entry.span)}
        if kind == "jump":
            states, exchanges = _jump_states(check["states"], opening, ports, timing, check.get("exchanges"))
            decision["states"] = states
            if exchanges:
                decision["exchanges"] = exchanges
        declared[instant] = decision
    return declared


def transition_contract(node, clock, faces, opening, ports, parameters):
    """Retain the supported calendar along with any explicitly adopted state intention."""
    declared = _declared(node, clock, opening, ports) if node is not None else {}
    span = ExactInterval.read(clock)
    switches, guards = {}, []
    for face in faces:
        for condition in face["conditions"]:
            segments = condition["segments"]
            target = {"face": face["face"], "port": condition["port_name"]}
            for before, after in zip(segments, segments[1:]):
                instant = parse_rational(after["time"]["seconds"][0])
                change = {**target, "owner": "after" if ExactInterval.read(after["time"]).left else "before",
                          "before_at": before["at"], "after_at": after["at"]}
                before_activation = before.get("activation", "active")
                after_activation = after.get("activation", "active")
                if before_activation != after_activation:
                    change["activation"] = {"before": before_activation, "after": after_activation}
                switches.setdefault(instant, []).append(change)
            for segment in segments:
                event = segment.get("event")
                if event is not None:
                    trigger = event["trigger"]
                    status = "OPEN_STATE_THRESHOLD_EVIDENCE" if isinstance(trigger, dict) else "OPEN_EVENT_TIMING"
                    record = {**target, "trigger": trigger, "time": segment["time"],
                              "status": status, "at": segment["at"]}
                    if isinstance(trigger, dict):
                        segment_span = ExactInterval.read(segment["time"])
                        if span.left and segment_span.start == span.start:
                            activity = opening_activity(trigger, opening)
                            record["opening_activity"] = ("UNRESOLVED" if activity is None else
                                                          "ACTIVE" if activity else "INACTIVE")
                        else:
                            record["opening_activity"] = "OPEN_SEGMENT_START_STATE"
                    guards.append(record)
    parameter_changes = {}
    for name, contract in (parameters or {}).items():
        segments = contract.get("schedule", [])
        for before, after in zip(segments, segments[1:]):
            instant = parse_rational(after["time"]["seconds"][0])
            if span.start < instant < span.end:
                parameter_changes.setdefault(instant, []).append({
                    "parameter": name, "owner": "after" if ExactInterval.read(after["time"]).left else "before",
                    "before_at": before["at"], "after_at": after["at"],
                })
    calendar = []
    for instant in sorted(switches.keys() | declared.keys() | parameter_changes.keys()):
        changes = switches.get(instant, [])
        parameter = parameter_changes.get(instant, [])
        disposition = declared.get(instant)
        if disposition is None:
            disposition = {"kind": "open", "status": "OPEN_TRANSITION_DISPOSITION",
                           "at": (changes or parameter)[0]["after_at"]}
        calendar.append({"clock": clock["clock"], "epoch": clock["epoch"], "instant_s": format_rational(instant),
                         "boundary_changes": changes, "parameter_changes": parameter, "disposition": disposition})
    return {"calendar": calendar, "guarded_segments": guards}


def _method_options(node):
    if node is None:
        return {}
    options = fields(node, set(), _CAPABILITIES.keys())
    declared = {}
    for operation, value in options.items():
        selected = label(value)
        need(selected == _CAPABILITIES[operation], "BOUNDARY_METHOD_CAPABILITY",
             f"{operation} must explicitly select {_CAPABILITIES[operation]}", value)
        declared[operation] = {"strategy": selected, "at": export(value.span)}
    return declared


def _obligation(operation, reason, at, options, **scope):
    evidence = "OPEN_METHOD_EVIDENCE" if operation in options else "OPEN_METHOD_CAPABILITY"
    return {"reason": reason, "operation": operation, "required": _CAPABILITIES[operation],
            "method_status": evidence, "at": at, **scope}


def boundary_method_contract(model, rows, node, characteristics=None, guard_checks=None, normal_forms=None):
    """Lower an actionable preflight while leaving method realization open."""
    system = rows[model]
    solve = system.get("solve")
    members = solve["models"] if solve else [model]
    if normal_forms is not None:
        need(characteristics is not None, "BOUNDARY_NORMAL_FORM_SELECTION",
             "a normal form needs an exact method-owned face spectrum calendar", normal_forms)
    if node is None and characteristics is None and guard_checks is None and not any(
        "boundary_contract" in rows[name]["model"] for name in members
    ):
        return None
    options = _method_options(node)
    obligations = []
    for member in members:
        item = rows[member]
        boundary = item["model"].get("boundary_contract")
        scope = {"model": item["identity"]}
        at = item["origin"]["span"]
        if boundary is None:
            obligations.append(_obligation("trace", "OPEN_MODEL_BOUNDARY_CONTRACT", at, options, **scope))
            continue
        obligations.append(_obligation("trace", "OPEN_METHOD_BOUNDARY_TRACE", at, options, **scope))
        if boundary["corners"] != "MATCHED_EXACT":
            obligations.append(_obligation("trace", boundary["corners"], at, options, **scope))
        if "mixed_evaluation" in boundary:
            obligations.append(_obligation("mixed", boundary["mixed_evaluation"], at, options, **scope))
        if "interfaces" in boundary and solve is None:
            obligations.append(_obligation("interface", boundary["interfaces"], at, options, **scope))
        if characteristics is None:
            for face in boundary["faces"]:
                treatment = face.get("treatment")
                if treatment in {"characteristic_outflow", "characteristic_schedule"}:
                    reason = ("OPEN_CHARACTERISTIC_OUTFLOW" if treatment == "characteristic_outflow"
                              else "OPEN_CHARACTERISTIC_ACTIVATION")
                    obligations.append(_obligation("characteristics", reason, face["at"], options,
                                                   face=face["face"], **scope))
        for switch in boundary["transitions"]["calendar"]:
            disposition = switch["disposition"]
            transition = {"clock": switch["clock"], "epoch": switch["epoch"], "instant_s": switch["instant_s"]}
            reason = "OPEN_TRANSITION_DISPOSITION" if disposition["kind"] == "open" else "OPEN_SCHEDULED_CUT"
            obligations.append(_obligation("scheduled", reason, disposition["at"], options,
                                           transition=transition, disposition=disposition["status"], **scope))
            if disposition["kind"] == "jump":
                evidence = [{"state": change["state"], **change["sources"]}
                            for change in disposition["states"] if change["kind"] == "jump"]
                obligations.append(_obligation("jump", "OPEN_JUMP_ACCOUNTING", disposition["at"], options,
                                               transition=transition, source_evidence=evidence, **scope))
        for guard in boundary["transitions"]["guarded_segments"]:
            obligations.append(_obligation("guarded", guard["status"], guard["at"], options,
                                           trigger=guard["trigger"], time=guard["time"], **scope))
    if solve is not None:
        for interface in solve["interfaces"]:
            mapping = interface["map"]
            if mapping is not None and mapping["method"] == "opposed_cartesian_face":
                obligations.append(_obligation("interface", "OPEN_INTERFACE_REALIZATION", interface["at"], options,
                                               interface=interface["identity"], geometry=mapping["geometry"],
                                               opening=mapping["opening_status"]))
        for interface in solve.get("open_boundary_interfaces", ()):
            if interface["status"] == "OPEN_INTERFACE_BINDING":
                obligations.append(_obligation("interface", interface["status"], system["origin"]["span"], options,
                                               contract=interface["contract"]))
    result = {"status": "OPEN_BOUNDARY_METHOD", "declared": options, "obligations": obligations}
    if characteristics is not None:
        counted = boundary_characteristic_contract(characteristics, rows, members, normal_forms)
        for face in counted["faces"]:
            scope = {"model": face["model"], "face": face["face"]}
            for reason in (face["spectrum_evidence"], face["condition_rank"]):
                obligations.append(_obligation("characteristics", reason, face["at"], options, **scope))
            if "physical_mapping" in face:
                obligations.append(_obligation("characteristics", face["physical_mapping"], face["at"], options, **scope))
            if face.get("activation") == "FIXED_CLOCK_DECLARATION":
                obligations.append(_obligation("characteristics", "OPEN_CHARACTERISTIC_ACTIVATION", face["at"], options,
                                               **scope))
            for segment in face["segments"]:
                if segment["status"] == "OPEN_CHARACTERISTIC_SIGN":
                    obligations.append(_obligation("characteristics", segment["status"], segment["at"], options,
                                                   time=segment["time"], **scope))
        result["characteristics"] = counted
    if guard_checks is not None:
        from .scientific_boundary_guard_checks import lower_guard_checks

        result["guard_checks"] = lower_guard_checks(guard_checks, rows, members, options)
    return result
