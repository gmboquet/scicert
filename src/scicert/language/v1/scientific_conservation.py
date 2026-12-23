"""Assemble typed extensive balances on fixed control volumes."""

from fractions import Fraction

from .ast import export
from .compiler import digest
from .exact_wire import parse_rational
from .modules import _expression_path
from .scientific_model_assumptions import assumed_range, bind_assumptions, check_range_compatibility, lower_closure_validity
from .scientific_schedule import ExactInterval, quantity_bounds, same_interval_clock, wire_bounds
from .scientific_support import elements, fields, label, need
from .types import unit_info


_INVENTORIES = {"volume": "m^3", "mass": "kg", "species": "mol", "momentum": "kg*m/s", "energy": "J"}
_TIME = unit_info("s")[0]


def _port(node, ports, roles):
    selection = _expression_path(node)
    value = ports.get(selection[0]) if selection and len(selection) == 1 else None
    need(value is not None and value["role"] in roles and value["unit"] is not None,
         "CONSERVATION_PORT", "select a typed local inventory or rate port", node)
    return value


def _rate_unit(port, dimension, node):
    need(port["unit"]["dimension"] == dimension, "CONSERVATION_RATE_UNIT",
         "a balance rate needs the extensive inventory unit divided by time", node)


def _same_volume(port, scope, node):
    support = port["support"]
    clock = support["time"]
    need(all(support[key] == scope[key] for key in ("frame", "space"))
         and same_interval_clock(clock, scope["time"]) and ExactInterval.read(clock).covers(ExactInterval.read(scope["time"])),
         "CONSERVATION_SUPPORT", "the operand must cover the same fixed control volume and physical time", node)


def _integrate_rate_rows(rows, interval):
    lower = upper = Fraction(0)
    for row in rows:
        support = ExactInterval.read(row["time"])
        duration = min(interval.end, support.end) - max(interval.start, support.start)
        if duration > 0:
            lo, hi = map(parse_rational, row["value_si"])
            lower += duration * lo
            upper += duration * hi
    return wire_bounds((lower, upper))


def _opening_inventory(spec, scope, ports, boundary):
    quantity = label(spec["quantity"])
    need(quantity in _INVENTORIES, "CONSERVATION_QUANTITY", "select volume, mass, species, momentum or energy", spec["quantity"])
    selected = spec.keys() & {"species", "component"}
    expected = {"species"} if quantity == "species" else {"component"} if quantity == "momentum" else set()
    need(selected == expected, "CONSERVATION_QUANTITY",
         "identify the transported species or the momentum component where appropriate", spec["quantity"])
    name = _port(spec["storage"], ports, {"state"})
    _same_volume(name, scope, spec["storage"])
    dimension = list(unit_info(_INVENTORIES[quantity])[0])
    need(name["unit"]["dimension"] == dimension, "CONSERVATION_STORAGE_UNIT",
         "the state must be an extensive amount on the whole control volume", spec["storage"])
    meaning = {"kind": quantity}
    if quantity == "species":
        meaning["species"] = label(spec["species"])
    if quantity == "momentum":
        native = label(spec["component"])
        axis = next((axis for axis in scope["frame"]["axes"] if axis["id"] == native), None)
        need(axis is not None, "CONSERVATION_QUANTITY", "select a signed physical momentum axis", spec["component"])
        meaning["component"] = {"cartesian_axis": axis["basis"], "sign": axis["sign"], "datum": scope["frame"]["datum"]}
    opening = boundary["opening"][name["name"]]
    if quantity in {"volume", "mass", "species"}:
        need(parse_rational(opening["admissible_si"][0]) >= 0, "CONSERVATION_STORAGE_RANGE",
             "volume, mass and species amount need a nonnegative admissible state range", spec["storage"])
    return name, dimension, meaning, opening


def _operator_term(value):
    """Keep the typed operation while source offsets stay on the enclosing use."""
    if isinstance(value, list):
        return [_operator_term(item) for item in value]
    if isinstance(value, dict):
        # Only typed syntax nodes own a diagnostic span. Never discard an
        # author field or the literal contents of a field named 'span'.
        node = isinstance(value.get("kind"), str) and isinstance(value.get("fields"), dict)
        return {k: _operator_term(v) for k, v in value.items() if k != "span" or not node}
    return value


def _operator_validity(term, node, port, law, registered):
    operand = _operator_term(port["term"]["fields"]["value"])
    operator = digest({"port": port["contract_identity"], "expression": operand,
                       "binding": port.get("component_use", {}).get("identity")})
    if node is not None:
        return lower_closure_validity(node, term, operator, port["support"], law["storage"],
                                      law["storage_unit"]["dimension"], law["opening"], law["support"],
                                      registered, law["assumptions"])
    body = {"operator": operator, "operator_support": port["support"], "inventory": law["storage"],
            "inventory_si": None, "support": law["support"], "assumptions": law["assumptions"],
            "time_coverage": "OPEN_CLOSURE_TIME_COVERAGE", "inventory_coverage": "OPEN_CLOSURE_INVENTORY_COVERAGE",
            "status": "OPEN_CONSTITUTIVE_VALIDITY_DECLARATION", "at": export(term.span)}
    return {**body, "identity": digest(body)}


def _outward_rates(node, boundary, ports, law, interval, registered):
    faces = {face["face"]: face for face in boundary["faces"]}
    seen = set()
    result = []
    for term in elements(node):
        spec = fields(term, {"face", "outward"}, {"validity"})
        face = label(spec["face"])
        need(face in faces and face not in seen, "CONSERVATION_FACE", "cover each registered face exactly once", spec["face"])
        seen.add(face)
        source = spec["outward"]
        record = {"kind": "outward_face", "face": face, "coefficient": -1, "at": export(term.span)}
        if source.kind == "string":
            need("validity" not in spec and label(source) == "open", "CONSERVATION_FACE",
                 "give an explicit open flux without attributing an unselected closure", source)
            result.append({**record, "status": "OPEN_CONSERVATION_FACE_TRACE"})
            continue
        port = _port(source, ports, {"input", "output"})
        condition = next((part for part in faces[face]["conditions"] if part["port_name"] == port["name"]), None)
        need(condition is not None and condition["kind"] in {"flux", "interface"}, "CONSERVATION_FACE_PORT",
             "the selected port must be an outward flux or interface on this exact face", source)
        _rate_unit(port, law["rate_dimension"], source)
        record.update(port=port["contract_identity"], port_name=port["name"], flux_kind=condition["kind"])
        authored = condition["kind"] == "interface" and port["role"] == "output"
        need("validity" not in spec or authored, "CONSERVATION_CLOSURE",
             "outward validity belongs to a selected authored interface flux", term)
        if authored:
            validity = _operator_validity(term, spec.get("validity"), port, law, registered)
            record.update(operator=validity["operator"], validity=validity)
        if condition["kind"] == "interface":
            result.append({**record, "status": "OPEN_CONSERVATION_SHARED_FLUX"})
        elif any("event" in part or part.get("activation") == "inactive" for part in condition["segments"]):
            result.append({**record, "status": "OPEN_CONSERVATION_FACE_ACTIVATION"})
        else:
            calendar = [{"time": part["time"], "value_si": part["value_si"]} for part in condition["segments"]]
            result.append({**record, "status": "SOURCE_PRESCRIBED_OUTWARD_RATE", "rate_calendar": calendar,
                           "integral_si": _integrate_rate_rows(calendar, interval)})
    need(seen == faces.keys(), "CONSERVATION_FACE_UNCOVERED",
         "every exterior face needs its outward rate or an explicit open trace", node)
    return result


def _local_rates(node, kind, coefficient, ports, parameters, law, interval, used, registered):
    result = []
    scope = law["support"]
    for term in elements(node):
        spec = fields(term, {"port"}, {"validity"})
        selected = _port(spec["port"], ports, {"input", "output", "parameter"})
        identity = selected["contract_identity"]
        need(identity not in used, "CONSERVATION_RATE_DUPLICATE",
             "an external rate may enter the same inventory once", spec["port"])
        used.add(identity)
        _rate_unit(selected, law["rate_dimension"], spec["port"])
        _same_volume(selected, scope, spec["port"])
        row = {"kind": kind, "coefficient": coefficient, "port": identity, "port_name": selected["name"],
               "required_magnitude": "nonnegative", "at": export(term.span)}
        role = selected["role"]
        if role == "output":
            operand = selected["term"]["fields"].get("value")
            need(operand is not None and "validity" in spec, "CONSERVATION_CLOSURE",
                 "an authored rate needs a defining expression and its inventory validity range", term)
            validity = _operator_validity(term, spec["validity"], selected, law, registered)
            row.update(status="OPEN_CONSERVATION_CLOSURE", operator=validity["operator"], validity=validity)
        else:
            need("validity" not in spec, "CONSERVATION_CLOSURE",
                 "only an authored rate operator declares a closure validity range", term)
            parameter = parameters.get(selected["name"], {})
            if parameter.get("value_status") == "SOURCE_LITERAL_IN_RANGE":
                magnitude = tuple(map(parse_rational, parameter["value_si"]))
                need(magnitude[0] >= 0, "CONSERVATION_EXTERNAL_MAGNITUDE",
                     "external source and loss magnitudes must be nonnegative", spec["port"])
                calendar = [{"time": scope["time"], "value_si": parameter["value_si"]}]
                row.update(status="SOURCE_PRESCRIBED_EXTERNAL_RATE", rate_calendar=calendar,
                           integral_si=_integrate_rate_rows(calendar, interval))
            elif parameter.get("value_status") == "SOURCE_SCHEDULE_IN_RANGE":
                schedule = parameter["schedule"]
                need(all(parse_rational(part["value_si"][0]) >= 0 for part in schedule if
                         ExactInterval.read(part["time"]).intersects(interval)), "CONSERVATION_EXTERNAL_MAGNITUDE",
                     "external source and loss magnitudes must be nonnegative throughout the modeled interval", spec["port"])
                calendar = [{"time": part["time"], "value_si": part["value_si"]} for part in schedule]
                row.update(status="SOURCE_PRESCRIBED_EXTERNAL_RATE", rate_calendar=calendar,
                           integral_si=_integrate_rate_rows(calendar, interval))
            else:
                row.update(status="OPEN_CONSERVATION_EXTERNAL_RATE")
        result.append(row)
    return result


def _shared_magnitude(magnitude, exchange, state_sources, node):
    """Intersect necessary same-magnitude bounds from both signed incidences."""
    for increment, terms in state_sources:
        own = next(term for term in terms if term.get("exchange") == exchange)
        others = [tuple(map(parse_rational, term["amount_si"])) for term in terms if term is not own]
        other_low = sum(lo for lo, _ in others)
        other_high = sum(hi for _, hi in others)
        low, high = increment
        compatible = (low - other_high, high - other_low) if own["coefficient"] == 1 else (
            other_low - high, other_high - low)
        magnitude = _band_meet(magnitude, compatible, node, "CONSERVATION_INTERNAL_IMPULSE_INCOMPATIBLE",
                               "the two inventories cannot use one common directed impulse magnitude")
    return magnitude


def _shared_impulses(boundary, laws, ports, node):
    by_state = {law["storage_name"]: law for law in laws}
    normal = {}
    for cut in boundary["transitions"]["calendar"]:
        instant = cut["instant_s"]
        for exchange in cut["disposition"].get("exchanges", []):
            source, target = exchange["from_state"], exchange["to_state"]
            donor, receiver = by_state.get(source), by_state.get(target)
            if donor is None and receiver is None:
                continue
            material = ports[exchange["source_port"]]
            record = {"id": exchange["id"], "source": material["contract_identity"], "time": material["support"]["time"],
                      "magnitude_si": exchange["magnitude_si"], "at": exchange["at"]}
            if donor is None or receiver is None:
                record["status"] = "OPEN_CONSERVATION_INTERNAL_ROSTER"
            else:
                need(donor["quantity"] == receiver["quantity"], "CONSERVATION_INTERNAL_QUANTITY",
                     "a directed internal impulse needs the same conserved quantity on both sides", node)
                states = {state["state"]: state["sources"] for state in cut["disposition"]["states"]
                          if state["kind"] == "jump"}
                evidence = [states[name] for name in (source, target)]
                magnitude = tuple(map(parse_rational, exchange["magnitude_si"]))
                source_bands = [(tuple(map(parse_rational, side["compatible_increment_si"])), side["terms"])
                                for side in evidence if "compatible_increment_si" in side]
                compatible = _shared_magnitude(magnitude, exchange["id"], source_bands, node)
                record.update(status="CANCELS_GIVEN_ONE_SHARED_IMPULSE", coefficient_sum=0,
                              compatible_magnitude_si=wire_bounds(compatible),
                              joint_evidence="OPEN_CONSERVATION_INTERNAL_IMPULSE_EVIDENCE",
                              contributions=[{"storage": donor["storage"], "coefficient": -1},
                                             {"storage": receiver["storage"], "coefficient": 1}])
            normal[instant, exchange["id"]] = {**record, "identity": digest(record)}
    return normal


def _inventory_cuts(boundary, storage, ports, exchanges):
    result = []
    for cut in boundary["transitions"]["calendar"]:
        disposition = cut["disposition"]
        time = cut["instant_s"]
        row = {"instant_s": time, "clock": cut["clock"], "epoch": cut["epoch"], "at": disposition["at"]}
        if disposition["kind"] == "open":
            result.append({**row, "status": "OPEN_CONSERVATION_TRANSITION"})
            continue
        change = next((state for state in disposition.get("states", []) if state["state"] == storage), None)
        if disposition["kind"] == "carry" or change["kind"] == "carry":
            result.append({**row, "status": "DECLARED_CARRY", "increment_si": ["0/1", "0/1"]})
            continue
        declared = change["sources"]
        terms = []
        for term in declared.get("terms", []):
            source = ports[term["source_port"]]["contract_identity"]
            linked = {**term, "source": source}
            if term["kind"] == "internal_exchange":
                linked["shared_impulse"] = exchanges[time, term["exchange"]]
            terms.append(linked)
        status = ("CONDITIONAL_CONSERVATION_IMPULSE" if "compatible_increment_si" in declared
                  else "OPEN_CONSERVATION_IMPULSE_TERMS")
        for term in terms:
            if term.get("shared_impulse", {}).get("status") == "OPEN_CONSERVATION_INTERNAL_ROSTER":
                status = "OPEN_CONSERVATION_INTERNAL_ROSTER"
        record = {**row, "at": change["at"], "status": status, "declared_before_si": change["before_si"],
                  "declared_after_si": change["after_si"], "declared_increment_si": change["increment_si"],
                  "source_evidence": declared["status"], "terms": terms}
        if status == "CONDITIONAL_CONSERVATION_IMPULSE":
            record["increment_si"] = declared["compatible_increment_si"]
        result.append(record)
    return result


def _band_add(first, second):
    return first[0] + second[0], first[1] + second[1]


def _band_meet(first, second, node, code, message):
    band = max(first[0], second[0]), min(first[1], second[1])
    need(band[0] <= band[1], code, message, node)
    return band


def _rate_integrals(terms, intervals):
    """Sweep prescribed term calendars once across the common transition cuts."""
    result = [(Fraction(0), Fraction(0)) for _ in intervals]
    for term in terms:
        calendar = [(ExactInterval.read(row["time"]), tuple(map(parse_rational, row["value_si"])))
                    for row in term["rate_calendar"]]
        cursor = 0
        for index, (start, end) in enumerate(intervals):
            while cursor < len(calendar):
                segment, value = calendar[cursor]
                if segment.start >= end:
                    break
                span = min(end, segment.end) - max(start, segment.start)
                if span > 0:
                    contribution = tuple(sorted(term["coefficient"] * span * bound for bound in value))
                    result[index] = _band_add(result[index], contribution)
                if segment.end > end:
                    break
                cursor += 1
    return result


def _finite_balance(node, terms, cuts, interval, opening, closing):
    unresolved = [{"status": term["status"], "at": term["at"]} for term in [*terms, *cuts] if "integral_si" not in term
                  and "increment_si" not in term]
    if unresolved:
        return {"status": "OPEN_CONSERVATION_INTEGRAL", "unresolved": unresolved}
    edges = [interval.start, *(parse_rational(row["instant_s"]) for row in cuts), interval.end]
    rate_steps = _rate_integrals(terms, list(zip(edges[:-1], edges[1:], strict=True)))
    current = tuple(map(parse_rational, opening["value_si"]))
    continuous = impulse = (Fraction(0), Fraction(0))
    enclosures = []
    for rate, cut in zip(rate_steps[:-1], cuts, strict=True):
        continuous = _band_add(continuous, rate)
        arriving = _band_add(current, rate)
        change = tuple(map(parse_rational, cut["increment_si"]))
        if cut["status"] == "DECLARED_CARRY":
            current = arriving
        else:
            declared_before = tuple(map(parse_rational, cut["declared_before_si"]))
            declared_after = tuple(map(parse_rational, cut["declared_after_si"]))
            arriving = _band_meet(arriving, declared_before, node, "CONSERVATION_IMPULSE_BEFORE",
                                  "the prescribed balance cannot reach the declared before state at this jump")
            possible_change = declared_after[0] - arriving[1], declared_after[1] - arriving[0]
            change = _band_meet(change, possible_change, node, "CONSERVATION_IMPULSE_AFTER",
                                "the signed impulse and arriving inventory cannot reach the declared after state")
            current = _band_meet(_band_add(arriving, change), declared_after, node, "CONSERVATION_IMPULSE_AFTER",
                                 "the signed impulse cannot reach the declared after state")
        impulse = _band_add(impulse, change)
        enclosures.append({"instant_s": cut["instant_s"], "before_si": wire_bounds(arriving),
                           "after_si": wire_bounds(current), "increment_si": wire_bounds(change), "at": cut["at"]})
    continuous = _band_add(continuous, rate_steps[-1])
    finish = _band_add(current, rate_steps[-1])
    declared = tuple(map(parse_rational, opening["admissible_si"])) if closing is None else closing
    need(max(finish[0], declared[0]) <= min(finish[1], declared[1]), "CONSERVATION_CLOSING_INCOMPATIBLE",
         "the integrated signed balance is disjoint from the closing or admissible inventory", node)
    return {"status": "CONDITIONAL_FINITE_BALANCE", "increment_si": wire_bounds(_band_add(continuous, impulse)),
            "continuous_increment_si": wire_bounds(continuous), "impulse_increment_si": wire_bounds(impulse),
            "cut_enclosures": enclosures, "closing_enclosure_si": wire_bounds(finish),
            "closure_applicability": "OPEN_PHYSICAL_BALANCE", "interior_admissibility": "OPEN_TRAJECTORY"}


def _check_joint_timeline(balances, shared, node):
    """Reject incompatible conditional arrival constraints without certifying joint reachability."""
    scoped = {}
    for law in balances:
        if law["finite"]["status"] == "CONDITIONAL_FINITE_BALANCE":
            for cut, propagated in zip(law["cuts"], law["finite"]["cut_enclosures"], strict=True):
                scoped[cut["instant_s"], law["storage"]] = (tuple(map(parse_rational, propagated["increment_si"])),
                                                           cut.get("terms", ()))
    for (instant, exchange), record in shared.items():
        if record["status"] == "CANCELS_GIVEN_ONE_SHARED_IMPULSE":
            available = [evidence for term in record["contributions"]
                         if (evidence := scoped.get((instant, term["storage"]))) is not None]
            _shared_magnitude(tuple(map(parse_rational, record["compatible_magnitude_si"])), exchange, available, node)


def lower_conservation(node, model):
    """Check the declared balance and preserve every unresolved physical premise."""
    entries = elements(node)
    lumped = model.get("inventory_domain")
    if not entries:
        need(lumped is None, "LUMPED_INVENTORY_STORAGE", "declare the integrated inventory balances", node)
        return []
    scope = model["space_time"]
    boundary = model.get("boundary_contract")
    clock = scope["time"]
    need((boundary is not None or lumped is not None) and clock["endpoints"] == "closed", "CONSERVATION_SUPPORT",
         "this balance needs a fixed control volume with included opening and closing times", node)
    if lumped is not None:
        # Only the balance checker uses this empty face roster. The compiled
        # model does not expose a spatial boundary contract.
        boundary = {"opening": lumped["opening"], "faces": [], "transitions": {"calendar": []}}
    interval = ExactInterval.read(clock)
    ports = {port["name"]: port for port in model["ports"]}
    parameters = {row["port_name"]: row for row in model.get("parameter_contracts", ())}
    registered = model.get("assumption_contracts", ())
    used_names, used_storage, used_face_ports, pending = set(), set(), set(), []
    for term in entries:
        spec = fields(term, {"id", "quantity", "storage", "boundary", "sources", "losses"},
                      {"species", "component", "closing", "assumptions"})
        name = label(spec["id"])
        storage, dimension, meaning, opening = _opening_inventory(spec, scope, ports, boundary)
        identity = storage["contract_identity"]
        need(name not in used_names and identity not in used_storage, "CONSERVATION_STORAGE_DUPLICATE",
             "use a distinct balance identifier and extensive storage state", term)
        used_names.add(name)
        used_storage.add(identity)
        rate_dimension = [power - time_power for power, time_power in zip(dimension, _TIME, strict=True)]
        closing = None
        if "closing" in spec:
            closing = quantity_bounds(spec["closing"], dimension, "CONSERVATION_CLOSING")
            admissible = tuple(map(parse_rational, opening["admissible_si"]))
            need(admissible[0] <= closing[0] <= closing[1] <= admissible[1], "CONSERVATION_CLOSING",
                 "closing inventory lies outside the declared storage range", spec["closing"])
        selected = bind_assumptions(spec.get("assumptions"), registered, scope, term)
        if selected:
            opening_support = {**scope, "time": {**clock, "kind": "point", "seconds": [clock["seconds"][0]] * 2}}
            extra = [assumed_range(identity, opening["admissible_si"], scope),
                     assumed_range(identity, opening["value_si"], opening_support)]
            if closing is not None:
                closing_support = {**scope, "time": {**clock, "kind": "point", "seconds": [clock["seconds"][1]] * 2}}
                extra.append(assumed_range(identity, wire_bounds(closing), closing_support))
            check_range_compatibility(selected, scope, spec["assumptions"], extra=extra)
        body = {"id": name, "quantity": meaning, "storage": identity, "storage_name": storage["name"],
                "storage_unit": storage["unit"], "rate_dimension": rate_dimension, "support": scope,
                "form": ("storage_rate_equals_signed_sum_of_exterior_and_transfer_rates" if lumped is not None
                         else "storage_rate_equals_signed_sum_of_external_and_outward_rates"),
                "opening": opening, "declared_closing_si": None if closing is None else wire_bounds(closing),
                "assumptions": selected, "status": "OPEN_PHYSICAL_BALANCE", "at": export(term.span)}
        terms = _outward_rates(spec["boundary"], boundary, ports, body, interval, registered)
        face_ports = {part["port"] for part in terms if "port" in part}
        need(used_face_ports.isdisjoint(face_ports), "CONSERVATION_RATE_DUPLICATE",
             "a face rate port belongs to one extensive balance", spec["boundary"])
        used_face_ports.update(face_ports)
        used = set(face_ports)
        terms.extend(_local_rates(spec["sources"], "source", 1, ports, parameters, body, interval, used, registered))
        terms.extend(_local_rates(spec["losses"], "loss", -1, ports, parameters, body, interval, used, registered))
        body["terms"] = terms
        pending.append((body, spec.get("closing", term), closing))
    if lumped is not None:
        from .scientific_lumped_inventory import check_exterior

        states = {port["contract_identity"] for port in ports.values() if port["role"] == "state"}
        need(states == used_storage, "LUMPED_INVENTORY_STORAGE", "book every extensive inventory exactly once", node)
        check_exterior(lumped, (body for body, _, _ in pending), node)
    shared = _shared_impulses(boundary, (body for body, _, _ in pending), ports, node)
    balances = []
    for body, attach, closing in pending:
        cuts = _inventory_cuts(boundary, body["storage_name"], ports, shared)
        body["cuts"] = cuts
        body["finite"] = _finite_balance(attach, body["terms"], cuts, interval, body["opening"], closing)
        balances.append({**body, "identity": digest(body)})
    _check_joint_timeline(balances, shared, node)
    return balances


def coupled_conservation(solve, rows):
    """Use a common symbolic SI flux only where a declared exact interface binds it."""
    sides = {}
    for member in solve["models"]:
        for law in rows[member]["model"].get("conservation", ()):
            for term in law["terms"]:
                if term.get("flux_kind") == "interface":
                    sides[member, term["port_name"]] = (law, term)
    if not sides:
        return None
    result = []
    used = set()
    for edge in solve["interfaces"]:
        source, target = tuple(edge["out"]), tuple(edge["into"])
        left, right = sides.get(source), sides.get(target)
        if left is None and right is None:
            continue
        used.update((source, target))
        entry = {"edge": edge["identity"], "at": edge["at"]}
        if left is None or right is None:
            result.append({**entry, "status": "OPEN_CONSERVATION_INTERFACE_ROSTER"})
            continue
        first_law, first_term = left
        second_law, second_term = right
        mapping = edge.get("map") or {}
        entry["laws"] = [first_law["identity"], second_law["identity"]]
        if first_law["id"] != second_law["id"] or first_law["quantity"] != second_law["quantity"]:
            result.append({**entry, "status": "OPEN_CONSERVATION_INTERFACE_IDENTITY"})
        elif (mapping.get("method"), mapping.get("geometry"), mapping.get("si_value_sign")) != (
            "opposed_cartesian_face", "EXACT", -1
        ):
            result.append({**entry, "status": "OPEN_CONSERVATION_INTERFACE_GEOMETRY"})
        else:
            left_coefficient = first_term["coefficient"]
            right_coefficient = second_term["coefficient"] * mapping["si_value_sign"]
            result.append({**entry, "status": "CANCELS_GIVEN_ONE_SHARED_FLUX", "shared_si_flux": edge["identity"],
                           "contributions": [{"port": first_term["port"], "coefficient": left_coefficient},
                                             {"port": second_term["port"], "coefficient": right_coefficient}],
                           "coefficient_sum": left_coefficient + right_coefficient,
                           "opening_status": mapping["opening_status"], "realization": "OPEN_METHOD_TRACE"})
    for side in sorted(sides.keys() - used):
        law, term = sides[side]
        result.append({"status": "OPEN_CONSERVATION_INTERFACE_BINDING", "law": law["identity"],
                       "port": term["port"], "at": term["at"]})
    return {"status": "OPEN_COUPLED_CONSERVATION", "interfaces": result}


def _assumption_obligations(assumptions):
    return [{key: value[key] for key in ("identity", "support", "coverage", "status", "use_at")} for value in assumptions]


def _law_obligations(law, model):
    return {"model": model, "balance": law["identity"], "at": law["at"],
            "finite_status": law["finite"]["status"], "cut_statuses": [
                {"instant_s": cut["instant_s"], "status": cut["status"], "at": cut["at"]} for cut in law["cuts"]],
            "assumptions": _assumption_obligations(law["assumptions"]),
            "closures": [
                {"identity": use["identity"], "operator": use["operator"], "support": use["support"],
                 "operator_support": use["operator_support"], "inventory_si": use["inventory_si"], "time_coverage": use["time_coverage"],
                 "inventory_coverage": use["inventory_coverage"], "status": use["status"], "at": use["at"],
                 "assumptions": _assumption_obligations(use["assumptions"])}
                for term in law["terms"] if (use := term.get("validity")) is not None
            ]}


def conservation_method(system, rows):
    """Hand the selected assurance the compiled laws without authorizing a solve."""
    solve = system.get("solve")
    members = [system] if solve is None else [rows[member] for member in solve["models"]]
    laws = [_law_obligations(law, member["identity"])
            for member in members for law in member["model"].get("conservation", ())]
    if not laws:
        return None
    result = {"status": "OPEN_CONSERVATION_METHOD", "balances": laws,
              "physical_law": "OPEN_PHYSICAL_BALANCE", "execution_authorized": False}
    result["variations"] = [
        {"model": member["identity"], "catalog": member["model"]["variations"]["identity"],
         "requests": [{"subject": r["subject"], "kind": r["kind"], "identity": r["identity"],
                       "numerical": (r["numerical_request"] or {}).get("identity"),
                       "proof": (r["proof_request"] or {}).get("identity"), "status": r["status"]}
                      for r in member["model"]["variations"]["requests"]]}
        for member in members if "variations" in member["model"]]
    if solve is not None and "conservation" in solve:
        result["coupled"] = solve["conservation"]
    return result
