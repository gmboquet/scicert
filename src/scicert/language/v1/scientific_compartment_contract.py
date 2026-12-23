"""Type a held-transfer forecast from the model's conservation declarations."""

from scicert.campaign.scientific_provenance import Source, is_pin
from scicert.core.budget import Limits
from scicert.core.codec import digest

from .compiler import _runtime_tree
from .exact_wire import format_rational, parse_rational
from .modules import _expression_path
from .scientific_conserved_outlet import METHOD as CONSERVED_OUTLET
from .scientific_observation_comparison import native_sampling
from .scientific_reservoir_forecast import _closure, _zero_face
from .scientific_sensor import _contains
from .scientific_support import _coordinate, budget, elements, fields, label, need
from .types import unit_info

FORMAT = "sample_held_compartment_family/1"
RETROSPECTIVE = "retrospective_sample_held_compartment_family/1"
FORCING = "scicert-adopted-compartment-slab-input/1"
REVIEW = "scicert-compartment-slab-review/1"


def _selection(node, rows, category):
    path = _expression_path(node)
    selected = rows.get(path[0], {}) if path and len(path) == 1 else {}
    need(selected.get("category") == category, "COMPARTMENT_SELECTION", f"select a declared {category}", node)
    return selected


def _port(node, model_name, ports, roles, dimension=None):
    path = _expression_path(node)
    selected = ports.get(path[1]) if path and len(path) == 2 and path[0] == model_name else None
    need(selected is not None and selected["role"] in roles and selected["unit"] is not None
         and (dimension is None or selected["unit"]["dimension"] == dimension),
         "COMPARTMENT_PORT", "select a matching typed port on the same compartment model", node)
    return selected


def _edges(node, model_name, ports, balances, plan, model_support):
    edges, identities, ambiguous = [], set(), set()
    inverse_ports = {} if plan is None else {q["id"]: q for q in plan["request"]["quantities"]}
    inverse_time = list(unit_info("s^-1")[0])
    for item in elements(node):
        spec = fields(item, {"source", "target", "rate", "flux"})
        source = _port(spec["source"], model_name, ports, {"state"})
        target_node = spec["target"]
        target = None
        if target_node.kind == "string":
            need(label(target_node) == "exterior", "COMPARTMENT_TRANSFER", "use a state or the exterior receiver", target_node)
        else:
            target = _port(target_node, model_name, ports, {"state"})["name"]
        flux = _port(spec["flux"], model_name, ports, {"output"}, balances[source["name"]]["rate_dimension"])
        rate = _port(spec["rate"], model_name, ports, {"parameter", "input"}, inverse_time)
        identity = flux["contract_identity"]
        need(target != source["name"] and identity not in identities and _closure(flux, source, rate),
             "COMPARTMENT_TRANSFER", "bind each distinct output to the donor's opening stock times its named rate", item)
        identities.add(identity)
        if rate["role"] == "input":
            ambiguous.add(rate["name"])
        elif plan is not None:
            regional = inverse_ports.get(rate["name"])
            binding = plan["bindings"]["quantities"].get(rate["name"], {})
            need(regional is not None and regional["kind"] == "parameter"
                 and binding.get("port") == rate["contract_identity"]
                 and binding.get("support") == model_support, "COMPARTMENT_RATE",
                 "carry each constant rate through the selected joint regional fit", spec["rate"])
        else:
            need(rate["support"] == model_support, "COMPARTMENT_RATE",
                 "keep each warranted constant rate on the complete model support", spec["rate"])
        edges.append({"id": flux["name"], "flux_port": identity, "source": source["name"], "target": target,
                      "rate": rate["name"], "rate_port": rate["contract_identity"], "role": rate["role"]})
    need(1 <= len(edges) <= 48, "COMPARTMENT_TRANSFERS", "select a bounded transfer roster", node)
    return edges, sorted(ambiguous)


def _balance_incidences(node, balances, ports, edges, start, finish):
    supplies, caps = {}, {}
    for state, law in balances.items():
        need(all("port" in term for term in law["terms"]), "COMPARTMENT_OPEN_FACE",
             "select a qualified external face rate before using a finite compartment balance", node)
        by_port = {term["port"]: term for term in law["terms"]}
        expected = {e["flux_port"]: "source" if e["target"] == state else "loss" for e in edges
                    if state in (e["source"], e["target"])}
        need(not law["cuts"] and law["declared_closing_si"] is None and expected.keys() <= by_port.keys(),
             "COMPARTMENT_BALANCE", "use a common continuous inventory calendar with every declared transfer", node)
        low, high = map(parse_rational, law["opening"]["admissible_si"])
        for port, kind in expected.items():
            entry = by_port[port]
            need(entry["kind"] == kind and entry["status"] == "OPEN_CONSERVATION_CLOSURE",
                 "COMPARTMENT_INCIDENCE", "bind the same typed flux to signed donor and receiver terms", node)
            validity = entry["validity"]
            interval = validity["inventory_si"]
            need(interval is not None and _contains(validity["support"]["time"], start, finish, (True, True)),
                 "COMPARTMENT_CLOSURE", "cover every held-transfer slab with the closure validity range", node)
            left, right = map(parse_rational, interval)
            low, high = max(low, left), min(high, right)
        need(0 <= low <= high, "COMPARTMENT_DOMAIN", "retain a nonempty nonnegative common stock domain", node)
        caps[state] = [format_rational(low), format_rational(high)]
        inputs = []
        for port, entry in by_port.items():
            if port in expected or _zero_face(entry):
                continue
            model_port = ports[entry["port_name"]]
            need(entry["kind"] == "source" and model_port["role"] == "input"
                 and entry["status"] == "OPEN_CONSERVATION_EXTERNAL_RATE",
                 "COMPARTMENT_BALANCE", "enroll nonnegative externally issued source terms and all exterior losses", node)
            inputs.append(entry["port_name"])
        supplies[state] = sorted(inputs)
    return supplies, caps


def _dataset(node, rows, kind, cutoff, support=None):
    selected = _selection(node, rows, "dataset")
    need(selected["data_role"] == "issue" and "source_contract" in selected, "COMPARTMENT_INPUT",
         "choose a versioned issue-side original", node)
    declared = Source.from_wire(selected["source_contract"])
    need(declared.role == "issue" and declared.kind == kind and
         (support is None or (declared.validity is not None and
                              [declared.validity.earliest, declared.validity.latest] == support))
         and all(clock.latest <= cutoff for clock in (declared.publication, declared.version_available) if clock is not None),
         "COMPARTMENT_INPUT", "match the forecast window and require the declared original by cutoff", node)
    return {"node": selected["identity"], "source": declared.identity, "original": declared.original,
            "provider": declared.provider, "consumer": declared.consumer}


def _calendar(node, rows, cutoff, start, finish, step, *, retrospective):
    periods, used = [], set()
    cursor = start
    for item in elements(node):
        keys = {"starts_utc_s", "ends_utc_s"}
        spec = fields(item, keys if retrospective else keys | {"source", "review"})
        left, right = (budget(spec[key]) for key in ("starts_utc_s", "ends_utc_s"))
        span = [left, right]
        need(left == cursor and left + step == right <= finish, "COMPARTMENT_SUPPORT",
             "cover each complete model slab exactly once", item)
        period = {"support": span}
        if not retrospective:
            raw = _dataset(spec["source"], rows, "forecast", cutoff, span)
            reviewed = _dataset(spec["review"], rows, "configuration", cutoff)
            originals = {raw["original"], reviewed["original"]}
            need(len(originals) == 2 and originals.isdisjoint(used)
                 and reviewed["provider"] not in (raw["provider"], raw["consumer"]),
                 "COMPARTMENT_REVIEW", "bind a distinct independent review to each forecast-time slab", item)
            used.update(originals)
            period.update(forcing=raw, review=reviewed)
        periods.append(period)
        cursor = right
    need(1 <= len(periods) <= 32 and cursor == finish, "COMPARTMENT_SUPPORT",
         "cover the complete bounded forecast schedule", node)
    return periods


def _observation(node, labels, values, outlet, rows, issue, finish, unit):
    row = _selection(node, rows, "observation")
    observation = row["observation"]
    measurement = observation["measurement"]
    need(row["identity"] in values and observation["source_contract"] == outlet
         and measurement is not None and measurement["unit"]["dimension"] == unit
         and measurement["method"] in {"identity", "temporal_kernel", CONSERVED_OUTLET}
         and parse_rational(measurement["unit"]["scale"]) == 1, "COMPARTMENT_OBSERVATION",
         "bind the typed forecast outlet observation in physical reference units", node)
    sampling = measurement.get("sampling")
    width = None
    if sampling is not None and sampling["kind"] == "mean" and len(sampling["pieces"]) == 1:
        width = -parse_rational(sampling["pieces"][0]["relative_s"][0])
    need(sampling is not None and (width is None or width.denominator == 1)
         and sampling == native_sampling(width), "COMPARTMENT_OBSERVATION",
         "use a point or a uniform mean on one declared target clock", node)
    targets = [budget(item) for item in elements(labels)]
    need(1 <= len(targets) <= 32 and targets == sorted(set(targets)), "COMPARTMENT_LABELS",
         "select one ordered unique forecast label roster", labels)
    clock = measurement["support"]["time"]
    need((clock.get("clock"), clock.get("epoch")) == ("utc", "unix"), "COMPARTMENT_OBSERVATION",
         "qualify the target observation on the model UTC clock", node)
    for target in targets:
        left = target - int(width or 0)
        need(issue <= left <= target <= finish and (width is not None or target < finish)
             and _contains(clock, target, target, (True, True)), "COMPARTMENT_LABELS",
             "put each complete readout within the declared forecast support", labels)
    selected = {"operator": row["identity"], "space": measurement["support"]["space"], "unit": unit,
                "sampling": sampling, "window_s": int(width or 0), "labels": targets}
    if measurement["method"] == CONSERVED_OUTLET:
        outlet_map = observation["outlet_map"]
        source = next(row for row in rows.values() if row["identity"] == outlet_map["binding"]["node"])
        validity = Source.from_wire(source["source_contract"]).validity
        need(outlet_map["subject"]["port"] == outlet
             and (validity is None or validity.earliest <= targets[0] - int(width or 0)
                  <= targets[-1] <= validity.latest), "OUTLET_CORRESPONDENCE",
             "the registered outlet and measured supports must lie within the correspondence validity", node)
        selected["outlet_map"] = outlet_map
    return selected


def lower_compartment(node, rows, *, experiment, cutoff, observables):
    spec = fields(node, {"format", "opening", "transfers", "slabs", "outlet", "observation",
                         "labels_utc_s", "procedure", "work_budget", "input_mode"}, {"threshold", "continuous_warrant"})
    form = label(spec["format"])
    need(form in {FORMAT, RETROSPECTIVE}, "COMPARTMENT_FORMAT", "choose an admitted sample-held compartment profile", node)
    retrospective = form == RETROSPECTIVE
    model_name, selected_model = next(((k, row) for k, row in rows.items()
                                       if row.get("identity") == experiment["system"]), (None, {}))
    selected_method = next((row for row in rows.values() if row.get("identity") == experiment["method"]), {})
    inference = next((row for row in rows.values() if row.get("identity") == experiment.get("regional_inverse")), {})
    plan = inference.get("regional_inverse")
    need(selected_model.get("category") == "model"
         and ((retrospective and "regional_inverse" not in experiment) or (not retrospective and plan is not None))
         and label(_runtime_tree(selected_method["fields"]["method"])) == FORMAT, "COMPARTMENT_MODEL",
         "select the typed model and sample-held assurance method with the declared input profile", node)
    model = selected_model["model"]
    ports = {p["name"]: p for p in model["ports"]}
    balances = {row["storage_name"]: row for row in model.get("conservation", ())}
    states = {name for name, p in ports.items() if p["role"] == "state"}
    need(1 <= len(states) <= 24 and states == balances.keys()
         and all(member["kind"] == "model_variable" for member in selected_model["model_members"]),
         "COMPARTMENT_STATE_ROSTER", "bind every stock to one conservation law in the declared finite regime", node)
    first = next(iter(balances.values()))
    need(all(row["quantity"] == first["quantity"] and row["storage_unit"]["dimension"] == first["storage_unit"]["dimension"]
             for row in balances.values()), "COMPARTMENT_QUANTITY", "select one common conserved inventory unit", node)
    clock = model["space_time"]["time"]
    need((clock.get("clock"), clock.get("epoch"), clock.get("kind"), clock.get("endpoints")) ==
         ("utc", "unix", "interval", "closed"), "COMPARTMENT_CLOCK", "declare a closed UTC model interval", node)
    opening = parse_rational(clock["seconds"][0])
    issue = int(opening) if retrospective else plan["request"]["issue_utc_s"]
    need(type(cutoff) is int and cutoff <= issue and opening == issue,
         "COMPARTMENT_CLOCK", "bind the model calendar to an exact UTC issue and opening", node)
    end = parse_rational(clock["seconds"][1])
    step = _coordinate(_runtime_tree(selected_method["fields"]["step"]), list(unit_info("s")[0]))
    need(end.denominator == step.denominator == 1 and step > 0,
         "COMPARTMENT_CLOCK", "use a fixed positive whole-second slab and bounded calendar", node)
    mode = label(spec["opening"])
    input_mode = label(spec["input_mode"])
    need(input_mode in ("ungauged", "assisted"), "COMPARTMENT_MODE",
         "keep ungauged and assisted forecast exposure distinct", spec["input_mode"])
    if retrospective:
        need(mode == "warranted_prepared_family" and input_mode == "ungauged"
             and not {"threshold", "continuous_warrant"} & spec.keys(), "COMPARTMENT_OPENING",
             "select the prepared opening family for an ungauged discrete replay", spec["opening"])
    else:
        need(mode in ("regional", "reviewed_antecedent"), "COMPARTMENT_OPENING",
             "select the regional opening or its separate reviewed antecedent intersection", spec["opening"])
        quantities = plan["request"]["quantities"]
        need(states == {q["id"] for q in quantities if q["kind"] == "opening_state"},
             "COMPARTMENT_OPENING", "derive each opening state within the same regional family", spec["opening"])
    edges, varying = _edges(spec["transfers"], model_name, ports, balances, plan, model["space_time"])
    supply, caps = _balance_incidences(spec["transfers"], balances, ports, edges, issue, int(end))
    amounts = [port for names in supply.values() for port in names]
    managed_inputs = set(varying) | set(amounts)
    need(len(amounts) == len(set(amounts)) and set(varying).isdisjoint(amounts)
         and all(ports[key]["support"] == model["space_time"] and "boundary_interface" not in ports[key]
                 for key in managed_inputs)
         and {ports[key]["contract_identity"] for key in managed_inputs} == set(experiment["unresolved_ports"])
         and not experiment.get("open_boundary_interfaces"), "COMPARTMENT_INPUT",
         "enroll every unresolved model input once on its matching volume and clock", node)
    slabs = _calendar(spec["slabs"], rows, cutoff, issue, int(end), int(step), retrospective=retrospective)
    need(len(slabs) <= selected_method["method"]["budget"], "COMPARTMENT_WORK",
         "limit the slabs to the assurance method budget", spec["slabs"])
    work = budget(spec["work_budget"], positive=True, maximum=Limits().steps)
    outlet = _port(spec["outlet"], model_name, ports, {"output"}, first["rate_dimension"])
    need(any(row["id"] == outlet["name"] and row["target"] is None for row in edges), "COMPARTMENT_OBSERVATION",
         "observe a registered outward flux", spec["outlet"])
    measurement = _observation(spec["observation"], spec["labels_utc_s"], observables,
                               outlet["contract_identity"], rows, issue, int(end), first["rate_dimension"])
    procedure = label(spec["procedure"])
    need(is_pin(procedure), "COMPARTMENT_PROCEDURE", "pin the independent slab-envelope review procedure", spec["procedure"])
    rates = {e["rate"] for e in edges if e["role"] == "parameter"}
    if retrospective:
        need("outlet_map" not in measurement, "COMPARTMENT_OBSERVATION",
             "use only a model outlet observation for the retrospective discrete enclosure", spec["observation"])
        target = {"id": measurement["space"]["id"], "support": digest(model["space_time"])}
        parameters = {row["port_name"]: row for row in model.get("parameter_contracts", ())}
        rate_ranges = {}
        for name in sorted(rates):
            row = parameters.get(name, {})
            need(row.get("value_status") != "SOURCE_SCHEDULE_IN_RANGE" and "admissible_si" in row,
                 "COMPARTMENT_RATE", "declare a bounded constant parameter domain", spec["transfers"])
            lo, hi = map(parse_rational, row["admissible_si"])
            if row.get("value_si") is not None:
                a, b = map(parse_rational, row["value_si"])
                lo, hi = max(lo, a), min(hi, b)
            need(0 <= lo <= hi, "COMPARTMENT_RATE", "declare a nonnegative constant rate band", spec["transfers"])
            rate_ranges[name] = [format_rational(lo), format_rational(hi)]
    else:
        target = plan["request"]["target"]
        regional_ports = plan["bindings"]["quantities"]
        rate_ranges = {name: regional_ports[name]["existing_value_si"] for name in rates
                       if regional_ports[name]["existing_value_si"] is not None}
    fixed = {"format": form, "model": selected_model["identity"],
             "opening_mode": mode, "input_mode": input_mode, "target": target, "cutoff_utc_s": cutoff,
             "issue_utc_s": issue, "stocks": {name: {"port": law["storage"],
                 "admissible_si": caps[name], "planned_si": law["opening"]["value_si"], "balance": law["identity"]}
                 for name, law in sorted(balances.items())}, "quantity": first["quantity"],
             "stock_unit": first["storage_unit"]["dimension"], "transfers": edges, "supply": supply,
             "variable_rates": varying, "parameter_ranges": rate_ranges, "outlet": outlet["name"],
             "measurement": measurement,
             "review_procedure": procedure, "slabs": slabs, "work": work}
    if retrospective:
        fixed["method"] = selected_method["identity"]
        if inventory_domain := model.get("inventory_domain"):
            fixed["lumped_support_original"] = inventory_domain["support_original"]
        return {**fixed, "identity": digest(fixed)}
    fixed["inference"] = inference["identity"]
    prior = {entry[role]["original"] for entry in slabs for role in ("forcing", "review")}
    if "outlet_map" in measurement:
        original = measurement["outlet_map"]["binding"]["original"]
        need(original not in prior, "OUTLET_CORRESPONDENCE", "enroll a distinct issue-time outlet correspondence", node)
        prior.add(original)
    if "threshold" in spec:
        threshold = _dataset(spec["threshold"], rows, "configuration", cutoff)
        need(threshold["original"] not in prior,
             "COMPARTMENT_THRESHOLD", "enroll the applicable issue-time threshold separately from forecast forcing", spec["threshold"])
        fixed["threshold"] = threshold
    if "continuous_warrant" in spec:
        selected = spec["continuous_warrant"]
        warrant = _dataset(selected, rows, "configuration", cutoff, [issue, int(end)])
        if "threshold" in fixed:
            prior.add(fixed["threshold"]["original"])
        need(warrant["original"] not in prior, "COMPARTMENT_CONTINUOUS_WARRANT",
             "enroll a distinct issue-time continuous-law configuration for the exact forecast span", selected)
        fixed["continuous_warrant"] = warrant
    return {**fixed, "identity": digest(fixed)}
