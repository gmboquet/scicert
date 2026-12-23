"""Exact conditional forecast for one fixed-volume sample-held linear outlet."""

from fractions import Fraction

from scicert.campaign.scientific_provenance import ClockWindow, is_pin
from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import require
from scicert.numerics.rational import rational

from .compiler import _runtime_tree
from .exact_wire import format_rational, parse_rational
from .modules import _expression_path
from .scientific_forecast_opening import ADMITTED
from .scientific_observation_comparison import native_sampling
from .scientific_schedule import wire_bounds
from .scientific_sensor import _contains
from .scientific_support import _coordinate, budget, fields, label, need
from .studies.archive_support import AreaMap, Sample, Trace, Window
from .types import unit_info

METHOD = "exact_sample_hold_reservoir/1"
MODE = "signed_conservative_reservoir_run/1"
RECEIPT = "scicert-exact-reservoir-run/1"
AREA_ORIGINAL = "scicert-archive-area-map/1"
COMPUTED = "CONDITIONAL_EXACT_RESERVOIR_TARGET"


def _port(term, rows, model, *, role, unit):
    path = _expression_path(term)
    selected = rows.get(path[0]) if path and len(path) == 2 else None
    matches = [item for item in model["model"]["ports"] if path and item["name"] == path[-1]]
    expected = list(unit_info(unit)[0])
    need(selected is model and len(matches) == 1 and matches[0]["role"] == role
         and matches[0]["unit"] is not None and matches[0]["unit"]["dimension"] == expected,
         "RESERVOIR_PORT", "select the named typed port on the admitted storage model", term)
    return matches[0]


def _point_parameter(term, rows, model, *, unit):
    port = _port(term, rows, model, role="parameter", unit=unit)
    candidates = [entry for entry in model["model"].get("parameter_contracts", ()) if entry["port"] == port["contract_identity"]]
    need(len(candidates) == 1 and candidates[0]["spatial_status"] == "COMMON_MODEL_SUPPORT"
         and candidates[0]["value_status"] == "SOURCE_LITERAL_IN_RANGE" and
         candidates[0]["value_si"][0] == candidates[0]["value_si"][1], "RESERVOIR_PARAMETER",
         "use one exact model-wide source-enrolled parameter value", term)
    return port, parse_rational(candidates[0]["value_si"][0])


def _closure(outlet, storage, gain):
    expression = outlet["term"]["fields"]["value"]
    if expression is None or expression["kind"] != "binary" or expression["fields"]["op"] != "*":
        return False
    operands = [expression["fields"][side] for side in ("left", "right")]
    return all(node["kind"] == "name" for node in operands) and {
        node["fields"]["name"] for node in operands} == {storage["name"], gain["name"]}


def _zero_face(term):
    return term["kind"] == "outward_face" and term["status"] == "SOURCE_PRESCRIBED_OUTWARD_RATE" and all(
        row["value_si"] == ["0/1", "0/1"] for row in term["rate_calendar"])


def _named(term, rows, category):
    path = _expression_path(term)
    row = rows.get(path[0], {}) if path and len(path) == 1 else {}
    need(row.get("category") == category, "RESERVOIR_REFERENCE", f"select a declared {category}", term)
    return row


def _invariant(term, rows, model, storage):
    row = _named(term, rows, "claim")
    proposition = row["proposition"]
    target = _expression_path(_runtime_tree(row["fields"]["target"]))
    need(target is not None and len(target) == 2 and rows.get(target[0]) is model and target[1] == storage["name"]
         and proposition["kind"] == "binary" and proposition["fields"]["op"] == ">="
         and proposition["fields"]["left"]["kind"] == "name" and proposition["fields"]["left"]["fields"]["name"] == "target",
         "RESERVOIR_CLAIM", "select a nonnegative storage claim on the admitted inventory", term)
    lower = _coordinate(_runtime_tree(proposition["fields"]["right"]), storage["unit"]["dimension"])
    need(lower == 0, "RESERVOIR_CLAIM", "the conservation claim must be nonnegative storage", term)
    return row["identity"]


def regime_identity(method):
    """Separate the fixed regime from compiled source spans and later target dates."""
    return raw_digest(canonical({key: value for key, value in method.items() if key not in {"balance", "closure"}}))


def lower_run(node, rows, *, system, method, observables, opening, schedule, products, issue, area_node):
    spec = fields(node, {"format", "balance", "storage", "rainfall", "outlet", "gain", "density",
                         "observation", "claim", "target_label_utc_s"})
    need(label(spec["format"]) == METHOD, "RESERVOIR_FORMAT", "select the exact sample-held reservoir regime", spec["format"])
    model = next((row for row in rows.values() if row.get("identity") == system), {})
    method_row = next((row for row in rows.values() if row.get("identity") == method), {})
    need(model.get("category") == "model" and opening["contract"]["model_sha256"] == system,
         "RESERVOIR_MODEL", "use the same admitted opening and reservoir model", node)
    need(method_row.get("category") == "assurance" and label(_runtime_tree(method_row["fields"]["method"])) == METHOD,
         "RESERVOIR_METHOD", "declare the exact sample-held outlet on the selected assurance method", node)
    need(all(member["kind"] == "model_variable" for member in model["model_members"]), "RESERVOIR_MODEL",
         "use the declared balance and outlet without extra unsolved model equations or constraints", node)
    stock = _port(spec["storage"], rows, model, role="state", unit="m^3")
    rain = _port(spec["rainfall"], rows, model, role="input", unit="m^3/s")
    outlet = _port(spec["outlet"], rows, model, role="output", unit="m^3/s")
    gain, rate = _point_parameter(spec["gain"], rows, model, unit="s^-1")
    _, density = _point_parameter(spec["density"], rows, model, unit="kg/m^3")
    balance = label(spec["balance"])
    laws = model["model"].get("conservation", ())
    need(len(laws) == 1 and laws[0]["id"] == balance and laws[0]["storage"] == stock["contract_identity"]
         and set(opening["contract"]["states"]) == {stock["name"]}, "RESERVOIR_BALANCE",
         "select one conserved volume and one admitted opening inventory", spec["balance"])
    law = laws[0]
    rainfall = [term for term in law["terms"] if term["kind"] == "source"]
    runoff = [term for term in law["terms"] if term["kind"] == "loss"]
    need(not law["cuts"] and law["quantity"] == {"kind": "volume"} and len(rainfall) == len(runoff) == 1 and
         rainfall[0]["port"] == rain["contract_identity"] and runoff[0]["port"] == outlet["contract_identity"]
         and rainfall[0]["status"] == "OPEN_CONSERVATION_EXTERNAL_RATE"
         and runoff[0]["status"] == "OPEN_CONSERVATION_CLOSURE" and _closure(outlet, stock, gain)
         and all(_zero_face(term) for term in law["terms"] if term["kind"] not in {"source", "loss"}),
         "RESERVOIR_BALANCE", "admit only archive rainfall and a slab-opening linear outlet with no other exchanges", node)
    span, chart = law["support"]["space"], law["support"]["frame"]
    axes = chart.get("axes", ())
    need(chart["kind"] == "cartesian" and span["kind"] == "area" and len(span.get("index", ())) == len(axes) == 2,
         "RESERVOIR_AREA", "use a fixed indexed Cartesian footprint for the reservoir catchment", node)
    area = Fraction(1)
    for axis, index in zip(axes, span["index"], strict=True):
        area *= index["count"] * parse_rational(index["spacing"]) * parse_rational(axis["unit"]["scale"])
    model_clock = law["support"]["time"]
    start, finish = schedule
    validity = runoff[0]["validity"]
    need(validity["inventory_si"] is not None and _contains(validity["support"]["time"], start, finish, (True, True)),
         "RESERVOIR_CLOSURE_VALIDITY", "the authored outlet validity must cover the complete forcing support", spec["outlet"])
    need(opening["contract"]["opening_utc_s"] == start and
         _contains(model_clock, start, finish, (True, True)), "RESERVOIR_COVERAGE",
         "the native forcing must start at the included model opening and fit its clock", node)
    step = _coordinate(_runtime_tree(method_row["fields"]["step"]), list(unit_info("s")[0]))
    need(step.denominator == 1 and step > 0 and 0 <= rate * step <= 1 and density > 0 and len(products) <= method_row["method"]["budget"],
         "RESERVOIR_ADMISSIBILITY", "positive density and a nonnegative retained volume are required on each bounded step", node)
    cursor = start
    for product in products:
        left, right = product["support_utc_s"]
        need(left == cursor and right - left == step, "RESERVOIR_COVERAGE",
             "use every complete native forcing window in order without a gap", node)
        cursor = right
    need(cursor == finish, "RESERVOIR_COVERAGE", "the final native forcing window must reach the declared endpoint", node)
    obs = _named(spec["observation"], rows, "observation")
    observation = obs["observation"]
    measurement = observation["measurement"]
    need(obs["identity"] in observables and observation["source_contract"] == outlet["contract_identity"]
         and measurement is not None and measurement["unit"]["dimension"] == list(unit_info("m^3/s")[0])
         and parse_rational(measurement["unit"]["scale"]) == 1, "RESERVOIR_OBSERVATION",
         "select the experiment's typed discharge observation of the bound outlet", spec["observation"])
    sampling = measurement.get("sampling")
    width = None
    if sampling is not None and sampling["kind"] == "mean" and len(sampling["pieces"]) == 1:
        width = -parse_rational(sampling["pieces"][0]["relative_s"][0])
    need(sampling is not None and (width is None or width.denominator == 1) and sampling == native_sampling(width),
         "RESERVOIR_OBSERVATION", "select a point or a normalized uniform mean at the target label", spec["observation"])
    label_time = budget(spec["target_label_utc_s"])
    target = [label_time - int(width or 0), label_time]
    clock = measurement["support"]["time"]
    need((clock.get("clock"), clock.get("epoch")) == ("utc", "unix")
         and _contains(clock, label_time, label_time, (True, True))
         and issue <= target[0] <= target[1] <= finish and (width is not None or target[1] < finish),
         "RESERVOIR_TARGET", "place the target on the observation clock inside future covered support", spec["target_label_utc_s"])
    storage_bounds = tuple(map(parse_rational, opening["contract"]["states"][stock["name"]]["admissible_si"]))
    validity_bounds = tuple(map(parse_rational, validity["inventory_si"]))
    admissible = max(storage_bounds[0], validity_bounds[0]), min(storage_bounds[1], validity_bounds[1])
    need(0 <= admissible[0] <= admissible[1] and law["declared_closing_si"] is None,
         "RESERVOIR_ADMISSIBILITY", "use nonnegative storage and leave the actual final state to the computation", node)
    fixed = {"format": METHOD, "model": system, "method": method, "balance": law["identity"],
             "closure": runoff[0]["operator"], "storage": stock["name"], "storage_port": stock["contract_identity"],
             "admissible_si": wire_bounds(admissible), "opening_contract_sha256": opening["contract_sha256"],
             "operator": obs["identity"], "claim": _invariant(spec["claim"], rows, model, stock),
             "location": measurement["support"]["space"]["id"], "unit": "m^3/s", "sampling": sampling["kind"],
             "map_target": span["id"], "map_dataset": area_node, "geometry_sha256": raw_digest(canonical({"frame": chart, "space": span})),
             "area_m2": format_rational(area), "gain_per_s": format_rational(rate), "density_kg_m3": format_rational(density),
             "step_s": int(step)}
    return {"method_contract": fixed, "method_sha256": raw_digest(canonical(fixed)),
            "regime_sha256": regime_identity(fixed), "target_utc_s": target}


def propagate(run, opening, forcing, area, *, cutoff):
    """Accumulate the exact held-outlet mass balance on complete native slabs."""
    method = run["method_contract"]
    start, finish = run["target_utc_s"]
    reference = {"format": RECEIPT, **run, "physical_adoption": "OPEN", "continuous_equivalence": "OPEN"}
    if opening.get("status") != ADMITTED or opening.get("contract_sha256") != method["opening_contract_sha256"]:
        return {**reference, "status": "OPEN_RESERVOIR_INITIALIZATION"}
    require(type(area) is dict and area["target"] == method["map_target"]
            and area["geometry_sha256"] == method["geometry_sha256"]
            and area["target_area_m2"] == method["area_m2"], "SCI_RSI_RESERVOIR_AREA")
    physical_area, rate, density = (parse_rational(method[key]) for key in ("area_m2", "gain_per_s", "density_kg_m3"))
    stock = tuple(map(rational, opening["bounds_si"][method["storage"]]))
    admissible = tuple(map(parse_rational, method["admissible_si"]))
    cursor = opening["opening_utc_s"]
    mean = [Fraction(0), Fraction(0)]
    target_value, seconds, steps = None, 0, []
    for sample in forcing:
        left, right = sample.support.wire()
        if (left != cursor or right - left != method["step_s"] or sample.location != method["map_target"]
                or sample.unit != "kg/m^2" or sample.sampling != "amount" or sample.bounds is None
                or sample.availability is None or sample.availability.latest > cutoff):
            return {**reference, "status": "OPEN_RESERVOIR_FORCING", "covered_to_utc_s": cursor}
        dt = right - left
        remaining = 1 - rate * dt
        rain = tuple(value * physical_area / density for value in sample.bounds)
        discharge = tuple(value * rate for value in stock)
        closed = tuple(remaining * state + inflow for state, inflow in zip(stock, rain, strict=True))
        if stock[0] < 0 or rain[0] < 0 or not (
                admissible[0] <= remaining * stock[0] <= stock[1] + rain[1] <= admissible[1]):
            return {**reference, "status": "OPEN_RESERVOIR_INTERIOR_ADMISSIBILITY", "covered_to_utc_s": cursor}
        steps.append({"support_utc_s": [left, right], "forcing_sample_sha256": sample.identity,
                      "opening_si": wire_bounds(stock), "rain_volume_si": wire_bounds(rain),
                      "outlet_si": wire_bounds(discharge), "closing_si": wire_bounds(closed)})
        if start == finish and left <= start < right:
            target_value = discharge
        elif start < finish:
            overlap = max(0, min(right, finish) - max(left, start))
            mean = [value + overlap * q for value, q in zip(mean, discharge, strict=True)]
            seconds += overlap
        cursor, stock = right, closed
    if start < finish and seconds == finish - start:
        target_value = tuple(total / seconds for total in mean)
    if target_value is None:
        return {**reference, "status": "OPEN_RESERVOIR_FORCING", "covered_to_utc_s": cursor}
    body = {**reference, "status": COMPUTED, "opening_receipt_sha256": opening["receipt_sha256"], "area": area, "steps": steps,
            "support_utc_s": [start, finish], "bounds_si": wire_bounds(target_value),
            "claim_status": "CONDITIONAL_NONNEGATIVE_INVENTORY_ON_EVERY_COMPUTED_SLAB"}
    pin = raw_digest(canonical(body))
    row = {"support_utc_s": [start, finish], "bounds_si": body["bounds_si"], "producer_row_sha256": pin}
    return {**body, "computed_row": row}


def replay_row(policy, opportunity, projection_row, report, *, cutoff):
    """Recalculate the issued row from its retained admitted opening and native sample bands."""
    execution = report.get("conservative_run")
    require(type(execution) is dict and execution.get("status") == COMPUTED and execution.get("format") == RECEIPT
            and execution.get("computed_row") == projection_row
            and execution.get("target_utc_s") == opportunity["target_utc_s"],
            "SCI_RSI_ISSUE_RESERVOIR_PROJECTION")
    method = execution.get("method_contract")
    require(type(method) is dict and method.get("format") == METHOD
            and is_pin(policy.get("conservative_regime_sha256"))
            and execution.get("regime_sha256") == policy["conservative_regime_sha256"] == regime_identity(method)
            and execution.get("method_sha256") == raw_digest(canonical(method))
            and tuple(method.get(key) for key in ("operator", "location", "unit", "sampling")) ==
                (policy["operator_sha256"], policy["location"], policy["unit"], policy["sampling"]),
            "SCI_RSI_ISSUE_RESERVOIR_METHOD")
    area = AreaMap.from_wire(execution.get("area"))
    area_raw = canonical({"format": AREA_ORIGINAL, "map": area.wire()})
    area_reads = [entry for entry in report["input_reads"] if entry["node"] == method["map_dataset"]]
    require(len(area_reads) == 1 and area_reads[0]["original"] == raw_digest(area_raw),
            "SCI_RSI_ISSUE_RESERVOIR_AREA")
    traces = report.get("traces")
    require(type(traces) is dict, "SCI_RSI_ISSUE_RESERVOIR_FORCING")
    mapped = []
    for result in report["coverage"]["product_outcomes"]:
        selected = result.get("area_mean")
        require(is_pin(selected), "SCI_RSI_ISSUE_RESERVOIR_FORCING")
        record = traces.get(selected)
        require(type(record) is dict and record.keys() == {"sample", "trace"} and type(record["sample"]) is dict,
                "SCI_RSI_ISSUE_RESERVOIR_FORCING")
        form = record["sample"]
        require(type(form.get("support")) is list and len(form["support"]) == 2
                and form["support"] == result["support_utc_s"] and type(form.get("ready")) is list
                and type(form.get("bounds")) is list and len(form["bounds"]) == 2
                and form.keys() == {"support", "location", "unit", "sampling", "bounds", "ready", "reason", "trace"},
                "SCI_RSI_ISSUE_RESERVOIR_FORCING")
        trace = Trace(canonical(record["trace"]))
        sample = Sample(Window(*form["support"]), form["location"], form["unit"], form["sampling"],
                        tuple(map(rational, form["bounds"])), ClockWindow.from_wire(form["ready"]), trace, form["reason"])
        require(sample.identity == selected and sample.wire() == form, "SCI_RSI_ISSUE_RESERVOIR_FORCING")
        mapped.append(sample)
    run = {key: execution[key] for key in ("method_contract", "method_sha256", "regime_sha256", "target_utc_s")}
    exact = propagate(run, report["opening_state"], mapped, area.wire(), cutoff=cutoff)
    require(exact == execution, "SCI_RSI_ISSUE_RESERVOIR_PROJECTION")
    return {"method_sha256": execution["method_sha256"], "regime_sha256": execution["regime_sha256"],
            "projection_sha256": projection_row["producer_row_sha256"], "claim_sha256": method["claim"]}
