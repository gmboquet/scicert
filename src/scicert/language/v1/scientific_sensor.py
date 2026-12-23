"""Compile and evaluate bounded scalar instrument response on declared supports."""

from fractions import Fraction

from scicert.core.errors import require

from .ast import LanguageError
from .compiler import digest
from .exact_wire import format_rational, parse_rational
from .modules import _expression_path
from .scientific_support import _coordinate, _factor, _pair, elements, fields, label, need, unit
from .studies.instrument import parse_calibration, read_sensor, validate_calibration
from .types import unit_info


FORMAT = "scicert-scientific-sensor/1"
_SECONDS = list(unit_info("s")[0])
_QUALITY = {"detected", "below_detection", "above_detection", "saturated_low", "saturated_high", "missing"}


def _seconds(node):
    return _coordinate(node, _SECONDS)


def _clock_bounds(clock):
    return tuple(map(parse_rational, clock["seconds"]))


def _wire(values):
    return [format_rational(value) for value in values]


def _contains(outer, lower, upper, closed):
    a, b = _clock_bounds(outer)
    endpoints = outer["endpoints"]
    return (a <= lower <= upper <= b
            and (a != lower or not closed[0] or endpoints in {"closed", "left_closed"})
            and (b != upper or not closed[1] or endpoints in {"closed", "right_closed"}))


def _timing(node, clock, model_clock):
    options = fields(node, {"kernel", "delay"}, {"period"})
    need(clock["kind"] in {"point", "interval"} and model_clock["kind"] in {"point", "interval"},
         "SENSOR_CLOCK", "both measurement and model need exact timestamp support", node)
    need((clock["clock"], clock["epoch"]) == (model_clock["clock"], model_clock["epoch"]),
         "SENSOR_CLOCK", "sensor and model clocks must share the time reference and epoch", node)
    start, stop = _clock_bounds(clock)
    period = None
    need(("period" in options) == (clock["kind"] == "interval"), "SENSOR_CLOCK",
         "a sampled time interval needs a positive cadence and an instant needs none", node)
    if "period" in options:
        period = _seconds(options["period"])
        need(period > 0 and ((stop - start) / period).denominator == 1, "SENSOR_CLOCK",
             "cadence must divide the declared sampling lattice", options["period"])
        ticks = int((stop - start) / period) + 1
        ticks -= int(clock["endpoints"] in {"open", "right_closed"}) + int(clock["endpoints"] in {"open", "left_closed"})
        need(ticks > 0, "SENSOR_CLOCK", "clock support contains no scheduled sample", options["period"])
    pieces = response_kernel(options["kernel"])
    lag_low, lag_high = _pair(options["delay"], _seconds)
    need(lag_low >= 0, "SENSOR_CLOCK", "receipt delay must be nonnegative", options["delay"])
    starts = clock["endpoints"] in {"closed", "left_closed"}
    stops = clock["endpoints"] in {"closed", "right_closed"}
    if period is not None:
        start += 0 if starts else period
        stop -= 0 if stops else period
    physical = start + pieces[0][0], stop + pieces[-1][1]
    point_response = pieces[0][0] == pieces[-1][1]
    need(_contains(model_clock, *physical, (point_response, point_response))
         and (point_response or model_clock["kind"] == "interval"),
         "SENSOR_SUPPORT", "modeled time support must cover every physical kernel sample", options["kernel"])
    return {"clock": clock, "period_s": None if period is None else format_rational(period),
            "delay_s": _wire((lag_low, lag_high)), "sample_extent_s": _wire((start, stop)),
            "physical_extent_s": _wire(physical),
            "pieces": [{"relative_s": _wire((left, right)), "mass": format_rational(mass)}
                       for left, right, mass in pieces]}


def response_kernel(node):
    """Lower an instant or exact normalized causal response over interval means."""
    if node.kind == "string":
        need(label(node) == "instant", "SENSOR_KERNEL", "select an instant or a positive normalized kernel", node)
        return [(Fraction(0), Fraction(0), Fraction(1))]
    entries = elements(node)
    need(1 <= len(entries) <= 64, "SENSOR_KERNEL", "admit one to sixty-four kernel pieces", node)
    result = []
    for entry in entries:
        item = fields(entry, {"relative", "mass"})
        start, stop = _pair(item["relative"], _seconds)
        mass = _factor(item["mass"])
        need(start < stop <= 0 and (not result or result[-1][1] <= start) and mass > 0,
             "SENSOR_KERNEL", "kernel pieces must be ordered, disjoint, causal and positive", entry)
        result.append((start, stop, mass))
    need(sum(item[2] for item in result) == 1, "SENSOR_KERNEL", "kernel masses must sum exactly to one", node)
    return result


def _orientation(node, chart):
    if node.kind == "string":
        need(label(node) == "scalar", "SENSOR_SUPPORT", "select scalar or a signed physical axis", node)
        return {"kind": "scalar", "sign_to_sensor": 1}
    spec = fields(node, {"axis", "direction"})
    axis, direction = label(spec["axis"]), label(spec["direction"])
    selected = next((item for item in chart.get("axes", ()) if item["id"] == axis), None)
    need(chart["kind"] == "cartesian" and selected is not None and direction in {"positive", "negative"},
         "SENSOR_SUPPORT", "a directional sensor needs a named Cartesian axis and sign", node)
    return {"kind": "axis_component", "native_axis": axis, "basis": selected["basis"],
            "sign_to_sensor": 1 if direction == "positive" else -1,
            "target_component_assumption": "target_in_positive_native_axis_direction"}


def _registered_source(node, rows, kinds):
    path = _expression_path(node)
    row = rows.get(path[0], {}) if path and len(path) == 1 else {}
    original = row.get("source_contract")
    need(row.get("category") == "dataset" and original is not None and row["data_role"] == "calibration"
         and set(row["effective_roles"]) <= {"calibration", "training", "issue"} and original["kind"] in kinds,
         "SENSOR_CALIBRATION", "select a version-bound calibration original in the proper role", node)
    return {"dataset": row["identity"], "original": original["original"], "family": original["family"],
            "validity": row["dataset"]["time"]}


def _error_terms(node, standards, rows, errors, dimension):
    result = {}
    registered = []
    entries = elements(standards)
    need(1 <= len(entries) <= 32, "SENSOR_CALIBRATION", "declare one to thirty-two reference standards", standards)
    for entry in entries:
        fields_ = fields(entry, {"source", "error"})
        original = _registered_source(fields_["source"], rows, {"observation", "configuration"})
        identity = original["family"]
        need(identity not in result, "SENSOR_ERROR", "declare one joint bound per standard family", fields_["source"])
        result[identity] = _wire(_pair(fields_["error"], lambda value: _coordinate(value, dimension)))
        registered.append(original)
    for item in errors:
        chart = item["unit"]
        scope = item["support"]
        key = item["source"]
        need(chart["dimension"] == dimension and item["category"] == "measurement"
             and scope == {"kind": "string", "fields": {"value": "measurement"}},
             "SENSOR_ERROR", "sensor errors must bound the measured quantity on its exact support", node)
        need(key not in result, "SENSOR_ERROR", "declare each shared error source once per measurement", node)
        bounds = item["bounds"]
        scale = parse_rational(chart["scale"])
        result[key] = None if bounds is None else _wire(parse_rational(value) * scale for value in bounds)
    return registered, result


def _instrument(node, raw_node, measured_unit):
    fields_ = {entry["name"]: entry["value"] for entry in node["members"]} if node.kind == "record_value" else {}
    need(bool(fields_) and len(fields_) == len(node["members"]) and "raw_unit" not in fields_,
         "SENSOR_CALIBRATION", "declare one exact instrument curve and put its raw unit on the response", node)
    raw = unit(raw_node)
    try:
        spec = parse_calibration({**fields_, "raw_unit": raw_node}, tuple(measured_unit["dimension"]),
                                 lambda term, dimensions: _coordinate(term, list(dimensions)),
                                 tuple(raw["dimension"]))
        knots = validate_calibration(spec)
    except ValueError as exc:
        raise LanguageError("SCI_RSI_SENSOR_CALIBRATION", str(exc), node.span) from exc
    need(knots[0][0] <= spec["minimum"] < spec["maximum"] <= knots[-1][0], "SENSOR_CALIBRATION",
         "calibration knots must cover the declared operating range", node)
    values = {key: format_rational(value) for key, value in spec.items() if key not in {"raw_unit", "curve"}}
    if "curve" in spec:
        values["curve"] = [{key: format_rational(value) for key, value in row.items()} for row in spec["curve"]]
    return raw, spec, values


def _validity(asset, clock, lower, upper):
    validity = asset["validity"]
    return (validity["kind"] in {"interval", "point"}
            and (validity["clock"], validity["epoch"]) == (clock["clock"], clock["epoch"])
            and _contains(validity, lower, upper, (True, True)))


def _saturation(node, rows, measured):
    sides = ("low", "high")
    if node.kind == "string":
        need(label(node) == "open", "SENSOR_CENSORING", "declare open tails or a supported physical tail bound", node)
        return dict.fromkeys(sides)
    options = fields(node, set(sides))
    result = {}
    for side in sides:
        term = options[side]
        if term.kind == "string":
            need(label(term) == "open", "SENSOR_CENSORING", "unknown tails must remain open", term)
            result[side] = None
            continue
        entry = fields(term, {"source", "physical"})
        source = _registered_source(entry["source"], rows, {"configuration"})
        origin = rows[_expression_path(entry["source"])[0]]["dataset"]["measurement"]
        dimension = measured["unit"]["dimension"]
        view = measured["support"]
        need(origin is not None and origin["unit"]["dimension"] == dimension
             and all(origin["support"][key] == view[key] for key in ("frame", "space")),
             "SENSOR_CENSORING", "a saturation bound must cover the measured quantity and footprint", entry["source"])
        result[side] = {**source, "bounds_si": _wire(_pair(entry["physical"], lambda item: _coordinate(item, dimension)))}
    return result


def lower_sensor(props, rows, measured, port, errors):
    """Bind support, response, calibration identity and dependent uncertainties."""
    need(port is not None and port["unit"] is not None and "response" in props and "censoring" in props,
         "SENSOR_SUPPORT", "a calibrated sensor requires a typed port, response and censoring", props["operator"])
    target = port["support"]
    view = measured["support"]
    chart, footprint = view["frame"], view["space"]
    need(chart is not None and chart == target["frame"] and footprint == target["space"]
         and (footprint["kind"] == "scalar" or "index" in footprint or "point" in footprint),
         "SENSOR_SUPPORT", "sensor location and footprint must match the modeled value on a concrete support", props["footprint"])
    dimension = measured["unit"]["dimension"]
    need(port["unit"]["dimension"] == dimension, "SENSOR_SUPPORT",
         "sensor output and modeled value have different dimensions", props["operator"])
    response = fields(props["response"], {"orientation", "timing", "raw_unit", "instrument", "standards"})
    geometry = _orientation(response["orientation"], chart)
    timing = _timing(response["timing"], view["time"], target["time"])
    original = _registered_source(props["calibration"], rows, {"configuration"})
    raw, spec, values = _instrument(response["instrument"], response["raw_unit"], measured["unit"])
    standards, terms = _error_terms(props["error"], response["standards"], rows, errors, dimension)
    need(original["family"] not in {standard["family"] for standard in standards},
         "SENSOR_CALIBRATION", "the curve original and reference standards require distinct acquisition families", props["calibration"])
    limits = fields(props["censoring"], {"detection", "saturation"})
    low, high = _pair(limits["detection"], lambda item: _coordinate(item, raw["dimension"]))
    need(spec["minimum"] <= low < high <= spec["maximum"], "SENSOR_CENSORING",
         "the detection interval must lie within the operating range", limits["detection"])
    saturation = _saturation(limits["saturation"], rows, measured)
    physical = tuple(map(parse_rational, timing["physical_extent_s"]))
    _, final_label = map(parse_rational, timing["sample_extent_s"])
    start, end = spec["calibrated_at"], spec["valid_until"]
    reference_coverage = (_validity(original, view["time"], start, end)
                          and all(_validity(standard, view["time"], start, start) for standard in standards))
    covered = reference_coverage and start <= physical[0] and final_label <= end
    body = {"format": FORMAT, "support": view, "source_port": port["contract_identity"], "unit": measured["unit"],
            "orientation": geometry, "timing": timing, "raw_unit": raw, "instrument_si": values,
            "calibration": original, "standards": standards, "shared_error_si": terms,
            "detection_si": _wire((low, high)), "saturation": saturation, "missing": "ABSENT",
            "declared_reference_coverage": reference_coverage,
            "calibration_validity": "DECLARED_COVERAGE" if covered else "OPEN_CALIBRATION_VALIDITY",
            "status": "OPEN_ADOPTION"}
    return {**body, "identity": digest(body)}


def _sample(contract, label):
    timing = contract["timing"]
    clock = timing["clock"]
    require(type(label) is Fraction and _contains(clock, label, label, (True, True)), "SCI_RSI_SENSOR_CLOCK")
    start, _ = _clock_bounds(clock)
    period = timing["period_s"]
    require(period is None or ((label - start) / parse_rational(period)).denominator == 1, "SCI_RSI_SENSOR_CLOCK")
    return [(label + parse_rational(piece["relative_s"][0]), label + parse_rational(piece["relative_s"][1]),
             parse_rational(piece["mass"])) for piece in timing["pieces"]]


def project_sensor(contract, label, model_piece_bounds):
    """Combine exact per-piece model mean bands in the instrument orientation."""
    pieces = _sample(contract, label)
    supports = {(start, end) for start, end, _ in pieces}
    require(type(model_piece_bounds) is dict and model_piece_bounds.keys() == supports, "SCI_RSI_SENSOR_KERNEL_ROSTER")
    if any(model_piece_bounds[piece] is None for piece in supports):
        return None
    for band in model_piece_bounds.values():
        require(type(band) is tuple and len(band) == 2 and all(type(value) is Fraction for value in band)
                and band[0] <= band[1], "SCI_RSI_SENSOR_MODEL_ENCLOSURE")
    sign = contract["orientation"]["sign_to_sensor"]
    return tuple(sorted(sign * sum(weight * model_piece_bounds[start, end][endpoint]
                                   for start, end, weight in pieces) for endpoint in (0, 1)))


def _read_instrument(contract):
    values = contract["instrument_si"]
    parsed = {key: parse_rational(value) for key, value in values.items() if key != "curve"}
    if "curve" in values:
        parsed["curve"] = [{key: parse_rational(value) for key, value in row.items()} for row in values["curve"]]
    return {**parsed, "raw_unit": contract["raw_unit"]["expression"]}


def enclose_sensor_reading(contract, label, quality, *, raw_si=None, cutoff=None):
    """Compute a conditional physical reading. Host custody must authorize any forecast input."""
    pieces = _sample(contract, label)
    require(type(quality) is str and quality in _QUALITY and ((type(raw_si) is Fraction) if quality == "detected" else raw_si is None)
            and (cutoff is None or type(cutoff) is Fraction), "SCI_RSI_SENSOR_READING")
    lag_lo, lag_hi = map(parse_rational, contract["timing"]["delay_s"])
    earliest, latest = label + lag_lo, label + lag_hi
    result = {"instrument": contract["identity"], "sample_s": format_rational(label), "bounds_si": None,
              "quality": quality, "declared_availability_s": _wire((earliest, latest)), "adoption": contract["status"],
              "shared_error_si": contract["shared_error_si"]}
    if quality == "missing":
        return {**result, "status": "ABSENT"}
    if cutoff is not None and latest > cutoff:
        return {**result, "status": "DECLARED_LATE" if earliest > cutoff else "OPEN_DECLARED_DELAY"}
    if quality.startswith("saturated"):
        tail = contract["saturation"][quality.removeprefix("saturated_")]
        if tail is None or not _validity(tail, contract["timing"]["clock"], pieces[0][0], label):
            return {**result, "status": "OPEN_SATURATION_TAIL"}
        return {**result, "status": "CONDITIONAL_SATURATION_ENCLOSURE", "bounds_si": tail["bounds_si"],
                "physical_bound_source": tail["original"]}
    spec = _read_instrument(contract)
    if (not contract["declared_reference_coverage"]
            or not spec["calibrated_at"] <= pieces[0][0] <= label <= spec["valid_until"]):
        return {**result, "status": "OPEN_CALIBRATION_VALIDITY"}
    low, high = map(parse_rational, contract["detection_si"])
    if quality == "detected":
        half = spec["resolution"] / 2
        if not low <= raw_si - half <= raw_si + half <= high:
            return {**result, "status": "OPEN_DETECTION_BIN"}
    else:
        # A censored code denotes an in-range analogue signal on this side
        # of the detection interval. An over-range code has a separate state.
        left, right = (spec["minimum"], low) if quality == "below_detection" else (high, spec["maximum"])
        raw_si = (left + right) / 2
        spec["resolution"] = right - left
    reading = read_sensor(spec, raw_si, label)
    base = reading["value"] - reading["radius"], reading["value"] + reading["radius"]
    shared = result["shared_error_si"].values()
    if quality == "detected":
        # The center cannot represent a one-sided code or a saturation tail.
        result["indicated_value_si"] = format_rational(reading["value"])
    result["instrument_bounds_si"] = _wire(base)
    result["instrument_components_si"] = {name: format_rational(value) for name, value in reading["components"].items()}
    if any(bounds is None for bounds in shared):
        return {**result, "status": "OPEN_SHARED_ERROR"}
    bounds = [value + sum(parse_rational(term[endpoint]) for term in shared) for endpoint, value in enumerate(base)]
    return {**result, "status": "CONDITIONAL_ENCLOSURE" if quality == "detected" else "CONDITIONAL_CENSORED_ENCLOSURE",
            "bounds_si": _wire(bounds)}
