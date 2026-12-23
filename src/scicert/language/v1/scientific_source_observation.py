"""Source-defined affine observation of one authenticated native point reading."""

from fractions import Fraction

from scicert.campaign.scientific_provenance import ClockWindow, Source
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require
from scicert.numerics.rational import rational

from .exact_wire import format_rational, parse_rational
from .modules import _expression_path, digest
from .questions import semantic_tree
from .scientific_sensor import _contains
from .scientific_support import _bounded_decimal, _unit_text, budget, equal_support, fields, label, need
from .scientific_schedule import quantity_bounds, wire_bounds
from .studies.archive_support import open_prediction_archive
from .types import quantity_type

METHOD = "source_affine"
SOURCE_FORMAT = "source-point-observation/1"
ARCHIVE_FORMAT = "scicert-scientific-source-point-observation/1"
POINT_ORIGINAL = "scicert-point-reading-original/1"
CALIBRATION_ORIGINAL = "scicert-source-affine-calibration-original/1"


def _reduce(term, argument):
    """Reduce an already dimension-checked pure source return to exact SI coefficients."""
    if term.kind == "name" and term["name"] == argument:
        return Fraction(1), Fraction(0)
    if term.kind == "number":
        return Fraction(0), _bounded_decimal(term)
    if term.kind == "quantity":
        scale = parse_rational(_unit_text(term["unit"], term)["scale"])
        return Fraction(0), _bounded_decimal(term) * scale
    if term.kind == "unary" and term["op"] in {"+", "-"}:
        sign = -1 if term["op"] == "-" else 1
        gain, offset = _reduce(term["operand"], argument)
        return sign * gain, sign * offset
    need(term.kind == "binary" and term["op"] in {"+", "-", "*", "/"}, "SOURCE_OBSERVATION_EXPRESSION",
         "use one source return composed of the signal and exact quantity arithmetic", term)
    a, b = _reduce(term["left"], argument)
    c, d = _reduce(term["right"], argument)
    op = term["op"]
    if op == "+":
        pair = a + c, b + d
    elif op == "-":
        pair = a - c, b - d
    elif op == "*":
        need(not (a and c), "SOURCE_OBSERVATION_EXPRESSION", "an affine response cannot multiply two signal terms", term)
        pair = a * d + c * b, b * d
    else:
        need(not c and d, "SOURCE_OBSERVATION_EXPRESSION", "use a nonzero constant response denominator", term)
        pair = a / d, b / d
    need(all(max(x.numerator.bit_length(), x.denominator.bit_length()) <= 4096 for x in pair),
         "SOURCE_OBSERVATION_EXPRESSION", "exact response coefficients exceed the arithmetic bound", term)
    return pair


def _dataset(term, rows, *, role, kind):
    path = _expression_path(term)
    row = rows.get(path[0], {}) if path and len(path) == 1 else {}
    typed = row.get("source_contract")
    need(row.get("category") == "dataset" and row["data_role"] == role and typed is not None
         and typed["kind"] == kind, "SOURCE_OBSERVATION_ROLE", "select a typed original in the declared role", term)
    return row, Source.from_wire(typed)


def lower_source_observation(operator, props, rows, measured, port, errors, *, checker, ordinary, origins):
    """Bind one exact native observation, distinct calibration and typed function."""
    from .scientific_observation_comparison import _reference_accuracy

    spec = fields(operator, {"unit", "method", "function", "reading", "input_domain"})
    row, reading = _dataset(spec["reading"], rows, role="issue", kind="observation")
    calibration_row, calibration = _dataset(props["calibration"], rows, role="calibration", kind="configuration")
    need(reading.lineage.isdisjoint(calibration.lineage) and reading.consumer == calibration.consumer,
         "SOURCE_OBSERVATION_LINEAGE", "use disjoint acquisition lineages for the reading and calibration", spec["reading"])
    inbound = row["dataset"]["measurement"]
    view = measured["support"]
    clock = view["time"]
    footprint = view["space"]
    need(inbound is not None and inbound.get("sampling") == {"kind": "point"}
         and (footprint["kind"] == "scalar" or "point" in footprint or "index" in footprint)
         and all(inbound["support"][key] == view[key] for key in ("frame", "space", "time"))
         and (clock.get("clock"), clock.get("epoch"), clock["kind"]) == ("utc", "unix", "point")
         and clock["endpoints"] == "closed", "SOURCE_OBSERVATION_SUPPORT",
         "use a common concrete spatial support and exact UTC point for the instrument input and output", spec["reading"])
    stamp = parse_rational(clock["seconds"][0])
    basis_time = calibration_row["dataset"]["time"]
    need(stamp.denominator == 1 and 0 <= stamp < 2**63 and reading.event == ClockWindow(int(stamp), int(stamp))
         and calibration.validity is not None and calibration.validity.earliest <= stamp <= calibration.validity.latest
         and (basis_time.get("clock"), basis_time.get("epoch"), basis_time["kind"]) in {
             ("utc", "unix", "point"), ("utc", "unix", "interval")}
         and _contains(basis_time, stamp, stamp, (True, True)), "SOURCE_OBSERVATION_CLOCK",
         "match the sample acquisition and cover it with the declared calibration validity", spec["reading"])
    need(port is not None and port["unit"] is not None and
         all(port["unit"][key] == measured["unit"][key] for key in ("dimension", "scale")),
         "SOURCE_OBSERVATION_UNIT", "the observation result must use the targeted model value unit", operator)
    equal_support(port["support"], view, spec["reading"], "the response cannot change the model value support")
    path = _expression_path(spec["function"])
    fn = ordinary.get(path[0]) if path and len(path) == 1 else None
    need(fn is not None and fn.kind == "function", "SOURCE_OBSERVATION_FUNCTION",
         "select a version-resolved source function", spec["function"])
    signature = checker.signature(fn)
    source_unit, result_unit = inbound["unit"], measured["unit"]
    expected = ((quantity_type(tuple(source_unit["dimension"])),),
                quantity_type(tuple(result_unit["dimension"])), ("pure",))
    need(signature.name == "Function" and signature.args[:3] == expected and len(fn["body"]) == 1
         and fn["body"][0].kind == "return", "SOURCE_OBSERVATION_FUNCTION",
         "use one pure quantity argument, one typed quantity result and an affine return", spec["function"])
    gain, offset = _reduce(fn["body"][0]["value"], fn["parameters"][0]["name"])
    interval = quantity_bounds(spec["input_domain"], source_unit["dimension"], "SOURCE_OBSERVATION_DOMAIN")
    need(interval[0] < interval[1], "SOURCE_OBSERVATION_DOMAIN", "declare a nonempty response input interval", spec["input_domain"])
    origin = origins[path[0]]
    component = {"module": origin["module"], "version": origin["version"], "name": origin["original_name"],
                 "source_sha256": origin["source_sha256"], "definition_sha256": digest(semantic_tree(fn))}
    input_accuracy = _reference_accuracy(row["dataset"], spec["reading"])
    response_accuracy = _reference_accuracy({"measurement": measured, "uncertainty": errors}, operator)
    physical = {"input": inbound, "output": measured, "sample_utc_s": int(stamp)}
    response = {"component": component, "physical_sha256": raw_digest(canonical(physical)),
                "gain_si": format_rational(gain), "offset_si": format_rational(offset),
                "input_domain_si": wire_bounds(interval), "response_accuracy": response_accuracy}
    return {"format": ARCHIVE_FORMAT, "reading": row["identity"], "calibration": calibration_row["identity"],
            "physical": physical, "response": response, "input_accuracy": input_accuracy,
            "response_sha256": raw_digest(canonical(response))}


def lower_source_archive(node, rows, cutoff, observables):
    spec = fields(node, {"format", "observation", "issue_utc_s"})
    path = _expression_path(spec["observation"])
    row = rows.get(path[0], {}) if path and len(path) == 1 else {}
    operator = row.get("observation", {}).get("source_response")
    need(operator is not None and row["identity"] in observables, "SOURCE_OBSERVATION_ARCHIVE",
         "select an authored source response enrolled by this experiment", spec["observation"])
    issue = budget(spec["issue_utc_s"])
    need(cutoff is not None and operator["physical"]["sample_utc_s"] <= cutoff <= issue, "SOURCE_OBSERVATION_CLOCK",
         "finish the point observation before the declared forecast cutoff and issue", spec["issue_utc_s"])
    return {"format": ARCHIVE_FORMAT, "status": "OPEN_CUSTODY", "cutoff_utc_s": cutoff, "issue_utc_s": issue,
            "observation": row["identity"], "dependencies": [row["identity"]]}


def calibration_subject(operator):
    """The original calibration states the same scoped response and error law."""
    response = operator["response"]
    function = {key: value for key, value in response["component"].items() if key != "source_sha256"}
    return {"format": CALIBRATION_ORIGINAL, "response": {**response, "component": function}}


def reading_subject(operator):
    """Describe the exact measured point, unit and native uncertainty to be carried by its original."""
    physical = operator["physical"]
    return {"format": POINT_ORIGINAL, "measurement_sha256": raw_digest(canonical(physical["input"])),
            "sample_utc_s": physical["sample_utc_s"], "unit": physical["input"]["unit"]["expression"],
            "accuracy_sha256": raw_digest(canonical(operator["input_accuracy"]))}


def _correction(accuracy):
    if accuracy["status"] != "DECLARED_ERROR_TERMS":
        return None
    terms = accuracy["terms_si"].values()
    return tuple(sum(parse_rational(term[side]) for term in terms) for side in (0, 1))


def execute_source_observation(reader, operator, nodes, *, cutoff):
    calibration_node, reading_node = operator["calibration"], operator["reading"]
    sources = {key: Source.from_wire(nodes[key]["source_contract"]) for key in (calibration_node, reading_node)}
    calibration = open_prediction_archive(reader, calibration_node, sources[calibration_node], cutoff=cutoff)
    require(calibration.raw == canonical(calibration_subject(operator)), "SCI_RSI_SOURCE_OBSERVATION_CALIBRATION")
    reading = open_prediction_archive(reader, reading_node, sources[reading_node], cutoff=cutoff)
    original = decode(reading.raw)
    subject = reading_subject(operator)
    require(type(original) is dict and original.keys() == subject.keys() | {"bounds"}
            and canonical(original) == reading.raw and all(original[key] == value for key, value in subject.items()),
            "SCI_RSI_SOURCE_OBSERVATION_READING")
    response = operator["response"]
    result = {"operator_sha256": operator["response_sha256"], "physical": operator["physical"],
              "component": response["component"], "reading": reading.wire(), "calibration": calibration.wire(),
              "measurement_adoption": "OPEN", "bounds_si": None}
    band = original["bounds"]
    if band is None:
        return {**result, "status": "ABSENT_READING"}
    require(type(band) is list and len(band) == 2, "SCI_RSI_SOURCE_OBSERVATION_BOUNDS")
    low, high = map(rational, band)
    require(low <= high, "SCI_RSI_SOURCE_OBSERVATION_BOUNDS")
    input_error = _correction(operator["input_accuracy"])
    output_error = _correction(response["response_accuracy"])
    if input_error is None or output_error is None:
        return {**result, "status": "OPEN_MEASUREMENT_ERROR"}
    scale = parse_rational(operator["physical"]["input"]["unit"]["scale"])
    low, high = low * scale + input_error[0], high * scale + input_error[1]
    lower, upper = map(parse_rational, response["input_domain_si"])
    if not lower <= low <= high <= upper:
        return {**result, "status": "OPEN_RESPONSE_DOMAIN"}
    gain, offset = (parse_rational(response[key]) for key in ("gain_si", "offset_si"))
    low, high = sorted((gain * low + offset, gain * high + offset))
    return {**result, "status": "AUTHENTICATED_CONDITIONAL_OBSERVATION",
            "bounds_si": [format_rational(low + output_error[0]), format_rational(high + output_error[1])]}
