"""Exact conditional outward spectra for supported diagonal Cartesian transport."""

from .ast import export
from .exact_wire import parse_rational
from .modules import _expression_path
from .scientific_schedule import ExactInterval, same_interval_clock, wire_bounds
from .scientific_support import _coordinate, elements, fields, label, need
from .types import unit_info


DIAGONAL_TRANSPORT = "diagonal_cartesian_transport"
SPEED_DIMENSION = list(unit_info("m/s")[0])


def _common_support(actual, model):
    return (all(actual[key] == model[key] for key in ("frame", "space"))
            and same_interval_clock(actual["time"], model["time"])
            and ExactInterval.read(actual["time"]).covers(ExactInterval.read(model["time"])))


def _coefficient(node, member, ports, parameters, model_support):
    selection = _expression_path(node)
    if selection is None:
        value = _coordinate(node, SPEED_DIMENSION)
        return {"kind": "literal", "value_si": wire_bounds((value, value))}
    need(len(selection) == 2 and selection[0] == member and selection[1] in parameters,
         "BOUNDARY_NORMAL_FORM_PARAMETER", "select a ranged speed parameter of the same model", node)
    name = selection[1]
    parameter = parameters[name]
    port = ports[name]
    need(port["unit"]["dimension"] == SPEED_DIMENSION and _common_support(parameter["support"], model_support),
         "BOUNDARY_NORMAL_FORM_PARAMETER", "parameter speed needs the physical unit and full model support", node)
    status = parameter["value_status"]
    need(status in {"SOURCE_LITERAL_IN_RANGE", "SOURCE_SCHEDULE_IN_RANGE"}, "BOUNDARY_NORMAL_FORM_PARAMETER",
         "a normal coefficient needs an exact source literal or owned parameter schedule", node)
    if status == "SOURCE_LITERAL_IN_RANGE":
        return {"kind": "parameter_literal", "parameter": parameter["port"], "value_si": parameter["value_si"]}
    return {"kind": "parameter_schedule", "parameter": parameter["port"],
            "schedule": parameter["schedule"]}


def lower_normal_forms(node, rows, participants):
    """Register one finite diagonal law per model whose spectrum is to be derived."""
    entries = elements(node)
    need(bool(entries), "BOUNDARY_NORMAL_FORM", "register at least one diagonal transport law", node)
    result = {}
    for entry in entries:
        spec = fields(entry, {"model", "kind", "component_basis", "axes"})
        selected = _expression_path(spec["model"])
        need(selected and len(selected) == 1 and selected[0] in participants and selected[0] not in result,
             "BOUNDARY_NORMAL_FORM", "select one method participant exactly once", spec["model"])
        member, = selected
        need(label(spec["kind"]) == DIAGONAL_TRANSPORT and label(spec["component_basis"]) == "positive_cartesian",
             "BOUNDARY_NORMAL_FORM", "declare diagonal speeds in the positive physical Cartesian basis", entry)
        item = rows[member]
        model = item["model"]
        support = model["space_time"]
        chart = support["frame"]
        need("boundary_contract" in model and chart["kind"] == "cartesian" and "index" in support["space"],
             "BOUNDARY_NORMAL_FORM", "diagonal transport requires a rectangular Cartesian boundary model", spec["model"])
        ports = {port["name"]: port for port in model["ports"]}
        states = {name: port for name, port in ports.items() if port["role"] == "state"}
        need(bool(states) and all(port["unit"] is not None and _common_support(port["support"], support)
                                  for port in states.values()),
             "BOUNDARY_NORMAL_FORM_STATE", "every mode needs a typed state on the full common model support", spec["model"])
        parameters = {row["port_name"]: row for row in model.get("parameter_contracts", ())}
        axes = {axis["id"]: axis for axis in chart["axes"]}
        declared_axes = {}
        for axis in elements(spec["axes"]):
            part = fields(axis, {"axis", "coefficients"})
            identifier = label(part["axis"])
            need(identifier in axes and identifier not in declared_axes, "BOUNDARY_NORMAL_FORM_AXIS",
                 "select each native chart axis once", part["axis"])
            coefficients = {}
            for field in elements(part["coefficients"]):
                coefficient = fields(field, {"state", "speed"})
                state = _expression_path(coefficient["state"])
                need(state and len(state) == 2 and state[0] == member and state[1] in states
                     and state[1] not in coefficients, "BOUNDARY_NORMAL_FORM_STATE",
                     "select each typed local state once per diagonal", coefficient["state"])
                name = state[1]
                coefficients[name] = {"state_port": states[name]["contract_identity"],
                                      **_coefficient(coefficient["speed"], member, ports, parameters, support),
                                      "at": export(field.span)}
            need(coefficients.keys() == states.keys(), "BOUNDARY_NORMAL_FORM_STATE",
                 "a full diagonal needs one transport coefficient per state", part["coefficients"])
            declared_axes[identifier] = {"axis": identifier, "cartesian_axis": axes[identifier]["basis"],
                                         "coefficients": coefficients}
        need(declared_axes.keys() == axes.keys(), "BOUNDARY_NORMAL_FORM_AXIS",
             "give every physical axis its own explicit diagonal", spec["axes"])
        result[member] = {"model": item["identity"], "kind": DIAGONAL_TRANSPORT, "component_basis": "positive_cartesian",
                          "frame": chart, "states": list(states), "axes": list(declared_axes.values()),
                          "physical_mapping": "OPEN_MODEL_NORMAL_FORM_RELATION", "at": export(entry.span)}
    return result


def outward_diagonal_slab(form, face, interval, node):
    """Project the declared physical diagonal onto one outward unit normal."""
    axis = next(axis for axis in form["axes"] if axis["cartesian_axis"] == face["outward_cartesian_axis"])
    sign = face["outward_cartesian_sign"]
    result = {}
    for state, entry in axis["coefficients"].items():
        if "schedule" in entry:
            active = [row for row in entry["schedule"] if ExactInterval.read(row["time"]).intersects(interval)]
            need(bool(active), "BOUNDARY_NORMAL_FORM_PARAMETER", "the speed source does not cover this slab", node)
            bands = [tuple(map(parse_rational, row["value_si"])) for row in active]
            source_band = min(lo for lo, _ in bands), max(hi for _, hi in bands)
        else:
            source_band = tuple(map(parse_rational, entry["value_si"]))
        bounds = tuple(sorted(sign * value for value in source_band))
        source = {key: entry[key] for key in ("state_port", "kind", "at")}
        if "parameter" in entry:
            source["parameter"] = entry["parameter"]
        result[state] = (bounds, {**source, "cartesian_axis": axis["cartesian_axis"], "outward_sign": sign,
                                  "cartesian_speed_m_s": wire_bounds(source_band)})
    return result
