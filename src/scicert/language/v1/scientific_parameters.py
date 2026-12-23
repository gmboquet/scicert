"""Source-bound admissible parameter ranges and exact owned schedules."""

from dataclasses import dataclass
from fractions import Fraction

from .ast import LanguageError, Node, export
from .exact_wire import format_rational
from .modules import _expression_path, digest
from .questions import semantic_tree
from .scientific_schedule import ExactInterval, quantity_bounds, require_partition, same_interval_clock, segment_interval, wire_bounds
from .scientific_support import _coordinate, elements, fields, need


@dataclass(frozen=True)
class _ParameterSegment:
    span: ExactInterval
    clock: dict
    value: tuple[Fraction, Fraction]
    source: Node


def _admitted(value, admissible, name, node):
    need(admissible[0] <= value[0] <= value[1] <= admissible[1], "PARAMETER_RANGE",
         f"the declared value of {name} extends outside its admissible parameter range", node)


def _literal(initializer):
    if initializer.kind == "quantity":
        return initializer
    if initializer.kind == "unary" and initializer["op"] in {"+", "-"} and initializer["operand"].kind == "quantity":
        return initializer if initializer["op"] == "-" else initializer["operand"]
    return None


def _schedule(node, clock, span, dimension, admissible, name):
    schedule = []
    for raw in elements(node):
        segment = fields(raw, {"interval", "value"})
        timing, declared = segment_interval(segment["interval"], clock, span, "PARAMETER_TIME")
        value = quantity_bounds(segment["value"], dimension, "PARAMETER_RANGE")
        _admitted(value, admissible, name, segment["value"])
        schedule.append(_ParameterSegment(timing, declared, value, segment["value"]))
    require_partition(schedule, span, name, node, "PARAMETER")
    return [{"time": part.clock, "value_si": wire_bounds(part.value), "at": export(part.source.span)}
            for part in schedule]


def _configured_quantity(term, dimension, ordinary, origins, port_names):
    """Resolve only immutable quantity literals and linked constant aliases."""
    node = term
    seen, definitions, sources = set(), [], []
    while (path := _expression_path(node)) is not None:
        name = path[0]
        declaration = ordinary.get(name) if len(path) == 1 else None
        need(declaration is not None and declaration.kind == "let" and name not in seen
             and (node is not term or name not in port_names),
             "PARAMETER_CONFIGURATION", "select an immutable quantity constant with no recursive alias", term)
        seen.add(name)
        origin = origins[name]
        identity = f"{origin['module']}@{origin['version']}.{origin['original_name']}"
        definitions.append({"component": identity, "definition": digest(semantic_tree(declaration))})
        sources.append({"component": identity, "source_sha256": origin["source_sha256"], "span": origin["span"]})
        node = declaration["value"]
    literal = _literal(node)
    need(literal is not None, "PARAMETER_CONFIGURATION",
         "an exact parameter setting needs a quantity literal or an alias of one", term)
    try:
        value = _coordinate(literal, dimension)
    except LanguageError as error:
        if sources:
            error.source_sha256 = sources[-1]["source_sha256"]
        raise
    return value, {"term": semantic_tree(term), "definitions": definitions, "value_si": format_rational(value)}, sources


def _configure(spec, dimension, admissible, name, ordinary, origins, port_names):
    base = spec["default"]
    need(_expression_path(base) is not None, "PARAMETER_CONFIGURATION",
         "select a named source constant as the reusable default", base)
    default, default_binding, default_sources = _configured_quantity(base, dimension, ordinary, origins, port_names)
    _admitted((default, default), admissible, name, base)
    selected = default
    override_binding, override_sources = None, []
    if "override" in spec:
        requested = spec["override"]
        selected, override_binding, override_sources = _configured_quantity(requested, dimension, ordinary, origins, port_names)
        _admitted((selected, selected), admissible, name, requested)
    body = {"format": "scicert-parameter-configuration/1", "default": default_binding,
            "override": override_binding, "selection": "OVERRIDE" if override_binding else "DEFAULT"}
    return {"value_status": "SOURCE_LITERAL_IN_RANGE", "value_si": wire_bounds((selected, selected)),
            "configuration": {**body, "identity": digest(body),
                              "origins": {"default": default_sources, "override": override_sources}}}


def parameter_contracts(node, ports, scope, initializers, *, ordinary, origins):
    """Bind each declared parameter to explicit support and guard its value range."""
    roster = {name for name, port in ports.items() if port["role"] == "parameter"}
    records = {}
    model_time = scope["time"]
    need(not roster or model_time["kind"] == "interval", "PARAMETER_TIME",
         "typed parameter coverage needs an exact model time interval", node)
    for declaration in elements(node):
        spec = fields(declaration, {"port", "admissible"}, {"schedule", "default", "override"})
        selected = _expression_path(spec["port"])
        need(selected is not None and len(selected) == 1 and selected[0] in roster and selected[0] not in records,
             "PARAMETER_PORT", "select one declared model parameter exactly once", spec["port"])
        name, = selected
        port = ports[name]
        need(port["unit"] is not None, "PARAMETER_PORT", "parameter ranges need an explicit quantity unit", spec["port"])
        dimension = port["unit"]["dimension"]
        admissible = quantity_bounds(spec["admissible"], dimension, "PARAMETER_RANGE")
        own = port["support"]
        clock = own["time"]
        need(same_interval_clock(clock, model_time)
             and ExactInterval.read(clock).covers(ExactInterval.read(model_time)), "PARAMETER_TIME",
             "parameter time support must cover the model interval on its declared clock and epoch", spec["port"])
        same_space = own["space"] == scope["space"] and own["space"]["kind"] != "nominal"
        record = {
            "port_name": name, "support": own, "admissible_si": wire_bounds(admissible),
            "spatial_status": "COMMON_MODEL_SUPPORT" if same_space else "OPEN_PARAMETER_SPATIAL_APPLICABILITY",
            "at": export(declaration.span),
        }
        initializer = initializers.get(name)
        need("override" not in spec or "default" in spec, "PARAMETER_CONFIGURATION",
             "enroll the default before overriding it", declaration)
        if "default" in spec:
            need("schedule" not in spec and initializer is None, "PARAMETER_PRODUCER",
                 "select a default and optional override without a second parameter producer", declaration)
            record.update(_configure(spec, dimension, admissible, name, ordinary, origins, ports.keys()))
        elif "schedule" in spec:
            need(initializer is None, "PARAMETER_PRODUCER",
                 "an exact source schedule cannot replace a second parameter initializer", spec["schedule"])
            record["schedule"] = _schedule(spec["schedule"], clock, ExactInterval.read(clock), dimension, admissible, name)
            record["value_status"] = "SOURCE_SCHEDULE_IN_RANGE"
        elif initializer is None:
            record["value_status"] = "OPEN_PARAMETER_VALUE"
        else:
            lit = _literal(initializer)
            if lit is None:
                record["value_status"] = "OPEN_PARAMETER_RANGE"
            else:
                value = _coordinate(lit, dimension)
                _admitted((value, value), admissible, name, initializer)
                record.update(value_status="SOURCE_LITERAL_IN_RANGE", value_si=wire_bounds((value, value)))
            record["initializer_at"] = export(initializer.span)
        records[name] = record
    uncovered = roster - records.keys()
    need(not uncovered, "PARAMETER_UNCOVERED",
         "declare an admissible range for " + ", ".join(sorted(uncovered)), node)
    return records
