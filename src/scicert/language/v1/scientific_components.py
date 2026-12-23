"""Independently checked scientific ports and their investigation call sites."""
from __future__ import annotations

from dataclasses import dataclass

from .ast import LanguageError, Node, export
from .checker import BUILTINS, Symbol
from .compiler import digest
from .investigation_forms import EXPRESSIONS, FORMS, LITERALS, arguments, literal, refs
from .question_identity import Context, _References, _normalize
from .scientific_support import DATUM_PLACEHOLDERS
from .types import BOOL, NUMERIC

FORMAT = "scicert-scientific-component/1"
OPERATIONS = frozenset({"law", "sensor", "observe", "allowance", "requirement"})
PROPERTIES = frozenset({"operation", "applies", "frame", "support", "missing",
                        "uncertainty", "authority", "requires"})
LIMIT = 100_000


def _need(value, code, message, node):
    if not value:
        raise LanguageError("COMPONENT_" + code, message, node.span)


def site(node, source):
    return {"source_sha256": source, "span": export(node.span)}


def related(error, node, source):
    places = getattr(error, "related", [])
    place = site(node, source)
    if place not in places and len(places) < 8:
        error.related = [*places, place]
    return error


def _rewrite(node, arguments):
    """Substitute simultaneously. The component expression language has no local binders."""
    if isinstance(node, Node):
        if node.kind == "name" and node["name"] in arguments:
            return arguments[node["name"]]
        return Node(node.kind, {k: _rewrite(v, arguments) for k, v in node.fields.items()}, node.span)
    if isinstance(node, tuple):
        return tuple(_rewrite(v, arguments) for v in node)
    return node


def _form(member, call):
    return Node("investigation_member", {"binding": member.get("binding"), "type": None,
                                         "value": call}, member.span)


def _literal(node, label):
    _need(node.kind == "string" and 0 < len(node["value"]) <= 128 and node["value"].strip() == node["value"],
          "CONTRACT", f"Give {label} a nonempty literal identifier", node)
    return node["value"]


def _define(checker, node, symbol, context):
    from .investigations import _check_expression, _coherent, _walk

    _need(symbol["original_name"] not in FORMS and symbol["original_name"] not in BUILTINS, "NAME", "A component cannot shadow a scientific form", node)
    _coherent(node)
    _need(1 <= len(node["parameters"]) <= 64, "PORT", "Declare one to 64 input ports", node)
    body = {}
    for member in node["members"]:
        key = member["name"]
        _need(member.kind == "property" and key in PROPERTIES and key not in body, "CONTRACT",
              f"Unexpected or repeated component property {key}", member)
        body[key] = member["value"]
    _need(set(body) == PROPERTIES, "CONTRACT", "Declare " + ", ".join(sorted(PROPERTIES - body.keys())), node)
    call = body["operation"]
    _need(call.kind == "call" and call["callee"].kind == "name" and call["callee"]["name"] in OPERATIONS,
          "FORM", "Select a law, sensor, observe, allowance or requirement operation", call)
    op, args = arguments(_form(node, call))

    def port_type(term):
        _coherent(term)
        typ = checker.resolve_type(term)
        checker.validate_type(typ, term)
        _need(typ.name in NUMERIC | {"Quantity", "Bool"}, "TYPE", "Use a scalar physical or Boolean port", term)
        return typ

    ports = {}
    for param in node["parameters"]:
        name = param["name"]
        _need(name not in ports and name not in BUILTINS, "PORT", f"Duplicate or reserved port {name}", param)
        ports[name] = port_type(param["type"])
    output = port_type(node["result"])
    _need((output == BOOL) == (op == "requirement"), "TYPE",
          "Only a requirement has a Boolean result. Other components carry physical values.", node["result"])
    labels = {k: _literal(body[k], k) for k in ("frame", "support", "missing", "uncertainty", "authority")}
    for key in ("frame", "support", "uncertainty"):
        _need(labels[key].casefold() not in DATUM_PLACEHOLDERS, "CONTRACT",
              f"Resolve the component's {key} before import", body[key])
    _need(labels["missing"] in ("open", "refuse"), "MISSING",
          "A missing original must remain open or refuse evaluation", body["missing"])
    roles = {"assessment", "fit"} if op in {"sensor", "observe"} else {"prediction"}
    _need(labels["authority"] in roles, "AUTHORITY", f"{op} needs one of {sorted(roles)}", body["authority"])
    required = body["requires"]
    _need(required.kind == "array" and 1 <= len(required["items"]) <= 32, "EVIDENCE",
          "Declare the original evidence prerequisites", required)
    requirements = [_literal(item, "evidence prerequisite") for item in required["items"]]
    _need(len(set(requirements)) == len(requirements), "EVIDENCE", "Repeated prerequisite", required)

    env = {key: Symbol(typ) for key, typ in ports.items()}
    uses, kinds = set(), {}
    linker = _References(context.module, context.symbols)
    linker.local.update({k: "$port_" + k for k in ports})

    def expression(expr, kind):
        _need(all(t.kind not in {"lambda", "match"} for t in _walk(expr)),
              "SCOPE", "Move local binders into a named pure helper", expr)
        used = checker.free_names(expr)
        _need(used <= ports.keys() | checker.declarations.keys() | BUILTINS,
              "SCOPE", "Declare every input as a port or a pure helper", expr)
        uses.update(used & ports.keys())
        return _check_expression(checker, expr, env, kind)

    literals, expressions = {}, {}
    for field, value in args.items():
        kind = FORMS[op].fields[field].lstrip("?")
        if kind in LITERALS:
            literals[field] = literal(op, field, kind, value)
        elif kind in EXPRESSIONS:
            actual = expressions[field] = expression(value, kind)
            if op in {"law", "allowance"}:
                _need(actual == output, "DIMENSION", f"{field} must return {output}, received {actual}", value)
        else:
            for port in refs(kind, value):
                _need(port in ports, "PORT", f"Declare {port} as an input port", value)
                _need(port not in kinds or kinds[port] == kind, "PORT", f"Conflicting uses of port {port}", value)
                kinds[port] = kind
                uses.add(port)
                if kind.startswith("@") or kind.endswith("Goal"):
                    _need(ports[port] == BOOL, "TYPE", "A decision or goal port must be Boolean", value)
                elif op in {"sensor", "observe", "allowance"}:
                    _need(ports[port] == output, "DIMENSION", "The measured quantity and result must agree", value)
    if op == "sensor":
        from .measurement_clock import response_spec
        response_spec(literals, args, output, expressions, node)
    if op == "allowance":
        from .investigation_requirements import _amount
        _amount(args["center"])
        _need(_amount(args["tolerance"]) >= 0, "TOLERANCE", "Use a nonnegative tolerance", args["tolerance"])
        _need(("shared" in args) == ("sensitivity" in args), "CONTRACT",
              "Pair a shared source with signed sensitivity", node)
        if "sensitivity" in args:
            _amount(args["sensitivity"])
    _need(uses == ports.keys(), "PORT", "Unused inputs cannot hide access. Remove " +
          ", ".join(sorted(ports.keys() - uses)), node)
    if op != "law":
        _need(not checker.free_names(body["applies"]) & ports.keys(), "APPLICABILITY",
              "A structural component cannot inspect values in its applicability condition", body["applies"])
    expression(body["applies"], "bool")
    model = {
        "format": FORMAT, "name": symbol["original_name"], "module": symbol["module"],
        "version": symbol["version"], "operation": op,
        "ports": {name: {"type": typ.export(), "kind": kinds.get(name, "value")} for name, typ in ports.items()},
        "result": output.export(), **labels, "requires": requirements,
        "applies": _normalize(linker.expression(body["applies"])),
        "arguments": {k: _normalize(linker.expression(v)) for k, v in args.items()},
    }
    model["helpers"] = context.closure(linker.used)
    report = {**model, "identity": digest(model), "source_sha256": symbol["source_sha256"],
              "span": symbol["span"], "port_spans": {p["name"]: export(p.span) for p in node["parameters"]},
              "property_spans": {k: export(value.span) for k, value in body.items()},
              "status": "OPEN", "execution_authorized": False}
    return Definition(report, node, body, ports, output, sum(1 for _ in _walk(node)))


@dataclass(frozen=True)
class Definition:
    report: dict
    node: Node
    body: dict
    ports: dict
    output: object
    work: int


def declarations(checker, resolution):
    """Check definitions before any application, even for an uncalled library."""
    pairs = [(n, s) for n, s in zip(resolution.module.declarations, resolution.lock["symbols"], strict=True)
             if n.get("category") == "component"]
    if not pairs:
        return {}
    for n in resolution.module.declarations:
        if n.kind != "scientific":
            from .investigations import _coherent
            _coherent(n)
        if n.kind in {"input", "foreign"} or n.kind == "function" and n["effects"] != ("pure",):
            _need(False, "EFFECT", "Components import only pure declarations and explicit ports", n)
    context = Context(resolution)
    result = {}
    for node, symbol in pairs:
        try:
            result[node["name"]] = _define(checker, node, symbol, context)
        except LanguageError as error:
            error.source_sha256 = symbol["source_sha256"]
            for block in resolution.module.declarations:
                if block.get("category") == "investigation":
                    for member in block["members"]:
                        if member["value"]["callee"].get("name") == node["name"]:
                            related(error, member, resolution.root.source_sha256)
            raise
    return result


def application(graph, member):
    """Return an expanded form and the independently bound scientific contract."""
    call = member["value"]
    callee = call["callee"]
    _need(callee.kind == "name", "REFERENCE", "Select a component from an explicitly imported module", callee)
    definition = graph.components.get(callee["name"])
    if definition is None:
        return member, None
    graph.component_work += definition.work
    _need(graph.component_work <= LIMIT, "LIMIT", "Too many expanded scientific operations", member)
    try:
        _need(member["type"] is None, "TYPE", "The component declares its result type", member)
        values = {}
        for arg in call["arguments"]:
            port = arg["name"]
            _need(port in definition.ports and port not in values, "PORT",
                  f"Select each declared port once. Unexpected or repeated port {port}", arg)
            _need(arg["value"].kind == "name", "PORT",
                  "Bind a named graph member or question decision to the port", arg)
            values[port] = arg["value"]
        _need(values.keys() == definition.ports.keys(), "PORT",
              "Supply " + ", ".join(sorted(definition.ports.keys() - values.keys())), member)
        operation = definition.body["operation"]
        args = tuple(_rewrite(arg, values) for arg in operation["arguments"])
        expanded = Node("call", {"callee": operation["callee"], "arguments": args}, call.span)
        return _form(member, expanded), Bound(definition, member, values)
    except LanguageError as error:
        error.source_sha256 = graph.module.source_sha256
        raise related(error, definition.node, definition.report["source_sha256"])


@dataclass(frozen=True)
class Bound:
    definition: Definition
    original: Node
    values: dict

    def annotate(self, graph, error):
        # Errors inside the expanded operation may carry library byte offsets.
        # Present an actual authored call site plus its independent definition.
        report = self.definition.report
        if error.span not in [value.span for value in self.values.values()]:
            error.span = self.original.span
        error.source_sha256 = graph.module.source_sha256
        error.args = (f"{error.code} at {error.span.line}:{error.span.column}: {error.message}",)
        return related(error, self.definition.node, report["source_sha256"])

    def check(self, graph, support, roles):
        report = self.definition.report
        for name, value in self.values.items():
            target = value["name"]
            kind = report["ports"][name]["kind"]
            if kind == "@decision":
                _need(target in graph.q and graph.q[target]["role"] == "decision", "DECISION",
                      "Supply a decision from this question", value)
                typ = BOOL
            else:
                _need(target in graph.rows, "PORT", f"Bind {name} to an upstream investigation member", value)
                typ = BOOL if graph.rows[target]["sort"] == "Goal" else graph.types.get(target)
            expected = self.definition.ports[name]
            _need(typ == expected, "DIMENSION", f"Port {name} requires {expected}, received {typ}", value)
        region = graph.rows.get(support["region"])
        _need(region is not None, "SUPPORT", "Bind the component to an explicit physical region", self.original)
        frame = graph.rows[region["fields"]["frame"]]["spatial"]["target_chart"]
        _need(frame["datum"] == report["frame"], "FRAME",
              f"Expected datum {report['frame']}, received {frame['datum']}. Supply a registered alignment.",
              self.original)
        _need(region["fields"]["support"] == report["support"], "SUPPORT",
              f"Expected {report['support']}, received {region['fields']['support']}", self.original)
        if report["operation"] == "observe":
            instrument = graph.args[self.original["binding"]["name"]]["sensor"]["name"]
            readings = graph.rows[instrument]["fields"]["readings"]
            roles = graph.rows[readings]["roles"]
        held = {"score", "confirm"}.intersection(roles)
        role = report["authority"]
        if role == "assessment":
            _need(held, "AUTHORITY", "A held assessment needs a score or confirmation reading", self.original)
        else:
            _need(not held and (role != "fit" or "fit" in roles), "AUTHORITY",
                  f"Originals do not admit {role} access", self.original)
        return {"definition": report["identity"], "name": report["name"], "module": report["module"],
                "version": report["version"], "authority": role,
                "ports": {key: value["name"] for key, value in self.values.items()},
                "missing": report["missing"], "uncertainty": report["uncertainty"],
                "applies": report["applies"], "applicability": "OPEN",
                "evidence": report["requires"], "execution_authorized": False}

    def sites(self):
        report = self.definition.report
        return {"source_sha256": report["source_sha256"], "span": report["span"],
                "parameters": report["port_spans"], "properties": report["property_spans"]}
