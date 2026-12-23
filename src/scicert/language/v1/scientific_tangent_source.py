"""Lower a model's scalar expressions into one differentiable, source-bound graph."""

from fractions import Fraction

from .ast import export
from .checker import Checker
from .exact_wire import parse_rational
from .scientific_support import _unit_text
from .scientific_tangent_terms import OpenRule, SCALAR, Terms


class Expressions:
    def __init__(self, block, model, ordinary, origins):
        self.block = block
        self.ports = {p["name"]: p for p in model["ports"]}
        self.members = {p["name"]: p for p in block["members"] if p.kind != "property"}
        self.ordinary = ordinary
        self.origins = origins
        self.root = block["name"]
        self.graph = Terms()
        self.cache = {}
        self.stack = set()
        self.assumptions = []
        self.inlined = []

    def at(self, node, owner):
        origin = self.origins[owner]
        return {"source_sha256": origin["source_sha256"], "span": export(node.span),
                "declaration": f"{origin['module']}@{origin['version']}.{origin['original_name']}"}

    def port(self, name):
        if name in self.cache:
            return self.cache[name]
        variable = self.ports[name]
        node = self.members[name]
        at = self.at(node, self.root)
        if not variable["unit"]:
            raise OpenRule("QUANTITY_PORT_REQUIRED", at)
        dim = tuple(variable["unit"]["dimension"])
        if variable["role"] == "output":
            if node["value"] is None:
                raise OpenRule("UNDEFINED_OUTPUT", at)
            root = self.expand(("output", name), node["value"], self.root, {}, 0)
            if self.graph.dim(root) != dim:
                raise OpenRule("OUTPUT_DIMENSION", at)
            self.inlined.append({"output": name, "term": root, "at": at,
                                 "binding": variable.get("component_use", {}).get("identity")})
        else:
            root = self.graph.variable(variable["role"], name, variable["contract_identity"], dim, at)
        self.cache[name] = root
        return root

    def expand(self, key, node, owner, env, depth):
        if key in self.stack or len(self.stack) >= 32:
            raise OpenRule("IMPLICIT_OR_RECURSIVE_CLOSURE", self.at(node, owner))
        self.stack.add(key)
        try:
            return self.expr(node, owner, env, depth + 1)
        finally:
            self.stack.remove(key)

    def call(self, node, owner, env, depth):
        at = self.at(node, owner)
        target = node["callee"]
        if target.kind != "name":
            raise OpenRule("DIRECT_PURE_CALL_REQUIRED", at)
        name = target["name"]
        if name in {"abs", "min", "max"}:
            raise OpenRule("THRESHOLD_NEEDS_SIDE_OR_ENCLOSURE", at)
        helper = self.ordinary.get(name)
        if (name in env or (owner == self.root and name in self.ports) or helper is None
                or helper.kind != "function" or helper["generics"] or helper["effects"] != ("pure",)):
            raise OpenRule("UNSUPPORTED_HELPER", at)
        params, args = helper["parameters"], node["arguments"]
        if len(params) != len(args) or any(arg["name"] is not None for arg in args):
            raise OpenRule("POSITIONAL_APPLICATION_REQUIRED", at)
        bindings = {p["name"]: self.expr(arg["value"], owner, env, depth + 1)
                    for p, arg in zip(params, args, strict=True)}
        declaration = self.at(helper, name)
        self.assumptions.append({"predicate": "component_domain_and_contract", "at": at,
                                 "callee": declaration, "arguments": bindings.copy()})
        body = helper["body"]
        if any(s.kind in {"if", "match"} for s in body):
            raise OpenRule("PIECEWISE_NEEDS_SIDE_OR_ENCLOSURE", declaration)
        if not body or body[-1].kind != "return" or any(s.kind != "let" for s in body[:-1]):
            raise OpenRule("UNSUPPORTED_CONTROL_FLOW", declaration)
        key = ("call", name)
        if key in self.stack or len(self.stack) >= 32:
            raise OpenRule("IMPLICIT_OR_RECURSIVE_CLOSURE", declaration)
        self.stack.add(key)
        try:
            for stmt in body[:-1]:
                bindings[stmt["name"]] = self.expr(stmt["value"], name, bindings, depth + 1)
            return self.expr(body[-1]["value"], name, bindings, depth + 1)
        finally:
            self.stack.remove(key)

    def expr(self, node, owner, env, depth=0):
        at = self.at(node, owner)
        g = self.graph
        g.tick(at)
        if depth > 64:
            raise OpenRule("SYMBOLIC_DEPTH_LIMIT", at)
        if node.kind in {"quantity", "number"}:
            text = node["text"]
            exponent = text.lower().partition("e")[2]
            if len(text) > 256 or (exponent and (len(exponent) > 6 or abs(int(exponent)) > 1024)):
                raise OpenRule("LITERAL_RANGE", at)
            value = Fraction(text)
            if node.kind == "number":
                return g.literal(value, SCALAR, at)
            chart = _unit_text(node["unit"], node)
            return g.literal(value * parse_rational(chart["scale"]), chart["dimension"], at)
        if node.kind == "name":
            name = node["name"]
            if name in env:
                return env[name]
            if owner == self.root and name in self.ports:
                return self.port(name)
            binding = self.ordinary.get(name)
            if binding is not None and binding.kind == "let":
                return self.expand(("let", name), binding["value"], name, {}, depth)
            raise OpenRule("UNAVAILABLE_SCALAR", at)
        if node.kind == "call":
            return self.call(node, owner, env, depth)
        if node.kind == "unary" and node["op"] in {"+", "-"}:
            root = self.expr(node["operand"], owner, env, depth + 1)
            return root if node["op"] == "+" else g.combine("*", g.literal(-1, SCALAR, at), root, at)
        if node.kind == "binary" and node["op"] in {"+", "-", "*", "/", "^"}:
            a = self.expr(node["left"], owner, env, depth + 1)
            if node["op"] == "^":
                return g.power(a, Checker.constant_integer(node["right"]), at)
            return g.combine(node["op"], a, self.expr(node["right"], owner, env, depth + 1), at)
        if node.kind in {"conditional", "if", "match"}:
            raise OpenRule("PIECEWISE_NEEDS_SIDE_OR_ENCLOSURE", at)
        raise OpenRule("UNSUPPORTED_SCALAR_EXPRESSION", at)
