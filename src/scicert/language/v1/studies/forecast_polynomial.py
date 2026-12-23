"""Restrict a checked forecast's accepted path to exact SI polynomials.

Monomials are sorted tuples of symbolic port names, retaining duration,
weather and all opening stores until after the ledger identities are formed.
"""

from fractions import Fraction as Q

from ..modules import _expression_path
from ..types import unit_info


class OpenBound(Exception):
    """No applicable continuous error route for this otherwise typed source."""


def need(ok, reason):
    if not ok:
        raise OpenBound(reason)


def bounded(terms):
    result = {key: q for key, q in terms.items() if q}
    need(len(result) <= 128 and all(len(key) <= 8 and
         max(q.numerator.bit_length(), q.denominator.bit_length()) <= 4096
         for key, q in result.items()), "polynomial size, degree or arithmetic budget")
    return result


def constant(value):
    return bounded({(): Q(value)})


def add(*items):
    result = {}
    for item in items:
        for key, q in item.items():
            result[key] = result.get(key, 0) + q
    return bounded(result)


def scale(item, value):
    return bounded({key: q * value for key, q in item.items()})


def difference(left, right):
    return add(left, scale(right, -1))


def scalar(item):
    need(not set(item).difference({()}), "a constant is required")
    return item.get((), Q(0))


class Source:
    def __init__(self, checked):
        self.checked = checked
        self.nodes = {n["name"]: n for n in checked.module.declarations}
        self.remaining = 100_000

    def spend(self, work=1):
        self.remaining -= work
        need(self.remaining >= 0, "symbolic work budget")

    def multiply(self, p, q):
        self.spend(len(p) * len(q))
        result = {}
        for a, x in p.items():
            for b, y in q.items():
                key = tuple(sorted(a + b))
                result[key] = result.get(key, 0) + x * y
        return bounded(result)

    def arithmetic(self, op, left, right):
        if op in {"+", "-"}:
            return add(left, right) if op == "+" else difference(left, right)
        if op == "*":
            return self.multiply(left, right)
        if op == "/":
            q = scalar(right)
            need(q != 0, "zero symbolic denominator")
            return scale(left, 1 / q)
        if op == "^":
            n = scalar(right)
            need(n.denominator == 1 and 0 <= n <= 8, "power outside polynomial fragment")
            result = constant(1)
            for _ in range(int(n)):
                result = self.multiply(result, left)
            return result
        raise OpenBound("non-polynomial operation")

    def expr(self, n, env, depth=0):
        self.spend()
        need(depth < 96, "expression depth")
        def visit(child):
            return self.expr(child, env, depth + 1)
        if n.kind in {"quantity", "number"}:
            text = n["text"].lower()
            exponent = text.partition("e")[2] or "0"
            need(len(text) <= 1024 and len(exponent) <= 6 and abs(int(exponent)) <= 1000,
                 "literal arithmetic budget")
            return constant(Q(text) * (unit_info(n["unit"])[1] if n.kind == "quantity" else 1))
        if n.kind == "name":
            need(n["name"] in env, "external name in accepted law")
            return env[n["name"]]
        if n.kind == "field":
            record = visit(n["value"])
            need(n["name"] in record, "unresolved record field")
            return record[n["name"]]
        if n.kind == "binary":
            return self.arithmetic(n["op"], visit(n["left"]), visit(n["right"]))
        if n.kind == "unary" and n["op"] in {"+", "-"}:
            return scale(visit(n["operand"]), -1 if n["op"] == "-" else 1)
        need(n.kind == "call", f"unsupported {n.kind} on accepted path")
        path = _expression_path(n["callee"])
        need(path and all(a["name"] is None for a in n["arguments"]), "use direct positional calls")
        args = [a["value"] for a in n["arguments"]]
        if path == ("magnitude_in",):
            need(len(args) == 2 and args[1].kind == "string" and args[1]["value"] == "1",
                 "only dimensionless normalization supported")
            return visit(args[0])
        if path == ("Outcome", "Recorded"):
            return ("recorded", visit(args[0]))
        need(len(path) == 1, "unsupported call target")
        name, = path
        values = [visit(a) for a in args]
        if name in {"Transfers", "SegmentWitness", "Stores"}:
            order = self.checked.record_fields(self.checked.records[name])
            return dict(zip((key for key, _ in order), values, strict=True))
        fn = self.nodes.get(name)
        need(fn is not None and fn.kind == "function" and fn["effects"] == ("pure",), "opaque or effectful helper")
        local = dict(zip((p["name"] for p in fn["parameters"]), values, strict=True))
        body = fn["body"]
        need(body and body[-1].kind == "return", "no unique accepted return")
        for statement in body[:-1]:
            self.spend()
            if statement.kind == "if":
                branch = statement["then"]
                need(not statement["otherwise"] and len(branch) == 1 and branch[0].kind == "return"
                     and _expression_path(branch[0]["value"]) in {
                         ("Outcome", "InvalidDomain"), ("Outcome", "StepTooLong")},
                     "a branch can change the accepted update")
                continue
            need(statement.kind == "let", "mutable or branching law")
            local[statement["name"]] = self.expr(statement["value"], local, depth + 1)
        return self.expr(body[-1]["value"], local, depth + 1)

    def accepted(self, stores, parameters, weather):
        root = self.nodes["result"]["value"]
        need(root.kind == "call" and _expression_path(root["callee"]) == ("advance",)
             and [_expression_path(a["value"]) for a in root["arguments"]] ==
             [("opening",), ("selected",), ("forcing",)], "unbound forecast entry")
        tag, record = self.expr(root, {"opening": stores, "selected": parameters, "forcing": weather})
        need(tag == "recorded" and record["opening"] == stores and not record["residual"],
             "opening or reported residual identity is open")
        return record
