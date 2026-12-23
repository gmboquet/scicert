"""Integer difference constraints over checked source. Unknown syntax stays open."""
from __future__ import annotations

from fractions import Fraction

from .question_support import need


class Unresolved(Exception):
    """A bounded search stopped without excluding the remaining possibilities."""


class Work:
    def __init__(self, units):
        self.limit = min(100_000, units)
        self.used = 0

    def spend(self, units=1):
        if units > self.limit - self.used:
            self.used = self.limit
            raise Unresolved("EXHAUSTED")
        self.used += units


def _cycle_or_assignment(edges, work):
    """For x - y <= c relax from y to x. An empty name denotes the zero anchor."""
    vertices = {""}
    for x, y, _, _ in edges:
        vertices.update((x, y))
    distances = dict.fromkeys(vertices, 0)
    predecessor = {}
    for _ in vertices:
        last = None
        for edge in edges:
            work.spend()
            x, y, c, _ = edge
            if distances[x] > distances[y] + c:
                distances[x] = distances[y] + c
                predecessor[x] = edge
                last = x
        if last is None:
            return {k: v - distances[""] for k, v in distances.items() if k}, None
    for _ in vertices:
        work.spend()
        last = predecessor[last][1]
    cycle, start = [], last
    while True:
        work.spend()
        edge = predecessor[last]
        cycle.append(edge)
        last = edge[1]
        if last == start:
            break
        need(len(cycle) < len(vertices), "CYCLE_CERTIFICATE", "invalid predecessor chain")
    # Check the certificate against the actual branch, independently of
    # the potential values. Summing the rows must give 0 <= negative.
    work.spend(len(edges) + len(cycle))
    original = set(edges)
    total = sum(edge[2] for edge in cycle)
    need(total < 0 and all(row in original and row[1] == cycle[(i + 1) % len(cycle)][0]
                           for i, row in enumerate(cycle)),
         "CYCLE_CERTIFICATE", "difference constraints do not cancel")
    return None, {"sum": total, "cycle": [list(row) for row in cycle]}


INVERSE = {"<=": ">", ">=": "<", "<": ">=", ">": "<=", "==": "!=", "!=": "=="}
SWAP = {"<=": ">=", ">=": "<=", "<": ">", ">": "<"}


class Branches:
    """Compile a Boolean formula into a bounded disjunction of conjunctions."""

    def __init__(self, review, work, parent):
        self.work, self.parent = work, parent
        decls = review._checked.module.declarations
        work.spend(len(decls))
        self.lets = {d["name"]: d["value"] for d in decls if d.kind == "let"}
        self.values, self.variables = review._inputs, review._unknowns
        self.types = review._checked.input_types

    def combine(self, a, b, conjunction):
        if not conjunction:
            self.work.spend(len(a) + len(b))
            return a + b
        product = []
        for left in a:
            for right in b:
                self.work.spend(1 + len(left) + len(right))
                product.append(left + right)
        return product

    def expand(self, node, label):
        seen = set()
        self.work.spend()
        while node.kind == "name" and node["name"] in self.lets:
            name = node["name"]
            self.work.spend()
            if name in seen or (name == self.parent and label != self.parent):
                raise Unresolved("CIRCULAR")
            node = self.lets[name]
            seen.add(name)
        return node

    def term(self, node, label):
        node = self.expand(node, label)
        if node.kind == "number" and node["text"].isdigit() and len(node["text"]) <= 256:
            return "", int(node["text"])
        if node.kind == "name":
            name = node["name"]
            if name in self.variables and self.types[name].name == "Integer":
                return name, 0
            value = self.values.get(name)
            if (self.types.get(name) and self.types[name].name == "Integer" and type(value) is Fraction
                    and value.denominator == 1 and value.numerator.bit_length() <= 1024):
                return "", int(value)
        if node.kind == "unary" and node["op"] in {"+", "-"}:
            x, a = self.term(node["operand"], label)
            if node["op"] == "+" or not x:
                return x, a if node["op"] == "+" else -a
        if node.kind == "binary" and node["op"] in {"+", "-"}:
            x, a = self.term(node["left"], label)
            y, b = self.term(node["right"], label)
            if not y:
                return x, a + b if node["op"] == "+" else a - b
            if not x and node["op"] == "+":
                return y, a + b
        raise Unresolved("UNSUPPORTED_INTEGER_TERM")

    def compare(self, left, op, right, label):
        left, right = self.expand(left, label), self.expand(right, label)
        if op in {"==", "!="}:
            a, b = ("<=", ">=") if op == "==" else ("<", ">")
            return self.combine(self.compare(left, a, right, label), self.compare(left, b, right, label),
                                op == "==")
        if left.kind != "call" and right.kind == "call":
            return self.compare(right, SWAP[op], left, label)
        if left.kind == "call":
            callee, args = left["callee"], left["arguments"]
            if (callee.kind != "name" or callee["name"] not in {"min", "max"} or len(args) != 1
                    or args[0]["value"].kind != "array" or not args[0]["value"]["items"]):
                raise Unresolved("UNSUPPORTED_CALL")
            conjunction = (callee["name"] == "max") == (op in {"<", "<="})
            result = [[]] if conjunction else []
            for member in args[0]["value"]["items"]:
                part = self.compare(member, op, right, label)
                result = self.combine(result, part, conjunction)
            return result
        x, a = self.term(left, label)
        y, b = self.term(right, label)
        if op in {">", ">="}:
            x, y, a, b = y, x, b, a
        return [[(x, y, b - a - int(op in {"<", ">"}), label)]]

    def formula(self, node, truth, label):
        node = self.expand(node, label)
        if node.kind == "bool":
            return [[]] if node["value"] == truth else [[("", "", -1, label)]]
        if node.kind == "unary" and node["op"] == "not":
            return self.formula(node["operand"], not truth, label)
        if node.kind == "binary":
            op, left, right = node["op"], node["left"], node["right"]
            if op in {"and", "or"}:
                return self.combine(self.formula(left, truth, label), self.formula(right, truth, label),
                                    (op == "and") == truth)
            if op in INVERSE:
                return self.compare(left, op if truth else INVERSE[op], right, label)
        raise Unresolved("UNSUPPORTED_PREDICATE")

    def solve(self, requirements):
        cases = [[]]
        for name, truth in requirements:
            cases = self.combine(cases, self.formula(self.lets[name], truth, name), True)
        rejected = []
        for index, branch in enumerate(cases):
            self.work.spend()
            witness, cycle = _cycle_or_assignment(branch, self.work)
            if witness is not None:
                return {"witness": witness, "branch": index, "rejected": rejected}
            rejected.append(cycle)
        need(rejected, "CYCLE_CERTIFICATE", "no complete branch cover")
        return {"witness": None, "rejected": rejected}
