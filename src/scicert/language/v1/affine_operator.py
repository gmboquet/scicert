"""Extract an interval affine operator from a checked investigation.

Each source is a fixed but unknown scalar for a trajectory. The boxes enclose
the coefficients, not independent draws at successive steps. Repeated uses of
the same parameter can widen the interval enclosure. This module never opens
a source, evaluates a helper or establishes stability or guard invariance.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction as Q
import re

from .types import NUMERIC, unit_info


MAX_STATES = 8
MAX_DEPTH = 64
MAX_WORK = 4096
MAX_BITS = 1024
_SCALAR = (0,) * 7
_TIME = tuple(unit_info("s")[0])
_ZERO = (Q(0), Q(0))
_ONE = (Q(1), Q(1))
_INTERVAL = tuple[Q, Q]
_DECIMAL = re.compile(r"[+-]?(?:[0-9]+/[1-9][0-9]*|(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]{1,3})?)")


class Unsupported(ValueError):
    def __init__(self, code, detail, node):
        self.code, self.detail, self.node = code, detail, node
        super().__init__(f"{node}: {code}: {detail}")


def _require(condition, code, detail, node):
    if not condition:
        raise Unsupported(code, detail, node)


def _bounded(value, node):
    _require(max(value.numerator.bit_length(), value.denominator.bit_length()) <= MAX_BITS,
             "LIMIT", "Exact coefficient exceeds the rational bit limit", node)
    return value


def _read(text, node):
    _require(type(text) is str, "RANGE", "Supply an exact rational string", node)
    _require(len(text) <= 620, "LIMIT", "Exact coefficient text exceeds the input limit", node)
    _require(_DECIMAL.fullmatch(text), "RANGE", "Supply a finite decimal or integer fraction", node)
    return _bounded(Q(text), node)


def _sum(a, b, node):
    return _bounded(a[0] + b[0], node), _bounded(a[1] + b[1], node)


def _product(a, b, node):
    ends = [_bounded(x * y, node) for x in a for y in b]
    return min(ends), max(ends)


def _negative(pair):
    return -pair[1], -pair[0]


def _dimension(raw, node):
    _require(type(raw) in (list, tuple) and len(raw) == 7
             and all(type(k) is int and abs(k) <= 127 for k in raw),
             "DIMENSION", "Expected seven bounded SI exponents", node)
    return tuple(raw)


def _combine(left, right, sign, node):
    return _dimension([x + sign*y for x, y in zip(left, right, strict=True)], node)


def _typed(typ, expected, node):
    _require(type(typ) is dict and type(typ.get("name")) is str,
             "DIMENSION", "A scalar physical or numeric type is required", node)
    if typ["name"] == "Quantity":
        args = typ.get("arguments")
        _require(type(args) is list and len(args) == 1 and _dimension(args[0], node) == expected,
                 "DIMENSION", "Expected the same dimension and no extra nominal quantity roles", node)
    else:
        _require(typ["name"] in NUMERIC and expected == _SCALAR, "DIMENSION", "Incompatible scalar type", node)


def _quantity(row):
    name = row["name"]
    dim = _dimension(row.get("dimension"), name)
    _require(row.get("unit_scale") == "1", "DIMENSION", "Use coherent SI quantities at every member", name)
    _typed(row.get("type"), dim, name)
    return dim


def _member(row, owner, operation=None):
    _require(type(row) is dict and type(row.get("name")) is str and type(row.get("operation")) is str
             and type(row.get("fields")) is dict, "GRAPH", "Expected a checked graph member", owner)
    name = row["name"]
    if operation:
        _require(row["operation"] == operation, "OPERATION", f"Expected {operation}", name)
    return name


@dataclass(frozen=True)
class Source:
    name: str
    role: str
    identity: str
    dimension: tuple[int, ...]
    range_si: _INTERVAL


@dataclass(frozen=True)
class _Affine:
    dimension: tuple[int, ...]
    coefficients: tuple[_INTERVAL, ...]
    bias: _INTERVAL
    # Preserve structural dependence even when coefficients cancel or equal zero.
    depends: bool = False

    def scale(self, factor, dimension, node):
        return _Affine(dimension, tuple(_product(c, factor, node) for c in self.coefficients),
                       _product(self.bias, factor, node), self.depends)


def _binary(op, left, right, node):
    if op in ("+", "-"):
        _require(left.dimension == right.dimension, "DIMENSION", "Unlike quantities cannot be added", node)
        def add(a, b):
            return _sum(a, b if op == "+" else _negative(b), node)
        return _Affine(left.dimension, tuple(add(a, b) for a, b in zip(left.coefficients, right.coefficients, strict=True)),
                       add(left.bias, right.bias), left.depends or right.depends)
    if op == "*":
        _require(not (left.depends and right.depends), "NONLINEAR", "Both factors depend on stocks", node)
        dim = _combine(left.dimension, right.dimension, 1, node)
        if right.depends:
            return right.scale(left.bias, dim, node)
        return left.scale(right.bias, dim, node)
    if op == "/":
        _require(not right.depends, "NONLINEAR", "A stock-dependent denominator is not affine", node)
        lo, hi = right.bias
        _require(not lo <= 0 <= hi, "ZERO_DIVISOR", "The divisor range contains zero", node)
        return left.scale((1/hi, 1/lo), _combine(left.dimension, right.dimension, -1, node), node)
    raise Unsupported("NONLINEAR" if op == "^" else "EXPRESSION",
                      "Only addition, subtraction and scaling by a constant are supported", node)


class _Reader:
    def __init__(self, rows, states, dimension):
        self.rows, self.states, self.dimension = rows, states, dimension
        self.zero = (_ZERO,) * len(states)
        self.cache, self.sources, self.active = {}, {}, set()
        self.work = 0

    def visit(self, node, depth):
        self.work += 1
        _require(depth <= MAX_DEPTH and self.work <= MAX_WORK,
                 "LIMIT", "Affine extraction exceeded its depth or work budget", node)

    def lookup(self, key, owner, operation=None):
        _require(type(key) is str and key in self.rows, "GRAPH", "Missing graph dependency", owner)
        row = self.rows[key]
        _require(_member(row, owner, operation) == key, "GRAPH", "Mismatched dependency name", owner)
        return row

    def source(self, row):
        name = row["name"]
        role = row["fields"].get("role")
        _require(role in ("fixed", "issue", "fit", "initial"), "OPERATION",
                 "Held observations and unknown roles cannot supply solver coefficients", name)
        bounds = row.get("range_si")
        _require(bounds is not None, "MISSING_RANGE", "Supply both time-constant source bounds", name)
        _require(type(bounds) in (list, tuple) and len(bounds) == 2,
                 "RANGE", "Expected one closed scalar source interval", name)
        box = _read(bounds[0], name), _read(bounds[1], name)
        _require(box[0] <= box[1], "RANGE", "The lower endpoint exceeds the upper endpoint", name)
        dim = _quantity(row)
        self.sources[name] = Source(name, role, row["identity"], dim, box)
        return _Affine(dim, self.zero, box)

    def expression(self, row, key, depth=0):
        name = row["name"]
        result = self.term(row["fields"][key], name, depth)
        _typed(row["field_types"][key], result.dimension, name)
        return result

    def reference(self, name, owner, depth):
        row = self.lookup(name, owner)
        if name in self.cache:
            return self.cache[name]
        _require(name not in self.active, "GRAPH", "Cyclic law dependency", name)
        op = row["operation"]
        if op == "stock":
            _require(name in self.states, "GRAPH", "A stock belongs to a different solve", name)
            coeffs = tuple(_ONE if key == name else _ZERO for key in self.states)
            form = _Affine(self.dimension, coeffs, _ZERO, True)
        elif op == "source":
            form = self.source(row)
        elif op == "law":
            self.active.add(name)
            form = self.expression(row, "value", depth + 1)
            self.active.remove(name)
            _require(form.dimension == _quantity(row), "DIMENSION", "Law output dimension disagrees", name)
        else:
            raise Unsupported("NONLINEAR" if op == "exponential" else "OPERATION",
                              "Use only stocks, time-constant originals and affine laws", name)
        self.cache[name] = form
        return form

    def term(self, term, owner, depth):
        self.visit(owner, depth)
        _require(type(term) is dict, "EXPRESSION", "Expected a normalized expression", owner)
        if "quantity" in term or "number" in term:
            if "quantity" in term:
                dim = _dimension(term.get("dimension"), owner)
                value = _read(term["quantity"], owner)
            else:
                dim, value = _SCALAR, _read(term["number"], owner)
            return _Affine(dim, self.zero, (value, value))
        kind, fields = term.get("kind"), term.get("fields")
        _require(type(fields) is dict, "EXPRESSION", "Unknown normalized expression", owner)
        if kind == "name":
            return self.reference(fields["name"], owner, depth)
        if kind == "unary" and fields.get("op") in ("+", "-"):
            value = self.term(fields["operand"], owner, depth + 1)
            return value if fields["op"] == "+" else value.scale((-Q(1), -Q(1)), value.dimension, owner)
        if kind == "binary":
            return _binary(fields["op"], self.term(fields["left"], owner, depth + 1),
                           self.term(fields["right"], owner, depth + 1), owner)
        raise Unsupported("EXPRESSION", "A helper call, branch or unsupported operation requires manual analysis", owner)


@dataclass(frozen=True)
class Operator:
    """SI state equation x' = matrix * x + bias, in declared balance order."""
    states: tuple[str, ...]
    matrix: tuple[tuple[_INTERVAL, ...], ...]
    bias: tuple[_INTERVAL, ...]
    opening: tuple[_INTERVAL, ...]
    dimension: tuple[int, ...]
    equations: tuple[str, ...]
    sources: tuple[Source, ...]
    _solve: str = field(repr=False)
    _rows: dict = field(repr=False, compare=False)

    def observable(self, summary_row):
        """Extract the instantaneous integrand of an instant or mean summary."""
        name = _member(summary_row, self._solve, "summary")
        values = summary_row["fields"]
        _require(values.get("solution") == self._solve, "GRAPH", "Choose the same trajectory", name)
        _require(values.get("mode") in ("instant", "mean"), "OPERATION",
                 "Select an instantaneous or mean affine observable", name)
        reader = _Reader(self._rows, self.states, self.dimension)
        try:
            value = reader.expression(summary_row, "value")
        except (KeyError, TypeError, IndexError):
            raise Unsupported("GRAPH", "Malformed summary or prerequisite", name) from None
        _require(value.dimension == _quantity(summary_row), "DIMENSION", "Summary dimension disagrees", name)
        return value.coefficients, value.bias


def derive(rows, solve):
    """Extract one bounded, same-dimension solve without reading evidence.

    The caller supplies a checked graph and retains it unchanged for observable
    extraction. Boundary, guard and step-size obligations are separate from
    the affine structure of the instantaneous balance rates.
    """
    owner = _member(solve, "solve", "solve")
    _require(type(rows) is dict and len(rows) <= MAX_WORK, "LIMIT", "Too many graph members", owner)
    equations = solve["fields"].get("equations")
    _require(type(equations) in (tuple, list) and equations, "GRAPH", "Select one or more balances", owner)
    _require(len(equations) <= MAX_STATES, "LIMIT", "Select at most eight coupled stocks", owner)
    try:
        reader = _Reader(rows, (), ())
        balances = [reader.lookup(k, owner, "balance") for k in equations]
        states = tuple(b["fields"]["field"] for b in balances)
        _require(all(type(k) is str for k in states) and len(set(states)) == len(states),
                 "GRAPH", "Each stock needs exactly one balance", owner)
        stocks = [reader.lookup(k, owner, "stock") for k in states]
        dim = _quantity(stocks[0])
        reader = _Reader(rows, states, dim)
        opening = []
        for stock in stocks:
            name = stock["name"]
            _require(_quantity(stock) == dim, "DIMENSION", "Coupled stocks need a common SI dimension", name)
            initial = reader.lookup(stock["fields"]["initial"], name, "source")
            _require(initial["fields"].get("role") == "initial", "OPERATION",
                     "A stock must open on an initial source", initial["name"])
            value = reader.reference(initial["name"], name, 0)
            _require(value.dimension == dim, "DIMENSION", "Opening and stock dimensions differ", name)
            opening.append(value.bias)
        expected = _combine(dim, _TIME, -1, owner)
        rates = []
        for balance in balances:
            rate = reader.expression(balance, "rate")
            _require(rate.dimension == expected, "DIMENSION",
                     "Balance rate must be the stock dimension per second", balance["name"])
            rates.append(rate)
    except (KeyError, TypeError, IndexError):
        raise Unsupported("GRAPH", "Malformed solve or prerequisite", owner) from None
    return Operator(states, tuple(r.coefficients for r in rates), tuple(r.bias for r in rates),
                    tuple(opening), dim, tuple(equations), tuple(reader.sources.values()), owner, rows)
