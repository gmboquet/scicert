"""Directed rational intervals and forward sensitivities for typed graph expressions.

Inputs and intermediate values are in coherent SI units. The checker owns
dimensions. A guard is true or false only if the entire interval decides it.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q
from types import MappingProxyType

from .ast import LanguageError, Span
from .exact_wire import MAX_BITS as WIDE_BITS, format_rational, parse_rational
from .transcendental import enclose
from .types import unit_info


MAX_BITS = 4096
FRACTION_BITS = 128
MAX_POWER = 4096
MAX_COMPONENTS = 64
MAX_DEPTH = 128
_SCALE = 1 << FRACTION_BITS


def _rational(value):
    if type(value) is int:
        value = Q(value)
    if type(value) is not Q:
        raise LanguageError("GRAPH_NUMBER", "Use exact rational endpoints")
    if max(value.numerator.bit_length(), value.denominator.bit_length()) > WIDE_BITS:
        raise LanguageError("GRAPH_ARITHMETIC_LIMIT", "Endpoint exceeds the intermediate arithmetic limit")
    return value


def _round(value, upper):
    if max(value.numerator.bit_length(), value.denominator.bit_length()) <= MAX_BITS:
        return value
    # Python's floor division is directed toward minus infinity for both
    # signs. Negating before and after the division gives a true ceiling.
    n, d = value.numerator << FRACTION_BITS, value.denominator
    result = Q(-((-n) // d) if upper else n // d, _SCALE)
    if result.numerator.bit_length() > MAX_BITS:
        raise LanguageError("GRAPH_ARITHMETIC_LIMIT", "Magnitude exceeds the interval arithmetic limit")
    return result


def _power(n):
    if type(n) is not int or abs(n) > MAX_POWER:
        raise LanguageError("GRAPH_POWER", "Use a bounded signed integer exponent")


@dataclass(frozen=True, slots=True)
class Box:
    lo: Q
    hi: Q

    def __post_init__(self):
        a, b = _rational(self.lo), _rational(self.hi)
        if a > b:
            raise LanguageError("GRAPH_INTERVAL", "Lower endpoint exceeds the upper endpoint")
        object.__setattr__(self, "lo", _round(a, False))
        object.__setattr__(self, "hi", _round(b, True))

    @classmethod
    def point(cls, q):
        return cls(q, q)

    def wire(self):
        return [format_rational(self.lo), format_rational(self.hi)]

    @property
    def mag(self):
        return max(abs(self.lo), abs(self.hi))

    @property
    def mid(self):
        return (self.lo + self.hi) / 2

    @property
    def radius(self):
        return (self.hi - self.lo) / 2

    def hull(self, other):
        other = _box(other)
        return Box(min(self.lo, other.lo), max(self.hi, other.hi))

    def subset(self, other):
        other = _box(other)
        return other.lo <= self.lo and self.hi <= other.hi

    def intersect(self, other):
        other = _box(other)
        lo, hi = max(self.lo, other.lo), min(self.hi, other.hi)
        return None if lo > hi else Box(lo, hi)

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __add__(self, other):
        if isinstance(other, Jet):
            return NotImplemented
        other = _box(other)
        return Box(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __sub__(self, other):
        if isinstance(other, Jet):
            return NotImplemented
        other = _box(other)
        return Box(self.lo - other.hi, self.hi - other.lo)

    def __rsub__(self, other):
        return _box(other) - self

    def __mul__(self, other):
        if isinstance(other, Jet):
            return NotImplemented
        other = _box(other)
        if self.lo == self.hi and other.lo == other.hi:
            return Box.point(self.lo * other.lo)
        ends = (self.lo * other.lo, self.lo * other.hi, self.hi * other.lo, self.hi * other.hi)
        return Box(min(ends), max(ends))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, Jet):
            return NotImplemented
        other = _box(other)
        if other.lo <= 0 <= other.hi:
            raise LanguageError("GRAPH_ZERO_DIVISOR", "The denominator interval contains zero")
        return self * Box(1 / other.hi, 1 / other.lo)

    def __rtruediv__(self, other):
        return _box(other) / self

    def __pow__(self, n):
        _power(n)
        if n < 0:
            return (1 / self) ** (-n)
        if n == 0:
            return _ONE
        if n == 1:
            return self

        def endpoint(value):
            # Square bounded enclosures instead of constructing an unbounded
            # rational power and only then testing the resulting magnitude.
            factor, result, exponent = Box.point(value), _ONE, n
            while exponent:
                if exponent & 1:
                    result *= factor
                exponent >>= 1
                if exponent:
                    factor *= factor
            return result

        left = endpoint(self.lo)
        if self.lo == self.hi:
            return left
        ends = left.hull(endpoint(self.hi))
        return ends.hull(_ZERO) if n % 2 == 0 and self.lo <= 0 <= self.hi else ends


_ZERO, _ONE = Box.point(0), Box.point(1)


def _box(value):
    return value if isinstance(value, Box) else Box.point(value)


@dataclass(frozen=True, slots=True)
class Jet:
    value: Box
    derivatives: dict[str, Box]

    def __post_init__(self):
        if (not isinstance(self.value, Box) or type(self.derivatives) not in (dict, MappingProxyType)
                or len(self.derivatives) > MAX_COMPONENTS
                or any(type(k) is not str or not k or not isinstance(v, Box) for k, v in self.derivatives.items())):
            raise LanguageError("GRAPH_SENSITIVITY", "Supply at most 64 named interval derivatives")
        object.__setattr__(self, "derivatives", MappingProxyType(dict(self.derivatives)))

    def _combine(self, other, value, derivative):
        names = self.derivatives.keys() | other.derivatives.keys()
        return Jet(value, {k: derivative(self.derivatives.get(k, _ZERO), other.derivatives.get(k, _ZERO))
                           for k in sorted(names)})

    def __neg__(self):
        return Jet(-self.value, {k: -v for k, v in self.derivatives.items()})

    def __add__(self, other):
        other = _jet(other)
        return self._combine(other, self.value + other.value, lambda a, b: a + b)

    __radd__ = __add__

    def __sub__(self, other):
        other = _jet(other)
        return self._combine(other, self.value - other.value, lambda a, b: a - b)

    def __rsub__(self, other):
        return _jet(other) - self

    def __mul__(self, other):
        other = _jet(other)
        return self._combine(other, self.value * other.value, lambda a, b: a * other.value + self.value * b)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = _jet(other)
        value = self.value / other.value
        return self._combine(other, value, lambda a, b: (a - value * b) / other.value)

    def __rtruediv__(self, other):
        return _jet(other) / self

    def __pow__(self, n):
        _power(n)
        value = self.value ** n
        if n == 0:
            return Jet(value, {k: _ZERO for k in self.derivatives})
        slope = n * (self.value ** (n - 1) if n > 0 else value / self.value)
        return Jet(value, {k: slope * v for k, v in self.derivatives.items()})


def _jet(value):
    return value if isinstance(value, Jet) else Jet(_box(value), {})


def _value(value):
    return value.value if isinstance(value, Jet) else _box(value)


def _located(error, row):
    if error.code.startswith("GRAPH_"):
        code = error.code
    else:
        code = "GRAPH_" + error.code
    result = LanguageError(code, error.message, Span(**row.get("span", {})))
    if hasattr(error, "evidence"):
        result.evidence = error.evidence
    if "source_sha256" in row:
        result.source_sha256 = row["source_sha256"]
    return result


def exponential(value, row, charge):
    """Enclose exp and its derivative on the full interval by monotonicity."""
    def fail(code, message):
        raise LanguageError("GRAPH_" + code, message)

    def endpoint(x):
        return enclose("exp_bounds", x, FRACTION_BITS, WIDE_BITS, lambda: charge(row), fail)

    try:
        x = _value(value)
        lo, hi = endpoint(x.lo)
        if x.lo != x.hi:
            hi = endpoint(x.hi)[1]
        result = Box(lo, hi)
        if isinstance(value, Jet):
            if value.derivatives:
                charge(row, len(value.derivatives))
            return Jet(result, {k: result * d for k, d in value.derivatives.items()})
        return result
    except LanguageError as error:
        raise _located(error, row) from None


def _truth(value):
    if value is None or type(value) is bool:
        return value
    raise LanguageError("GRAPH_BOOLEAN", "A guard needs a Boolean comparison")


def _compare(op, left, right):
    if op in ("==", "!=") and (type(left) is bool or left is None):
        a, b = _truth(left), _truth(right)
        if a is None or b is None:
            return None
        return (a == b) == (op == "==")
    a, b = _value(left), _value(right)
    if op in (">", ">="):
        a, b = b, a
    if op in ("<", ">"):
        return True if a.hi < b.lo else False if a.lo >= b.hi else None
    if op in ("<=", ">="):
        return True if a.hi <= b.lo else False if a.lo > b.hi else None
    if a.lo == a.hi == b.lo == b.hi:
        return op == "=="
    if a.hi < b.lo or b.hi < a.lo:
        return op == "!="
    return None


def _absolute(value):
    x = _value(value)
    if x.lo > 0:
        return value
    if x.hi < 0:
        return -value
    if isinstance(value, Jet):
        raise LanguageError("GRAPH_NONSMOOTH", "A derivative of abs needs an interval excluding zero")
    return Box(0, x.mag)


def _count_derivatives(row, charge, *values, cost=1):
    names = set()
    for item in values:
        if isinstance(item, Jet):
            names.update(item.derivatives)
    if names:
        charge(row, cost * len(names))


def _binary(op, a, b, row, charge):
    if op in ("<", "<=", ">", ">=", "==", "!="):
        return _compare(op, a, b)
    if op == "^":
        exponent = _value(b)
        if (isinstance(b, Jet) or exponent.lo != exponent.hi or exponent.lo.denominator != 1):
            raise LanguageError("GRAPH_POWER", "The exponent must be a fixed integer")
        n = exponent.lo.numerator
        _power(n)
        # Each endpoint needs at most two interval products per exponent bit.
        if abs(n) > 1:
            charge(row, 4 * abs(n).bit_length())
        _count_derivatives(row, charge, a)
        return a ** n
    if op in ("+", "-", "*", "/"):
        _count_derivatives(row, charge, a, b, cost=3 if op in ("*", "/") else 1)
        if op == "+":
            return a + b
        if op == "-":
            return a - b
        if op == "*":
            return a * b
        return a / b
    raise LanguageError("GRAPH_OPERATOR", "Unsupported operator in the physical expression")


def _call(fields, visit, row, charge):
    callee, raw = fields["callee"], fields["arguments"]
    if callee["kind"] != "name" or len(raw) > 3:
        raise LanguageError("GRAPH_CALL", "Select a supported scalar primitive")
    name = callee["fields"]["name"]
    args = [item["fields"]["value"] for item in raw]
    if name == "abs" and len(args) == 1:
        value = visit(args[0])
        _count_derivatives(row, charge, value)
        return _absolute(value)
    if name == "magnitude_in" and len(args) == 2 and args[1]["kind"] == "string":
        charge(row)
        _, scale = unit_info(args[1]["fields"]["value"])
        value = visit(args[0])
        _count_derivatives(row, charge, value)
        return value / scale
    if name == "quantity_of" and len(args) == 3 and all(a["kind"] == "string" for a in args[1:]):
        # The checker has verified this kind annotation. It does not rescale SI.
        from .quantity_kinds import single
        charge(row, 2)
        single(args[1]["fields"]["value"], args[2]["fields"]["value"])
        return visit(args[0])
    if name in ("sum", "mean", "min", "max") and len(args) == 1 and args[0]["kind"] == "array":
        items = args[0]["fields"]["items"]
        if not 1 <= len(items) <= 256:
            raise LanguageError("GRAPH_REDUCTION", "Reduce one to 256 numeric expressions")
        result = visit(items[0])
        for child in items[1:]:
            value = visit(child)
            charge(row)
            if name in ("sum", "mean"):
                result = _binary("+", result, value, row, charge)
            else:
                left, right = _value(result), _value(value)
                if isinstance(result, Jet) or isinstance(value, Jet):
                    if left.intersect(right) is not None:
                        raise LanguageError("GRAPH_NONSMOOTH", "A derivative of an extremum needs separated inputs")
                    if (left.lo < right.lo) != (name == "min"):
                        result = value
                else:
                    select = min if name == "min" else max
                    result = Box(select(left.lo, right.lo), select(left.hi, right.hi))
        if name == "mean":
            charge(row)
            result = _binary("/", result, Box.point(len(items)), row, charge)
        return result
    raise LanguageError("GRAPH_CALL", f"No interval implementation for {name} with these arguments")


def evaluate(expr, env, row, charge):
    """Interpret the normalized, checked tree with three-valued guard logic.

    Charge visited nodes, derivative operations and bounded primitive work.
    No source lookup, foreign call or implicit variable substitution occurs.
    """
    def visit(node, depth=0):
        if depth > MAX_DEPTH:
            raise LanguageError("GRAPH_DEPTH", "Split the expression into shorter named laws")
        charge(row)

        def child(value):
            return visit(value, depth + 1)

        if "number" in node or "quantity" in node:
            return Box.point(parse_rational(node["number"] if "number" in node else node["quantity"]))
        kind, data = node["kind"], node["fields"]
        if kind == "name":
            key = data["name"]
            if key not in env:
                raise LanguageError("GRAPH_NAME", f"No bound value for {key}")
            value = env[key]
            if value is None or type(value) is bool or isinstance(value, (Box, Jet)):
                return value
            raise LanguageError("GRAPH_VALUE", f"Supply an interval, sensitivity or guard for {key}")
        if kind == "bool":
            return _truth(data["value"])
        if kind == "unary":
            arg, op = child(data["operand"]), data["op"]
            if op == "not":
                return None if _truth(arg) is None else not arg
            if op in ("+", "-") and isinstance(arg, (Box, Jet)):
                if op == "+":
                    return arg
                _count_derivatives(row, charge, arg)
                return -arg
            raise LanguageError("GRAPH_OPERATOR", "Unsupported unary operation")
        if kind == "binary":
            a, op = child(data["left"]), data["op"]
            if op in ("and", "or"):
                # Unknown and false is false. Unknown or true is true.
                decisive = op == "or"
                if _truth(a) is decisive:
                    return decisive
                b = _truth(child(data["right"]))
                if b is decisive:
                    return decisive
                return None if a is None else b
            b = child(data["right"])
            if op not in ("==", "!=") and not (isinstance(a, (Box, Jet)) and isinstance(b, (Box, Jet))):
                raise LanguageError("GRAPH_NUMBER", "Numeric operands need bounded values")
            return _binary(op, a, b, row, charge)
        if kind == "call":
            return _call(data, child, row, charge)
        if kind == "conditional":
            condition = _truth(child(data["condition"]))
            if condition is None:
                raise LanguageError("GRAPH_BRANCH", "The interval does not establish a single expression branch")
            return child(data["then"] if condition else data["otherwise"])
        raise LanguageError("GRAPH_EXPRESSION", f"No interval rule for {kind}")

    try:
        return visit(expr)
    except LanguageError as error:
        raise _located(error, row) from None
    except (TypeError, KeyError, IndexError, ValueError, AttributeError):
        raise _located(LanguageError("GRAPH_EXPRESSION", "Malformed normalized expression"), row) from None
