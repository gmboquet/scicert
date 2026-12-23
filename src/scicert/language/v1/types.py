"""Exact types for the admitted 1.0 execution fragment.

Difference-unit definitions are taken from the existing shared lowering registry.
No floating-point conversion, implicit broadcasting or physical-frame inference
is performed here.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from collections.abc import Mapping
import re

from .ast import LanguageError, Span


@dataclass(frozen=True)
class Type:
    name: str
    args: tuple = ()

    def __str__(self):
        budget = [256]
        def display(value, depth=0):
            budget[0] -= 1
            if budget[0] < 0 or depth > 16:
                return "…"
            if isinstance(value, Type):
                return value.name if not value.args else value.name + '<' + ', '.join(display(v, depth+1) for v in value.args) + '>'
            if isinstance(value, tuple):
                return '(' + ', '.join(display(v, depth+1) for v in value) + ')'
            return str(value)
        return display(self)

    def __eq__(self, other):
        return same_type_arguments(self, other) if type(other) is Type else NotImplemented

    def __hash__(self):
        # Inference maps are keyed by small scoped variables. Nominal types may
        # share large subtrees, so their hash must not recursively expand them.
        if self.name in {'$TypeVariable', '$SizeVariable'} and all(type(v) is str for v in self.args):
            return hash((self.name, self.args))
        return hash(self.name)

    def export(self):
        budget = [65536]
        def convert(value, depth=0):
            budget[0] -= 1
            if budget[0] < 0 or depth > 128:
                raise LanguageError('TYPE_RESOURCE_LIMIT', 'exported type exceeds its node or depth bound')
            if isinstance(value, Type):
                return {'name': value.name, 'arguments': convert(value.args, depth + 1)}
            if isinstance(value, tuple):
                return [convert(v, depth + 1) for v in value]
            return value
        return convert(self)


@dataclass(frozen=True)
class MathematicalObject:
    """A typed value exchanged with an explicitly admitted scientific binding.

    The envelope carries no proof, empirical, or physical-validity authority.
    Construction alone does not validate ``value``; the runtime checks both the
    declared type and exact value at every host boundary.
    """

    type: Type
    value: object

    def __post_init__(self):
        if not isinstance(self.type, Type):
            raise TypeError("MathematicalObject.type must be a language Type")


INTEGER, RATIONAL, REAL, BOOL, STRING = (Type(n) for n in ("Integer", "Rational", "Real", "Bool", "String"))
NUMERIC = {"Integer", "Rational", "Real"}
ZERO_DIMENSION = (0,) * 7


def quantity_type(dimension, kinds=()):
    return Type("Quantity", (tuple(dimension), kinds) if kinds else (tuple(dimension),))


def quantity_product(left, right, exponent, span=Span()):
    from .quantity_kinds import combine
    ld = left.args[0] if left.name == "Quantity" else ZERO_DIMENSION
    rd = right.args[0] if right.name == "Quantity" else ZERO_DIMENSION
    dimension = tuple(a + exponent*b for a,b in zip(ld,rd))
    if any(abs(power) > 127 for power in dimension):
        raise LanguageError("UNIT_RESOURCE_LIMIT", "dimension exponent exceeds admitted range", span)
    kinds = combine(left.args[1] if len(left.args) == 2 else (), right.args[1] if len(right.args) == 2 else (), exponent)
    return quantity_type(dimension, kinds)


def array_type(element, shape=None):
    return Type("Array", (element, shape))


def complex_type(component):
    return validate_specialization(Type('Complex', (component,)))


def function_type(parameters, result, effects=("pure",), names=()):
    return Type("Function", (tuple(parameters), result, tuple(effects), tuple(names)))


def nominal_arguments(typ):
    """Nominal record/enum parameters are the final tuple of type arguments."""
    if typ.name in NUMERIC | {'Bool', 'String', 'Array', 'Quantity', 'AffinePoint', 'Function', 'GenericFunction', 'Record', 'Complex'}:
        return ()
    if typ.args and isinstance(typ.args[-1], tuple) and all(isinstance(v, Type) or type(v) is int for v in typ.args[-1]):
        return typ.args[-1]
    return ()


def validate_specialization(value, span=Span()):
    """Validate array representations after substituting type and size parameters."""
    pending = [(value, 0)]
    visited = 0
    seen = set()
    while pending:
        item, depth = pending.pop()
        visited += 1
        if visited > 65536 or depth > 128:
            raise LanguageError('TYPE_RESOURCE_LIMIT', 'specialized type exceeds its node or depth bound', span)
        if isinstance(item, (Type, tuple)):
            if id(item) in seen: continue
            seen.add(id(item))
        if isinstance(item, Type):
            if item.name == 'Complex':
                if len(item.args) != 1 or type(item.args[0]) is not Type:
                    raise LanguageError('COMPLEX_COMPONENT_TYPE', 'Complex requires one scalar component type', span)
                component = item.args[0]
                valid = component.name in NUMERIC and not component.args
                valid = valid or component.name == '$TypeVariable'
                if component.name == 'Quantity':
                    valid = (len(component.args) == 1 and type(component.args[0]) is tuple and len(component.args[0]) == 7
                             and all(type(n) is int and -127 <= n <= 127 for n in component.args[0]))
                if not valid:
                    raise LanguageError('COMPLEX_COMPONENT_TYPE', 'Complex components require exact numbers or difference quantities', span)
            if item.name == 'Array':
                element, shape = item.args
                if element.name == 'Array':
                    raise LanguageError('UNSUPPORTED_NESTED_ARRAY_TYPE', 'use a rectangular multidimensional array', span)
                if shape is not None:
                    if (not isinstance(shape, tuple) or not 1 <= len(shape) <= 8 or
                            any(not (type(n) is int and 0 <= n <= 65536 or
                                     isinstance(n, Type) and n.name == '$SizeVariable') for n in shape)):
                        raise LanguageError('ARRAY_SHAPE', 'shape axes require bounded nonnegative sizes', span)
                    if all(type(n) is int for n in shape):
                        size = 1
                        for n in shape: size *= n
                        if size > 65536:
                            raise LanguageError('ARRAY_RESOURCE_LIMIT', 'specialized array exceeds 65536 elements', span)
            pending.extend((v, depth+1) for v in item.args)
        elif isinstance(item, tuple):
            pending.extend((v, depth+1) for v in item)
    return value


def same_type_arguments(actual, expected):
    """Compare nominal tags without Python's boolean/integer equality coercion."""
    pending = [(actual, expected)]
    visited = 0
    seen = set()
    while pending:
        left, right = pending.pop()
        visited += 1
        if visited > 65536:
            raise LanguageError('TYPE_RESOURCE_LIMIT', 'nominal type comparison exceeds its node bound')
        if type(left) is not type(right):
            return False
        if left is right or (id(left), id(right)) in seen:
            continue
        seen.add((id(left), id(right)))
        if type(left) is Type:
            pending.extend(((left.name, right.name), (left.args, right.args)))
        elif type(left) is tuple:
            if len(left) != len(right):
                return False
            pending.extend(zip(left, right))
        elif type(left) not in (str, int, type(None)) or left != right:
            return False
    return True


def substitute_type(value, substitutions):
    """Substitute scoped type variables, respecting generic function binders."""
    budget = [65536]
    def visit(item, bindings, depth):
        budget[0] -= 1
        if budget[0] < 0 or depth > 128:
            raise LanguageError("TYPE_RESOURCE_LIMIT", "generic substitution exceeds its node or depth bound")
        if isinstance(item, Type):
            if item.name in {"$TypeVariable", "$SizeVariable"} and item in bindings:
                return bindings[item]
            if item.name == "GenericFunction":
                signature, variables = item.args
                remaining = {k: v for k, v in bindings.items() if k not in variables}
                return Type(item.name, (visit(signature, remaining, depth + 1), variables))
            return Type(item.name, tuple(visit(v, bindings, depth + 1) for v in item.args))
        if isinstance(item, tuple):
            return tuple(visit(v, bindings, depth + 1) for v in item)
        return item
    return visit(value, substitutions, 0)


def infer_type_arguments(pattern, actual, variables, substitutions, span=Span(), *, _budget=None, _depth=0):
    """Infer invariant type parameters; final compatibility checks handle widening."""
    budget = [65536] if _budget is None else _budget
    budget[0] -= 1
    if budget[0] < 0 or _depth > 128:
        raise LanguageError("TYPE_RESOURCE_LIMIT", "generic inference exceeds its node or depth bound", span)
    if isinstance(pattern, Type) and pattern.name in {"$TypeVariable", "$SizeVariable"} and pattern in variables:
        if pattern.name == '$SizeVariable' and not (type(actual) is int and 0 <= actual <= 65536 or
                                                   isinstance(actual, Type) and actual.name == '$SizeVariable'):
            raise LanguageError('GENERIC_KIND', 'Integer parameters require bounded nonnegative sizes', span)
        if pattern.name == '$TypeVariable' and not isinstance(actual, Type):
            raise LanguageError('GENERIC_KIND', 'Type parameters require types', span)
        previous = substitutions.get(pattern)
        if previous is not None and previous != actual:
            raise LanguageError("GENERIC_TYPE_CONFLICT", f"conflicting types {previous} and {actual}", span)
        substitutions[pattern] = actual
        return
    if not isinstance(pattern, Type) or not isinstance(actual, Type) or pattern.name != actual.name:
        return
    if pattern.name == "Function":
        for p, a in zip(pattern.args[0], actual.args[0]):
            infer_type_arguments(p, a, variables, substitutions, span, _budget=budget, _depth=_depth + 1)
        infer_type_arguments(pattern.args[1], actual.args[1], variables, substitutions, span, _budget=budget, _depth=_depth + 1)
    elif pattern.name == "Complex":
        infer_type_arguments(pattern.args[0], actual.args[0], variables, substitutions, span, _budget=budget, _depth=_depth + 1)
    elif pattern.name == "Array":
        infer_type_arguments(pattern.args[0], actual.args[0], variables, substitutions, span, _budget=budget, _depth=_depth + 1)
        if pattern.args[1] is not None and actual.args[1] is not None:
            for p, a in zip(pattern.args[1], actual.args[1]):
                infer_type_arguments(p, a, variables, substitutions, span, _budget=budget, _depth=_depth + 1)
    else:
        for p, a in zip(nominal_arguments(pattern), nominal_arguments(actual)):
            infer_type_arguments(p, a, variables, substitutions, span, _budget=budget, _depth=_depth + 1)


def specialize_function(generic, actual_types, span=Span(), expected_result=None, *, _depth=0):
    if _depth > 128:
        raise LanguageError("TYPE_RESOURCE_LIMIT", "higher-order generic inference exceeds its depth bound", span)
    signature, variables = generic.args
    substitutions = {}
    for pattern, actual in zip(signature.args[0], actual_types):
        infer_type_arguments(pattern, actual, variables, substitutions, span)
    if expected_result is not None:
        infer_type_arguments(signature.args[1], expected_result, set(variables) - substitutions.keys(), substitutions, span)
    callbacks = [(p, a) for p, a in zip(signature.args[0], actual_types)
                 if p.name == "Function" and a.name == "GenericFunction"]
    while callbacks:
        deferred = []
        for pattern, actual in callbacks:
            context = substitute_type(pattern, substitutions)
            unknown = {key: Type("$Unresolved") for key in variables if key not in substitutions}
            if substitute_type(context.args[0], unknown) != context.args[0]:
                deferred.append((pattern, actual))
                continue
            result = context.args[1] if substitute_type(context.args[1], unknown) == context.args[1] else None
            concrete, _ = specialize_function(actual, context.args[0], span, result, _depth=_depth + 1)
            infer_type_arguments(pattern, concrete, variables, substitutions, span)
        if len(deferred) == len(callbacks):
            break
        callbacks = deferred
    if set(substitutions) != set(variables):
        raise LanguageError("GENERIC_INFERENCE", "every generic type parameter must be inferable from call arguments", span)
    return validate_specialization(substitute_type(signature, substitutions), span), substitutions


def compatible(actual: Type, expected: Type) -> bool:
    if actual == expected:
        return True
    if actual.name == "GenericFunction" and expected.name == "Function":
        signature, variables = actual.args
        substitutions = {}
        try:
            infer_type_arguments(signature, expected, variables, substitutions)
        except LanguageError:
            return False
        return (set(substitutions) == set(variables)
                and compatible(validate_specialization(substitute_type(signature, substitutions)), expected))
    if actual.name in NUMERIC and expected.name in NUMERIC:
        return ("Integer", "Rational", "Real").index(actual.name) <= ("Integer", "Rational", "Real").index(expected.name)
    if actual.name == expected.name == "Array":
        return compatible(actual.args[0], expected.args[0]) and (
            (expected.args[1] is None and (actual.args[1] is None or len(actual.args[1]) == 1))
            or same_type_arguments(actual.args[1], expected.args[1]))
    if actual.name == expected.name == "Function":
        ap, ar, ae, _ = actual.args
        ep, er, ee, _ = expected.args
        return (len(ap) == len(ep) and all(compatible(e, a) for a, e in zip(ap, ep))
                and compatible(ar, er) and set(ae) - {"pure"} <= set(ee) - {"pure"})
    return False


def join(left: Type, right: Type, span=Span()) -> Type:
    if compatible(left, right):
        return right
    if compatible(right, left):
        return left
    if left.name == right.name == "Array" and left.args[1] == right.args[1]:
        return array_type(join(left.args[0], right.args[0], span), left.args[1])
    raise LanguageError("TYPE_MISMATCH", f"incompatible types {left} and {right}", span)


# V1 derived SI units expand into previously admitted atoms. Keeping them
# here preserves the historical unit vocabulary used by the 0.1 reader.
_ELECTRICAL_UNITS = {"C": "A*s", "V": "W/A", "F": "A^2*s/W", "S": "A^2/W", "Ohm": "W/A^2",
                     "T": "kg/A/s^2"}
_MAGNETIC_SUBMULTIPLES = {"mT": 1000, "uT": 10**6, "nT": 10**9, "pT": 10**12}


@lru_cache(maxsize=256)
def unit_info(text: str):
    """Parse parenthesized units using shared atomic unit definitions."""
    from scicert.language import lowering, syntax
    if not isinstance(text, str) or not text or len(text) > 256:
        raise LanguageError("UNIT_SYNTAX", "unit expression must contain at most 256 characters")
    parts = re.findall(r"[A-Za-z_][A-Za-z_0-9]*|[0-9]+|[*/^()+-]", text)
    if "".join(parts) != re.sub(r"\s", "", text):
        raise LanguageError("UNIT_SYNTAX", "invalid unit expression")
    pos = 0
    dummy = syntax.Position(0, 0, 1, 1)
    old_span = syntax.Span(dummy, dummy)

    def bounded(dim, scale):
        dim = tuple(dim)
        if any(abs(v) > 127 for v in dim) or max(scale.numerator.bit_length(), scale.denominator.bit_length()) > 4096:
            raise LanguageError("UNIT_RESOURCE_LIMIT", "unit dimension or scale exceeds the admitted bound")
        return tuple(dim), scale

    def atom(depth):
        nonlocal pos
        if depth > 32 or pos >= len(parts):
            raise LanguageError("UNIT_SYNTAX", "invalid or excessively nested unit")
        token = parts[pos]
        pos += 1
        if token == "(":
            dim, scale = product(depth + 1)
            if pos == len(parts) or parts[pos] != ")":
                raise LanguageError("UNIT_SYNTAX", "expected closing unit parenthesis")
            pos += 1
        elif token in _MAGNETIC_SUBMULTIPLES:
            dim, base_scale = unit_info("T")
            scale = base_scale / _MAGNETIC_SUBMULTIPLES[token]
        elif token in _ELECTRICAL_UNITS:
            dim, scale = unit_info(_ELECTRICAL_UNITS[token])
        else:
            try:
                unit = lowering.parse_unit(token, old_span, "sha256:" + "0" * 64).unit
            except lowering.LoweringError as e:
                raise LanguageError(e.code, e.message) from None
            dim, scale = unit.dimension, unit.scale
        if pos < len(parts) and parts[pos] == "^":
            pos += 1
            sign = 1
            if pos < len(parts) and parts[pos] in ("+", "-"):
                sign = -1 if parts[pos] == "-" else 1
                pos += 1
            if pos >= len(parts) or not parts[pos].isdigit() or len(parts[pos]) > 3:
                raise LanguageError("UNIT_SYNTAX", "unit exponent must be a bounded integer")
            exponent = sign * int(parts[pos])
            pos += 1
            if abs(exponent) > 32:
                raise LanguageError("UNIT_RESOURCE_LIMIT", "unit exponent exceeds 32")
            dim, scale = tuple(v * exponent for v in dim), scale ** exponent
        return bounded(dim, scale)

    def product(depth):
        nonlocal pos
        dim, scale = atom(depth)
        while pos < len(parts) and parts[pos] in ("*", "/"):
            op = parts[pos]
            pos += 1
            other, factor = atom(depth)
            sign = 1 if op == "*" else -1
            dim, scale = bounded((x + sign * y for x, y in zip(dim, other)), scale * factor ** sign)
        return dim, scale

    result = product(0)
    if pos != len(parts):
        raise LanguageError("UNIT_SYNTAX", "unexpected trailing unit token")
    return result


def array_dimensions(value):
    """Return a rectangular runtime shape independently of its leaf types."""
    if not isinstance(value, tuple):
        return ()
    if not value:
        return (0,)
    tails = [array_dimensions(item) for item in value]
    return (len(value),) + tails[0] if tails[0] is not None and all(t == tails[0] for t in tails) else None


def matches_value(expected: Type, value) -> bool:
    """Validate host-supplied inputs without coercing floats or boolean numbers."""
    from .runtime import Quantity, RecordValue, EnumValue
    from .affine import AffinePoint
    from .complex import ComplexValue
    from .quantity_kinds import KindedQuantity
    if expected.name in {"Proposition", "AssumptionSet", "ClaimTarget", "Evidence"}:
        return type(value) is Type and same_type_arguments(value, expected)
    if expected.name == 'Complex':
        return (isinstance(value, ComplexValue) and len(expected.args) == 1
                and same_type_arguments(value.component_type, expected.args[0])
                and matches_value(expected.args[0], value.real) and matches_value(expected.args[0], value.imag))
    if expected.name == "AffinePoint":
        return isinstance(value, AffinePoint) and (value.dimension, value.origin) == expected.args
    if expected.name in NUMERIC:
        return type(value) in (Fraction, int) and (expected.name != "Integer" or Fraction(value).denominator == 1)
    if expected.name == "Bool":
        return type(value) is bool
    if expected.name == "String":
        return type(value) is str
    if expected.name == "Quantity":
        if isinstance(value, KindedQuantity):
            return expected.args == (value.dimension, value.kinds)
        return isinstance(value, Quantity) and expected.args == (value.dimension,)
    if expected.name == "Array":
        if not isinstance(value, tuple):
            return False
        element, shape = expected.args
        actual_shape = array_dimensions(value)
        if actual_shape is None or shape is None and len(actual_shape) != 1 or shape is not None and actual_shape != shape:
            return False
        if element.name == "Array":
            return all(matches_value(element, v) for v in value)
        def leaves(v):
            return all(leaves(x) for x in v) if isinstance(v, tuple) else matches_value(element, v)
        return leaves(value)
    if isinstance(value, RecordValue):
        # Compact nominal references need the source-owned schema in Runtime.
        # The standalone predicate can validate only an explicit inline schema.
        inline = (bool(expected.args) and type(expected.args[0]) is tuple
                  and all(type(field) is tuple and len(field) == 2 and type(field[0]) is str
                          and isinstance(field[1], Type) for field in expected.args[0]))
        return (inline and same_type_arguments(value.type_arguments, nominal_arguments(expected))
                and value.name == expected.name and set(value.fields) == {k for k, _ in expected.args[0]} and all(
            matches_value(t, value.fields[k]) for k, t in expected.args[0]))
    if isinstance(value, Mapping) and expected.name == "Record":
        return set(value) == {k for k, _ in expected.args[0]} and all(matches_value(t, value[k]) for k, t in expected.args[0])
    if isinstance(value, EnumValue):
        return value.enum_name == expected.name and same_type_arguments(value.type_arguments, nominal_arguments(expected))
    return False
