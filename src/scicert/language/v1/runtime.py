"""Bounded exact reference execution for the admitted SciCert 1.0 fragment.

This interpreter executes typed source. Its trace is execution evidence, not a
proof of scientific adequacy or general compiler correctness. Physical declarations
remain unsupported; foreign operations require separately admitted implementations.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from types import MappingProxyType
from typing import Any, Callable, Mapping

from .ast import LanguageError, Module, Node, Span, freeze
from .exact_wire import format_rational
from .affine import AffinePoint, arithmetic_type, point_type
from .complex import ComplexValue, BUILTINS as COMPLEX_BUILTINS, arithmetic_type as complex_arithmetic_type
from . import quantity_kinds
from .quantity_kinds import KindedQuantity
from .types import (MathematicalObject, Type, quantity_type, substitute_type, compatible,
                    specialize_function, array_type, array_dimensions, join, nominal_arguments,
                    same_type_arguments, validate_specialization, complex_type)


@dataclass(frozen=True)
class Limits:
    max_steps: int = 100_000
    max_depth: int = 64
    max_elements: int = 65_536
    max_bits: int = 16_384
    max_calls: int = 10_000
    max_trace_events: int = 100_000

    def __post_init__(self):
        for key in self.__dataclass_fields__:
            value = getattr(self, key)
            if type(value) is not int or value < 0:
                raise ValueError(f"{key} must be a nonnegative integer")


@dataclass(frozen=True)
class ForeignBinding:
    """An explicitly host-admitted implementation of one foreign signature.

    ``handler`` receives an immutable mapping from parameter names to
    ``MathematicalObject`` instances and must return the same envelope kind.
    Admission and identity are execution routing information, not proof or
    scientific qualification. The handler is trusted host code, not a sandbox.
    """

    name: str
    signature: Type
    handler: Callable[[Mapping[str, MathematicalObject]], MathematicalObject]
    identity: str

    def __post_init__(self):
        parts = self.name.split('.') if type(self.name) is str else ()
        if (not parts or len(self.name) > 1024 or
                any(not part or not (part[0].isascii() and (part[0].isalpha() or part[0] == '_')) or
                    any(not (char.isascii() and (char.isalnum() or char == '_')) for char in part[1:])
                    for part in parts)):
            raise ValueError('ForeignBinding.name must be a bounded qualified source identifier')
        if type(self.identity) is not str or not self.identity or len(self.identity.encode('utf-8')) > 4096:
            raise ValueError('ForeignBinding.identity must be nonempty and bounded')
        if not callable(self.handler):
            raise TypeError('ForeignBinding.handler must be callable')
        if not isinstance(self.signature, Type) or self.signature.name != 'Function' or len(self.signature.args) != 4:
            raise TypeError('ForeignBinding.signature must be a function Type')
        parameters, result, effects, names = self.signature.args
        if (type(parameters) is not tuple or type(names) is not tuple or len(parameters) != len(names) or
                any(not isinstance(parameter, Type) for parameter in parameters) or
                not isinstance(result, Type) or any(type(name) is not str for name in names) or
                len(set(names)) != len(names)):
            raise ValueError('ForeignBinding.signature has invalid parameters or parameter names')
        admitted = {'pure', 'read', 'write', 'random', 'solver', 'service', 'interact'}
        if (type(effects) is not tuple or not effects or len(set(effects)) != len(effects) or
                not set(effects) <= admitted or 'pure' in effects and len(effects) != 1):
            raise ValueError('ForeignBinding.signature has invalid effects')


@dataclass(frozen=True)
class Quantity:
    reference_value: Fraction
    dimension: tuple[int, ...]

    def __post_init__(self):
        if type(self.reference_value) is int:
            object.__setattr__(self, 'reference_value', Fraction(self.reference_value))
        if type(self.reference_value) is not Fraction:
            raise ValueError('Quantity requires an exact Fraction or integer')
        if (type(self.dimension) is not tuple or len(self.dimension) != 7 or
                any(type(axis) is not int or not -127 <= axis <= 127 for axis in self.dimension)):
            raise ValueError('Quantity requires a bounded seven-axis dimension')

    @property
    def value(self):
        return self.reference_value


def _quantity(value, dimension, kinds=()):
    return KindedQuantity(value, dimension, kinds) if kinds else Quantity(value, dimension)


def propagate_error(center, contributions, dimension):
    """Enclose a common-scale SI value with signed, shared error factors."""
    from .uncertainty_arithmetic import enclose

    return enclose(center, contributions, dimension)


@dataclass(frozen=True)
class RecordValue:
    name: str
    fields: Mapping[str, Any]
    type_arguments: tuple[Type | int, ...] = ()

    def __post_init__(self):
        object.__setattr__(self, 'fields', freeze(self.fields))


@dataclass(frozen=True)
class EnumValue:
    enum_name: str
    case: str
    values: tuple[Any, ...] = ()
    type_arguments: tuple[Type | int, ...] = ()


@dataclass(frozen=True)
class RunResult:
    value: Any
    trace: tuple[Mapping[str, Any], ...]
    steps: int


@dataclass(frozen=True)
class _Closure:
    declaration: Node
    captures: Mapping[str, Any]
    name: str
    type_arguments: Mapping = field(default_factory=dict)


@dataclass(frozen=True)
class _Foreign:
    declaration: Node
    binding: ForeignBinding
    name: str


@dataclass(frozen=True)
class _Constructor:
    name: str
    parameters: tuple[str, ...]
    enum_name: str | None = None


@dataclass(frozen=True)
class _Builtin:
    name: str


@dataclass
class _Cell:
    value: Any
    mutable: bool = False


class _Env:
    def __init__(self, runner, parent=None):
        self.runner, self.parent = runner, parent
        self.cells: dict[str, _Cell] = {}

    def define(self, name, value, mutable=False, node=None):
        if name in self.cells:
            raise LanguageError('DUPLICATE_NAME', f'duplicate name {name}', _span(node))
        self.cells[name] = _Cell(value, mutable)

    def cell(self, name):
        if name in self.cells:
            return self.cells[name]
        if self.parent is not None:
            return self.parent.cell(name)
        return None

    def get(self, name, node):
        cell = self.cell(name)
        if cell is not None:
            return cell.value
        return self.runner.global_value(name, node)

    def snapshot(self):
        result = self.parent.snapshot() if self.parent is not None else {}
        result.update({name: cell for name, cell in self.cells.items()})
        return result


class _Return(Exception):
    def __init__(self, value): self.value = value


class _Emit(Exception):
    def __init__(self, value): self.value = value


class _Break(Exception): pass
class _Continue(Exception): pass


def _span(node):
    return node.span if isinstance(node, Node) else Span()


def encode_value(value):
    """Encode exact values without floating-point conversion or host reflection."""
    if type(value) is int:
        value = Fraction(value)
    if type(value) is Fraction:
        return {'kind': 'number', 'value': format_rational(value)}
    if type(value) is bool:
        return {'kind': 'bool', 'value': value}
    if type(value) is str:
        return {'kind': 'string', 'value': value}
    if isinstance(value, AffinePoint):
        return {'kind': 'affine_point', 'value': format_rational(value.reference_value),
                'dimension': list(value.dimension), 'origin': value.origin}
    if isinstance(value, (Quantity, KindedQuantity)):
        return {'kind': 'quantity', 'value': format_rational(value.reference_value),
                'dimension': list(value.dimension),
                **({'kinds':quantity_kinds.to_wire(value.kinds)} if isinstance(value,KindedQuantity) else {})}
    if type(value) in (tuple, list):
        return {'kind': 'array', 'items': [encode_value(v) for v in value]}
    if isinstance(value, ComplexValue):
        from .types import matches_value
        try:
            typ = complex_type(value.component_type)
        except (LanguageError, AttributeError, TypeError):
            raise LanguageError('INPUT_VALUE', 'complex component type is malformed') from None
        if value.component_type.name == '$TypeVariable' or not matches_value(typ, value):
            raise LanguageError('INPUT_VALUE', 'complex components differ from their concrete type')
        return {'kind': 'complex', 'component_type': value.component_type.export(),
                'real': encode_value(value.real), 'imag': encode_value(value.imag)}
    if isinstance(value, RecordValue):
        return {'kind': 'record', 'type': value.name,
                'fields': {k: encode_value(v) for k, v in sorted(value.fields.items())},
                **({'type_arguments': [typ.export() if isinstance(typ,Type) else typ for typ in value.type_arguments]} if value.type_arguments else {})}
    if isinstance(value, Mapping):
        return {'kind': 'record', 'fields': {k: encode_value(v) for k, v in sorted(value.items())}}
    if isinstance(value, EnumValue):
        return {'kind': 'enum', 'type': value.enum_name, 'case': value.case,
                'values': [encode_value(v) for v in value.values],
                **({'type_arguments': [typ.export() if isinstance(typ,Type) else typ for typ in value.type_arguments]} if value.type_arguments else {})}
    if isinstance(value, _Closure):
        return {'kind': 'function', 'name': value.name,
                'source_start': value.declaration.span.start,
                'captures': {k: encode_value(v) for k, v in sorted(value.captures.items())}}
    raise LanguageError('UNSUPPORTED_VALUE', f'cannot encode value of type {type(value).__name__}')


class _Runner:
    def __init__(self, checked, inputs, limits, origins=None):
        self.origins = None if origins is None else dict(origins)
        self.current_source = None if self.origins is None else self.origins.get(None)
        self.checked, self.module, self.limits = checked, checked.module, limits
        self.steps = self.calls = self.depth = 0
        self.attempted_events = 0
        self.track_actions = False
        self.last_action = None
        self.trace: list[Mapping[str, Any]] = []
        self.trace_count = 0
        self.archive = None
        self.values: dict[str, Any] = {}
        self.declarations = {n['name']: n for n in self.module.declarations if n.get('name')}
        self.resolving: set[str] = set()
        self.call_stack: list[str] = []
        self.guard = None
        self.type_contexts = []
        self.group_fuel: dict[tuple[str, ...], int] = {}
        self.groups = self.recursive_groups()
        self.inputs = self.normalize_inputs(inputs)

    def source_of(self, node):
        return self.current_source if self.origins is None else self.origins.get(id(node), self.current_source)

    def error(self, code, message, node=None):
        error = LanguageError(code, message, _span(node))
        if self.origins is not None and self.source_of(node) is not None:
            error.source_sha256 = self.source_of(node)
        raise error

    def tick(self, node=None):
        self.steps += 1
        if self.steps > self.limits.max_steps:
            self.error('RESOURCE_LIMIT', 'execution step budget exhausted', node)

    def event(self, kind, node=None, **details):
        self.attempted_events += 1
        if self.trace_count >= self.limits.max_trace_events:
            self.error('RESOURCE_LIMIT', 'trace event budget exhausted', node)
        event = {'event': kind, 'source_start': _span(node).start, **details}
        if self.origins is not None and self.source_of(node) is not None:
            event['source_sha256'] = self.source_of(node)
        self.trace_count += 1
        if self.archive is None:
            self.trace.append(freeze(event))
        else:
            self.archive.append(event, self.steps, self.calls, self.attempted_events)

    def failure_event(self, kind, node, **details):
        """Keep diagnostic events within budget while propagating an existing failure."""
        if self.trace_count < self.limits.max_trace_events:
            self.event(kind, node, **details)
        else:
            # This attempt must not replace the reason for unwinding.
            self.attempted_events += 1

    def bounded(self, value, node=None, depth=0, *, budget=None):
        # Charge each occurrence, even when a nominal payload shares its host object.
        pending = [(value, depth)]
        remaining = self.limits.max_elements if budget is None else budget[0]
        while pending:
            item, level = pending.pop()
            if level > self.limits.max_depth:
                self.error('RESOURCE_LIMIT', 'value nesting budget exhausted', node)
            if type(item) is Fraction:
                if max(abs(item.numerator).bit_length(), item.denominator.bit_length()) > self.limits.max_bits:
                    self.error('RESOURCE_LIMIT', 'exact arithmetic bit budget exhausted', node)
            elif isinstance(item, (Quantity, KindedQuantity, AffinePoint)):
                pending.append((item.reference_value, level + 1))
            elif isinstance(item, ComplexValue):
                remaining -= 2
                if remaining < 0:
                    self.error('RESOURCE_LIMIT', 'aggregate complex component budget exhausted', node)
                pending.extend(((item.imag, level + 1), (item.real, level + 1)))
            elif type(item) is str:
                if len(item.encode('utf-8')) > self.limits.max_elements:
                    self.error('RESOURCE_LIMIT', 'string size budget exhausted', node)
            elif isinstance(item, RecordValue):
                pending.append((item.fields, level + 1))
            elif isinstance(item, EnumValue):
                pending.append((item.values, level + 1))
            elif type(item) is tuple or isinstance(item, Mapping):
                is_array = type(item) is tuple
                if len(item) > self.limits.max_elements:
                    kind = 'array' if is_array else 'record'
                    self.error('RESOURCE_LIMIT', f'{kind} size budget exhausted', node)
                if len(item) > remaining:
                    kind = 'array' if type(value) is tuple else 'value'
                    slots = 'array entries' if is_array else 'record fields'
                    self.error('RESOURCE_LIMIT', f'aggregate {kind} size budget exhausted. '
                               f'Need {len(item)} {slots} with {remaining} of '
                               f'{self.limits.max_elements} slots left', node)
                remaining -= len(item)
                children = item if is_array else tuple(item.values())
                pending.extend((child, level + 1) for child in reversed(children))
        if budget is not None:
            budget[0] = remaining
        return value

    def normalize(self, value, depth=0, _remaining=None):
        remaining = [self.limits.max_elements] if _remaining is None else _remaining

        def charge_collection(size):
            if size > remaining[0]:
                self.error('RESOURCE_LIMIT', 'aggregate input size budget exhausted. '
                           f'Need {size} slots with {remaining[0]} of '
                           f'{self.limits.max_elements} slots left')
            remaining[0] -= size

        if depth > self.limits.max_depth:
            self.error('RESOURCE_LIMIT', 'input nesting budget exhausted')
        if type(value) is int:
            return self.bounded(Fraction(value))
        if type(value) in (Fraction, bool, str):
            return self.bounded(value)
        if type(value) in (tuple, list):
            if len(value) > self.limits.max_elements:
                self.error('RESOURCE_LIMIT', 'input collection budget exhausted')
            charge_collection(len(value))
            return self.bounded(tuple(self.normalize(v, depth + 1, remaining) for v in value))
        if isinstance(value, (Quantity, KindedQuantity, AffinePoint)):
            return self.bounded(value)
        if isinstance(value, ComplexValue):
            from .types import matches_value
            try:
                typ = complex_type(value.component_type)
            except (LanguageError, AttributeError, TypeError):
                self.error('INPUT_TYPE', 'complex input requires an admitted scalar component type')
            if value.component_type.name == '$TypeVariable':
                self.error('INPUT_TYPE', 'complex input component type must be concrete')
            charge_collection(2)
            result = ComplexValue(value.component_type, self.normalize(value.real, depth + 1, remaining),
                                  self.normalize(value.imag, depth + 1, remaining))
            if not matches_value(typ, result):
                self.error('INPUT_TYPE', 'complex input components differ from their declared type')
            return self.bounded(result)
        if isinstance(value, EnumValue):
            if (type(value.enum_name) is not str or type(value.case) is not str
                    or type(value.values) not in (tuple, list) or type(value.type_arguments) is not tuple
                    or any(not (type(typ) is Type or type(typ) is int and 0<=typ<=65536) for typ in value.type_arguments)):
                self.error('INPUT_TYPE', 'enum inputs require nominal names, payloads and exact type descriptors')
            charge_collection(len(value.values))
            values = tuple(self.normalize(v, depth + 1, remaining) for v in value.values)
            return self.bounded(EnumValue(value.enum_name, value.case, values, value.type_arguments))
        if isinstance(value, RecordValue):
            if (type(value.name) is not str or not isinstance(value.fields, Mapping)
                    or type(value.type_arguments) is not tuple
                    or any(not (type(typ) is Type or type(typ) is int and 0<=typ<=65536) for typ in value.type_arguments)):
                self.error('INPUT_TYPE', 'record inputs require a nominal name, field mapping and exact type descriptors')
            return RecordValue(value.name, self.normalize(value.fields, depth + 1, remaining), value.type_arguments)
        if isinstance(value, Mapping):
            if any(type(k) is not str for k in value):
                self.error('INPUT_TYPE', 'record input field names must be strings')
            charge_collection(len(value))
            fields = {k: self.normalize(v, depth + 1, remaining) for k, v in value.items()}
            return self.bounded(freeze(fields))
        self.error('INPUT_TYPE', 'inputs must be exact finite values; floats and host objects are not admitted')

    def normalize_inputs(self, values):
        if not isinstance(values, Mapping) or any(type(k) is not str for k in values):
            self.error('INPUT_BINDING', 'inputs must map declared names to exact values')
        expected = self.checked.input_types
        if set(values) != set(expected):
            missing = sorted(set(expected) - set(values))
            extra = sorted(set(values) - set(expected))
            self.error('INPUT_BINDING', f'input names differ; missing={missing}, extra={extra}')
        normalized = {name: self.normalize(value) for name, value in values.items()}
        for name, value in normalized.items():
            if not self.input_matches(expected[name], value):
                self.error('INPUT_TYPE', f'input {name} does not match its declared type', self.declarations[name])
        return normalized

    def input_matches(self, expected, value):
        from .types import matches_value
        expected = self.concrete_type(expected)
        if expected.name == 'Complex':
            return matches_value(expected, value)
        if expected.name in {'Function', 'GenericFunction'}:
            if isinstance(value, _Constructor):
                return compatible(self.constructor_signature(value), expected)
            if isinstance(value, _Foreign):
                actual = self.checked.binding_types.get(value.name)
                return actual is not None and compatible(actual, expected)
            if not isinstance(value, _Closure): return False
            actual = (self.checked.binding_types.get(value.name) if value.declaration.kind == 'function'
                      else self.checked.expression_types.get(id(value.declaration)))
            if actual is not None:
                actual = substitute_type(actual, value.type_arguments)
            return actual is not None and compatible(actual, expected)
        if expected.name in self.checked.enums:
            if (not isinstance(value, EnumValue) or value.enum_name != expected.name
                    or not same_type_arguments(value.type_arguments, nominal_arguments(expected))):
                return False
            cases = self.checked.enums[expected.name]
            variables = self.checked.structure_parameters.get(expected.name, ())
            payload = substitute_type(cases.get(value.case), dict(zip(variables, value.type_arguments)))
            return payload is not None and len(payload) == len(value.values) and all(
                self.input_matches(typ, item) for typ, item in zip(payload, value.values))
        if isinstance(value, EnumValue):
            return False
        if isinstance(value, RecordValue):
            if (expected.name not in self.checked.records or value.name != expected.name
                    or not same_type_arguments(value.type_arguments, nominal_arguments(expected))):
                return False
            fields = dict(self.checked.record_fields(expected))
            return set(fields) == set(value.fields) and all(
                self.input_matches(typ, value.fields[name]) for name, typ in fields.items())
        if expected.name == 'Array':
            if type(value) is not tuple:
                return False
            element, shape = expected.args
            actual = array_dimensions(value)
            if actual is None or (shape is None and len(actual) != 1) or (shape is not None and actual != shape):
                return False

            def leaves(item):
                if type(item) is tuple:
                    return all(leaves(child) for child in item)
                return self.input_matches(element, item)

            return leaves(value)
        if expected.name == 'Record':
            fields = dict(expected.args[0])
            return (isinstance(value, Mapping) and set(value) == set(fields)
                    and all(self.input_matches(typ, value[name]) for name, typ in fields.items()))
        return matches_value(expected, value)

    def recursive_groups(self):
        functions = {name: n for name, n in self.declarations.items() if n.kind == 'function'}
        graph = {name: set() for name in functions}
        def references(name, seen=frozenset()):
            if name in seen: return set()
            if name in functions: return {name}
            declaration = self.declarations.get(name)
            if declaration is None or declaration.kind != 'let': return set()
            names = set()
            def names_in(value):
                if isinstance(value, Node):
                    if value.kind == 'name': names.add(value['name'])
                    for child in value.fields.values(): names_in(child)
                elif isinstance(value, tuple):
                    for child in value: names_in(child)
            names_in(declaration['value'])
            return set().union(*(references(target, seen | {name}) for target in names))
        def expression(value, bound, names):
            if isinstance(value, Node):
                if value.kind == 'name' and value['name'] not in bound:
                    names.update(references(value['name']))
                if value.kind == 'lambda':
                    local = bound | {p['name'] for p in value['parameters']}
                    expression(value.get('limit'), local, names)
                    block(value['body'], local, names)
                    return
                if value.kind == 'match':
                    expression(value['value'], bound, names)
                    for arm in value['arms']:
                        local = bound | set(arm['pattern'].get('bindings', ()))
                        expression(arm['value'], local, names)
                    return
                for child in value.fields.values(): expression(child, bound, names)
            elif isinstance(value, tuple):
                for child in value: expression(child, bound, names)
        def block(statements, bound, names):
            bound = set(bound)
            for statement in statements:
                if statement.kind in ('let', 'var'):
                    expression(statement['value'], bound, names)
                    bound.add(statement['name'])
                elif statement.kind in ('for', 'parallel', 'scan'):
                    expression(statement['iterable'], bound, names)
                    block(statement['body'], bound | {statement['name']}, names)
                    if statement.kind in ('parallel', 'scan'): bound.add(statement['collect'])
                elif statement.kind == 'while':
                    expression(statement['condition'], bound, names)
                    expression(statement['limit'], bound, names)
                    block(statement['body'], bound, names)
                elif statement.kind == 'if':
                    expression(statement['condition'], bound, names)
                    block(statement['then'], bound, names)
                    block(statement['otherwise'], bound, names)
                else: expression(statement, bound, names)
        for name, node in functions.items():
            bound = {parameter['name'] for parameter in node['parameters']} | {
                p['name'] for p in node.get('generics',()) if p['type']['name']=='Integer'}
            expression(node.get('limit'), bound, graph[name])
            block(node['body'], bound, graph[name])
        # Mutual reachability gives SCCs; source declarations are independently bounded.
        def reachable(start):
            found, todo = set(), list(graph[start])
            while todo:
                name = todo.pop()
                if name not in found:
                    found.add(name); todo.extend(graph[name] - found)
            return found
        reach = {name: reachable(name) for name in graph}
        return {name: tuple(sorted(other for other in graph if other == name or
                                  (other in reach[name] and name in reach[other])))
                for name in graph if name in reach[name]}

    def global_value(self, name, node):
        if name in self.values: return self.values[name]
        if name in self.inputs: return self.inputs[name]
        if name in {'weighted_composition', 'interval_distance', 'weighted_quantile', 'weighted_crps', 'weighted_crps_bounds', 'sqrt_bounds',
                    'norm_bounds', 'energy_score_bounds', 'log_bounds', 'exp_bounds', 'log_mixture_bounds',
                    'bootstrap_mean_bounds', 'select_where', 'oscillator_bounds', 'replace_fields',
                    'range', 'len', 'sum', 'mean', 'min', 'max', 'abs', 'affine_point', 'point_coordinate', 'quantity_of', 'magnitude_in',
                    'proposition', 'assumption_set', 'claim_target', 'evidence', 'formal_evidence_matches'} | COMPLEX_BUILTINS:
            return _Builtin(name)
        declaration = self.declarations.get(name)
        if declaration is None: self.error('UNKNOWN_NAME', f'unknown name {name}', node)
        if name in self.resolving:
            self.error('DEPENDENCY_CYCLE', f'cyclic global value {name}', node)
        if declaration.kind == 'function':
            value = _Closure(declaration, freeze({}), name)
        elif declaration.kind == 'record':
            value = _Constructor(name, tuple(m['name'] for m in declaration['members']))
        elif declaration.kind == 'enum':
            value = freeze({case['name']: (EnumValue(name, case['name']) if not case['types'] else
                                          _Constructor(case['name'], tuple(f'value{i}' for i in range(len(case['types']))), name))
                            for case in declaration['cases']})
        elif declaration.kind == 'let':
            self.resolving.add(name)
            try: value = self.expression(declaration['value'], _Env(self))
            finally: self.resolving.remove(name)
            self.event('binding', declaration, name=name)
        elif declaration.kind == 'foreign':
            binding = self.checked.foreign_bindings.get(declaration['binding'])
            if binding is None:
                self.error('UNKNOWN_FOREIGN_BINDING', 'foreign operation has no admitted execution binding', declaration)
            value = _Foreign(declaration, binding, name)
        else:
            self.error('UNSUPPORTED_EXECUTION', f'{declaration.kind} has no admitted executable method', declaration)
        self.values[name] = value
        if self.track_actions and declaration.kind == 'let':
            self.last_action = (declaration, self.steps, self.trace_count)
        return value

    def truth(self, value, node):
        if type(value) is not bool: self.error('CONDITION_TYPE', 'condition must be Bool', node)
        return value

    def integer(self, value, node, label='value'):
        if type(value) is not Fraction or value.denominator != 1:
            self.error('INTEGER_REQUIRED', f'{label} must be an exact integer', node)
        return value.numerator

    def numeric(self, value, node):
        if type(value) is Fraction: return value, (0,) * 7, False
        if isinstance(value, (Quantity, KindedQuantity)): return value.reference_value, value.dimension, True
        self.error('NUMERIC_TYPE', 'operation requires exact numbers or quantities', node)

    def complex_parts(self, value, node):
        if isinstance(value, ComplexValue):
            return value.component_type, self.numeric(value.real, node)[0], self.numeric(value.imag, node)[0]
        scalar, dimension, quantity = self.numeric(value, node)
        typ = quantity_type(dimension) if quantity else Type('Integer' if scalar.denominator == 1 else 'Rational')
        return typ, scalar, Fraction(0)

    def make_complex(self, component, real, imag, node):
        complex_type(component)
        if component.name == 'Quantity':
            real, imag = Quantity(real, component.args[0]), Quantity(imag, component.args[0])
        return self.bounded(ComplexValue(component, real, imag), node)

    def complex_binary(self, op, a, b, node):
        at, ar, ai = self.complex_parts(a, node)
        bt, br, bi = self.complex_parts(b, node)
        actual = complex_arithmetic_type(op, complex_type(at), complex_type(bt))
        if op in {'==', '!='}:
            same = ar == br and ai == bi
            return same if op == '==' else not same
        def scalar(operator, left, right):
            return self.binary(operator, left, right, node)
        if op in {'+', '-'}:
            real, imag = scalar(op, ar, br), scalar(op, ai, bi)
        elif op == '*':
            real = scalar('-', scalar('*', ar, br), scalar('*', ai, bi))
            imag = scalar('+', scalar('*', ar, bi), scalar('*', ai, br))
        elif op == '/':
            denominator = scalar('+', scalar('*', br, br), scalar('*', bi, bi))
            if denominator == 0:
                self.error('DIVISION_BY_ZERO', 'complex denominator is zero', node)
            real = scalar('/', scalar('+', scalar('*', ar, br), scalar('*', ai, bi)), denominator)
            imag = scalar('/', scalar('-', scalar('*', ai, br), scalar('*', ar, bi)), denominator)
        else:
            self.error('COMPLEX_OPERATION', 'unsupported complex operation', node)
        expected = self.checked.expression_types.get(id(node))
        component = (self.concrete_type(expected).args[0] if expected is not None and expected.name == 'Complex'
                     else actual.args[0])
        if not compatible(actual.args[0], component):
            self.error('RUNTIME_TYPE_MISMATCH', 'complex result differs from its checked component type', node)
        return self.make_complex(component, real, imag, node)

    def binary(self, op, a, b, node):
        if isinstance(a, ComplexValue) or isinstance(b, ComplexValue):
            return self.complex_binary(op, a, b, node)
        if op in ('==', '!='):
            def contains_callable(value):
                if isinstance(value, (_Closure, _Builtin, _Constructor)): return True
                if isinstance(value, RecordValue): return contains_callable(value.fields)
                if isinstance(value, EnumValue): return contains_callable(value.values)
                if isinstance(value, Mapping): return any(contains_callable(v) for v in value.values())
                if type(value) is tuple: return any(contains_callable(v) for v in value)
                return False
            if contains_callable(a) or contains_callable(b):
                self.error('UNRESOLVED_COMPARISON', 'function equality is not admitted', node)
            same = a == b
            return same if op == '==' else not same
        if type(a) is type(b) is str and op in ('<', '<=', '>', '>='):
            return {'<': a < b, '<=': a <= b, '>': a > b, '>=': a >= b}[op]
        if isinstance(a, AffinePoint) or isinstance(b, AffinePoint):
            if not all(isinstance(item, (Quantity, AffinePoint)) for item in (a,b)):
                self.error('AFFINE_POINT_OPERATION', 'point arithmetic requires a point or dimensioned difference', node)
            left, right = (point_type(v.dimension, v.origin) if isinstance(v, AffinePoint)
                           else quantity_type(v.dimension) for v in (a, b))
            if op in ('<', '<=', '>', '>='):
                if left != right:
                    self.error('MEASURE_ORIGIN_MISMATCH', 'ordered points must share axes and origin', node)
                return self.binary(op, a.reference_value, b.reference_value, node)
            if op not in ('+', '-'):
                self.error('AFFINE_POINT_OPERATION', 'points permit only translation and subtraction', node)
            typ = arithmetic_type(op, left, right)
            value = self.binary(op, a.reference_value, b.reference_value, node)
            if typ.name == 'AffinePoint':
                return AffinePoint(value, *typ.args)
            return Quantity(value, typ.args[0])
        av, ad, aq = self.numeric(a, node)
        bv, bd, bq = self.numeric(b, node)
        kinds = a.kinds if isinstance(a, KindedQuantity) else ()
        right_kinds = b.kinds if isinstance(b, KindedQuantity) else ()
        if op in ('+', '-', '<', '<=', '>', '>='):
            if ad != bd or aq != bq or kinds != right_kinds:
                self.error('UNIT_MISMATCH', 'operands require matching quantity dimensions', node)
            if op in ('<', '<=', '>', '>='):
                return {'<': av < bv, '<=': av <= bv, '>': av > bv, '>=': av >= bv}[op]
            value, dimension = (av + bv if op == '+' else av - bv), ad
        elif op in ('*', '/'):
            kinds = quantity_kinds.combine(kinds,right_kinds,1 if op == '*' else -1)
            if op == '/' and bv == 0: self.error('DIVISION_BY_ZERO', 'division denominator is zero', node)
            value = av * bv if op == '*' else av / bv
            dimension = tuple(x + y if op == '*' else x - y for x, y in zip(ad, bd))
        elif op == '^':
            if bq: self.error('EXPONENT_TYPE', 'exponent must be dimensionless Integer', node)
            exponent = self.integer(b, node, 'exponent')
            kinds = quantity_kinds.combine((),kinds,exponent)
            if av == 0 and exponent < 0: self.error('DIVISION_BY_ZERO', 'zero to negative power', node)
            if abs(exponent) > self.limits.max_bits or max(abs(av.numerator).bit_length(), av.denominator.bit_length()) * abs(exponent) > self.limits.max_bits:
                self.error('RESOURCE_LIMIT', 'power would exceed exact arithmetic budget', node)
            value, dimension = av ** exponent, tuple(x * exponent for x in ad)
        else:
            self.error('UNSUPPORTED_OPERATOR', f'unsupported operator {op}', node)
        if any(not -127 <= axis <= 127 for axis in dimension):
            self.error('UNIT_DIMENSION_LIMIT', 'result exceeds dimension limits', node)
        return self.bounded(_quantity(value, dimension, kinds) if aq or bq else value, node)

    def expression(self, node, env):
        previous_source = self.current_source
        self.current_source = self.source_of(node)
        try:
            self.tick(node)
            self.depth += 1
            if self.depth > self.limits.max_depth:
                self.depth -= 1
                self.error('RESOURCE_LIMIT', 'evaluation nesting budget exhausted', node)
            try:
                previous = self.guard.last if self.guard is not None else None
                value = self.bounded(self._expression(node, env), node)
                expected = self.checked.expression_types.get(id(node))
                if expected is not None and not self.input_matches(expected, value):
                    self.error('RUNTIME_TYPE_MISMATCH', 'evaluated value differs from its checked type', node)
                if self.guard is not None and type(value) is bool:
                    self.guard.boolean(node, value, previous, self.current_source, self.call_stack)
                if self.track_actions:
                    self.last_action = (node, self.steps, self.trace_count)
                return value
            finally:
                self.depth -= 1
        finally:
            self.current_source = previous_source

    def _expression(self, node, env):
        kind = node.kind
        if kind == 'number':
            text = node['text']
            # Fraction accepts huge decimal exponents; bound before allocation.
            exponent = text.lower().split('e')[-1] if 'e' in text.lower() else '0'
            if len(exponent.lstrip('+-')) > 6 or abs(int(exponent)) * 4 > self.limits.max_bits:
                self.error('RESOURCE_LIMIT', 'numeric exponent exceeds arithmetic budget', node)
            return Fraction(text)
        if kind in ('string', 'bool'): return node['value']
        if kind == 'quantity':
            from .types import unit_info
            try:
                dimension, scale = unit_info(node['unit'])
            except LanguageError as error:
                self.error(error.code, error.message, node)
            number = self.expression(Node('number', {'text': node['text']}, node.span), env)
            return Quantity(number * scale, dimension)
        if kind == 'name': return env.get(node['name'], node)
        if kind == 'array':
            if len(node['items']) > self.limits.max_elements:
                self.error('RESOURCE_LIMIT', 'array allocation budget exhausted', node)
            return tuple(self.expression(item, env) for item in node['items'])
        if kind == 'record_value':
            fields = {member['name']: self.expression(member['value'], env) for member in node['members']}
            typ = self.checked.expression_types.get(id(node))
            if typ is not None and typ.name in self.checked.records:
                typ = self.concrete_type(typ)
                return RecordValue(typ.name, fields, nominal_arguments(typ))
            return freeze(fields)
        if kind == 'unary':
            value = self.expression(node['operand'], env)
            if node['op'] == 'not': return not self.truth(value, node)
            if isinstance(value, ComplexValue):
                _, real, imag = self.complex_parts(value, node)
                return value if node['op'] == '+' else self.make_complex(value.component_type, -real, -imag, node)
            number, dimension, is_quantity = self.numeric(value, node)
            out = number if node['op'] == '+' else -number
            return _quantity(out, dimension, getattr(value,'kinds',())) if is_quantity else out
        if kind == 'binary':
            left = self.expression(node['left'], env)
            op = node['op']
            if op == 'and':
                return self.truth(left, node) and self.truth(self.expression(node['right'], env), node)
            if op == 'or':
                return self.truth(left, node) or self.truth(self.expression(node['right'], env), node)
            return self.binary(op, left, self.expression(node['right'], env), node)
        if kind == 'conditional':
            choice = self.truth(self.expression(node['condition'], env), node)
            self.event('branch', node, selected='then' if choice else 'otherwise')
            selected = node['then'] if choice else node['otherwise']
            condition = self.guard.last if self.guard is not None else None
            value = self.expression(selected, env)
            if self.guard is not None and selected.kind == 'bool':
                self.guard.last = condition
            return value
        if kind == 'field':
            value = self.expression(node['value'], env)
            fields = value.fields if isinstance(value, RecordValue) else value
            if not isinstance(fields, Mapping) or node['name'] not in fields:
                self.error('UNKNOWN_FIELD', f'unknown field {node["name"]}', node)
            result = fields[node['name']]
            if isinstance(result, EnumValue):
                typ = self.concrete_type(self.checked.expression_types[id(node)])
                return EnumValue(result.enum_name, result.case, result.values, nominal_arguments(typ))
            return result
        if kind == 'index':
            value = self.expression(node['value'], env)
            for index in node['indices']:
                offset = self.integer(self.expression(index, env), index, 'index')
                if type(value) is not tuple or not 0 <= offset < len(value):
                    self.error('INDEX_BOUNDS', 'array index is outside its shape', index)
                value = value[offset]
            return value
        if kind == 'call':
            callee = self.expression(node['callee'], env)
            args = [(argument.get('name'), self.expression(argument['value'], env)) for argument in node['arguments']]
            return self.call(callee, args, node)
        if kind == 'lambda':
            free = self.free_names(node)
            captures = {}
            for name, cell in env.snapshot().items():
                if name in free:
                    if cell.mutable: self.error('MUTABLE_CAPTURE', f'closure captures mutable variable {name}', node)
                    captures[name] = cell.value
            types = {key: self.concrete_type(typ) for context in self.type_contexts
                     for key, typ in context.items()}
            return _Closure(node, freeze(captures), f'lambda@{node.span.start}', freeze(types))
        if kind == 'match':
            value = self.expression(node['value'], env)
            for arm in node['arms']:
                bindings = self.match(arm['pattern'], value)
                if bindings is not None:
                    child = _Env(self, env)
                    for name, binding in bindings.items(): child.define(name, binding, node=arm)
                    return self.expression(arm['value'], child)
            self.error('NONEXHAUSTIVE_MATCH', 'no pattern matches the value', node)
        self.error('UNSUPPORTED_EXECUTION', f'unsupported expression {kind}', node)

    def free_names(self, node):
        def free(value, bound):
            if isinstance(value, tuple):
                names, local = set(), set(bound)
                for item in value:
                    names |= free(item, local)
                    if isinstance(item, Node) and item.kind in ('let', 'var'):
                        local.add(item['name'])
                    elif isinstance(item, Node) and item.kind in ('parallel', 'scan'):
                        local.add(item['collect'])
                return names
            if isinstance(value, Mapping):
                return set().union(*(free(child, bound) for child in value.values()))
            if not isinstance(value, Node): return set()
            if value.kind == 'name': return {value['name']} - set(bound)
            if value.kind == 'assign':
                return ({value['name']} - set(bound)) | free(value['value'], bound)
            if value.kind == 'lambda':
                local = set(bound) | {parameter['name'] for parameter in value['parameters']}
                return free(value['body'], local) | free(value.get('limit'), local)
            if value.kind in ('for', 'parallel', 'scan'):
                return free(value['iterable'], bound) | free(value['body'], set(bound) | {value['name']})
            if value.kind == 'arm':
                return free(value['value'], set(bound) | set(value['pattern'].get('bindings', ())))
            return free(value.fields, bound)
        return free(node, set())

    def match(self, pattern, value):
        if pattern.kind == 'wildcard': return {}
        if pattern.kind in ('number', 'string', 'bool'):
            expected = Fraction(pattern['text']) if pattern.kind == 'number' else pattern['value']
            return {} if type(expected) is type(value) and expected == value else None
        if pattern.kind == 'pattern' and isinstance(value, EnumValue):
            names = {value.case, f'{value.enum_name}.{value.case}'}
            if pattern['name'] in names and len(pattern['bindings']) == len(value.values):
                return dict(zip(pattern['bindings'], value.values))
        return None

    def arrange(self, names, args, node):
        result = {}
        positional = 0
        named = False
        for name, value in args:
            if name is None:
                if named: self.error('ARGUMENT_ORDER', 'positional argument follows named argument', node)
                if positional >= len(names): self.error('ARGUMENT_COUNT', 'too many arguments', node)
                name = names[positional]; positional += 1
            else: named = True
            if name not in names: self.error('UNKNOWN_ARGUMENT', f'unknown argument {name}', node)
            if name in result: self.error('DUPLICATE_ARGUMENT', f'duplicate argument {name}', node)
            result[name] = value
        if len(result) != len(names): self.error('ARGUMENT_COUNT', 'missing required arguments', node)
        return result

    def call(self, callee, args, node):
        self.calls += 1
        if self.calls > self.limits.max_calls:
            self.error('RESOURCE_LIMIT', 'function call budget exhausted', node)
        if isinstance(callee, _Builtin): return self.builtin(callee.name, args, node)
        if isinstance(callee, _Constructor):
            values = self.arrange(callee.parameters, args, node)
            typ = self.concrete_type(self.checked.expression_types[id(node)])
            name = callee.enum_name if callee.enum_name is not None else callee.name
            if typ.name != name:
                self.error('RUNTIME_TYPE_MISMATCH', 'constructor differs from its checked result type', node)
            if callee.enum_name is not None:
                return EnumValue(callee.enum_name, callee.name, tuple(values[name] for name in callee.parameters), nominal_arguments(typ))
            return RecordValue(callee.name, values, nominal_arguments(typ))
        if isinstance(callee, _Foreign): return self.foreign(callee, args, node)
        if not isinstance(callee, _Closure): self.error('NOT_CALLABLE', 'value is not callable', node)
        signature = (self.checked.binding_types.get(callee.name) if callee.declaration.kind == 'function'
                     else self.checked.expression_types.get(id(callee.declaration)))
        if signature is None:
            self.error('RUNTIME_TYPE_MISMATCH', 'function has no checked signature', node)
        signature = substitute_type(signature, callee.type_arguments)
        substitutions = {}
        if signature.name == 'GenericFunction':
            names = signature.args[0].args[3]
            if node.kind == 'call':
                argument_types = [(arg.get('name'), self.concrete_type(
                    self.checked.expression_types[id(arg['value'])])) for arg in node['arguments']]
            else:
                expected = dict(zip(names,signature.args[0].args[0]))
                argument_types = [(key, self.value_type(value, node, expected.get(key))) for key, value in args]
            arranged = self.arrange(names, argument_types, node)
            expected_result = (self.concrete_type(self.checked.expression_types[id(node)])
                               if node.kind == 'call' else None)
            signature, substitutions = specialize_function(signature, [arranged[key] for key in names],
                                                           _span(node), expected_result)
        else:
            signature = self.concrete_type(signature)
        self.type_contexts.append({**callee.type_arguments, **substitutions})
        try:
            return self.closure_call(callee, args, node, signature)
        finally:
            self.type_contexts.pop()

    def concrete_type(self, typ):
        for substitutions in reversed(self.type_contexts):
            typ = substitute_type(typ, substitutions)
        return validate_specialization(typ)

    def constructor_signature(self, value):
        name = value.enum_name if value.enum_name is not None else value.name
        variables = self.checked.structure_parameters.get(name, ())
        result = self.checked.structure_type(name)
        if value.enum_name is not None:
            parameters = self.checked.enums[name][value.name]
            names = ()
        else:
            fields = self.checked.records[name].args[0]
            parameters = tuple(typ for _, typ in fields)
            names = tuple(key for key, _ in fields)
        from .types import function_type
        signature = function_type(parameters, result, names=names)
        return Type('GenericFunction', (signature, variables)) if variables else signature

    def value_type(self, value, node, expected=None):
        """Infer host invocation types from exact values; empty arrays need source typing."""
        if type(value) is Fraction:
            return Type('Integer' if value.denominator == 1 else 'Rational')
        if type(value) is bool: return Type('Bool')
        if type(value) is str: return Type('String')
        if isinstance(value, ComplexValue): return complex_type(value.component_type)
        if isinstance(value, (Quantity, KindedQuantity)): return quantity_type(value.dimension, getattr(value,'kinds',()))
        if isinstance(value, AffinePoint): return point_type(value.dimension, value.origin)
        if isinstance(value, (EnumValue, RecordValue)):
            enum = isinstance(value, EnumValue)
            name = value.enum_name if enum else value.name
            if name not in (self.checked.enums if enum else self.checked.records):
                self.error('INPUT_TYPE', 'generic host argument has an unknown nominal type', node)
            return self.nominal_host_type(name, value.type_arguments, node)
        if type(value) is tuple:
            child=None
            if expected is not None and expected.name=='Array':
                child=expected.args[0]
                shape=expected.args[1]
                if shape and len(shape)>1: child=array_type(child,shape[1:])
            if not value:
                if child is not None and child.name not in {'$TypeVariable','$SizeVariable','Array'}:
                    return array_type(child,(0,))
                self.error('GENERIC_INFERENCE','empty generic host inputs require a known element type',node)
            typ = self.value_type(value[0], node, child)
            for item in value[1:]: typ = join(typ, self.value_type(item, node, child), _span(node))
            if typ.name == 'Array': return array_type(typ.args[0], (len(value), *typ.args[1]))
            return array_type(typ, (len(value),))
        self.error('GENERIC_INFERENCE', 'cannot infer a generic host argument type; use a typed source call', node)

    def nominal_host_type(self, name, arguments, node):
        """A host cannot invent a kind, schema or cyclic type descriptor."""
        def nominal(key, args):
            variables = self.checked.structure_parameters.get(key)
            if variables is None or type(args) is not tuple or len(variables) != len(args):
                self.error('INPUT_TYPE', 'nominal host type has unknown or incomplete parameters', node)
            children = []
            for variable, argument in zip(variables, args):
                if variable.name == '$SizeVariable':
                    if type(argument) is not int or not 0 <= argument <= 65536:
                        self.error('INPUT_TYPE', 'nominal host argument differs from its Integer kind', node)
                elif type(argument) is Type:
                    children.append(argument)
                else:
                    self.error('INPUT_TYPE', 'nominal host argument differs from its Type kind', node)
            return children
        pending = [(typ, 0, False) for typ in nominal(name, arguments)]
        active, seen = set(), set()
        visits = 0
        while pending:
            typ, depth, done = pending.pop()
            key = id(typ)
            if done:
                active.remove(key)
                seen.add(key)
                continue
            visits += 1
            if visits > 65536 or depth > 128:
                self.error('RESOURCE_LIMIT', 'host type descriptor exceeds its node or depth bound', node)
            if key in active:
                self.error('INPUT_TYPE', 'host type descriptors must be finite and acyclic', node)
            if key in seen:
                continue
            if type(typ) is not Type or type(typ.name) is not str or type(typ.args) is not tuple:
                self.error('INPUT_TYPE', 'host type descriptor is malformed', node)
            n, args = typ.name, typ.args
            children = []
            if n in {'Integer', 'Rational', 'Real', 'Bool', 'String'}:
                valid = not args
            elif n in {'Quantity', 'AffinePoint'}:
                count = (1, 2) if n == 'Quantity' else (2,)
                valid = (len(args) in count
                         and type(args[0]) is tuple and len(args[0]) == 7
                         and all(type(x) is int and -127 <= x <= 127 for x in args[0]))
                if valid and len(args) == 2:
                    try:
                        if n == 'AffinePoint':
                            point_type(*args)
                        else:
                            quantity_kinds.validate(args[1])
                    except LanguageError:
                        valid = False
            elif n == 'Complex':
                valid = len(args) == 1 and type(args[0]) is Type
                if valid:
                    children = [args[0]]
            elif n == 'Array':
                valid = (len(args) == 2 and type(args[0]) is Type and
                         (args[1] is None or type(args[1]) is tuple and all(type(x) is int for x in args[1])))
                if valid:
                    children = [args[0]]
            elif n == 'Function':
                valid = (len(args) == 4 and type(args[0]) is tuple and all(type(x) is Type for x in args[0])
                         and type(args[1]) is Type and type(args[2]) is tuple and bool(args[2])
                         and all(type(x) is str for x in args[2]) and len(set(args[2])) == len(args[2])
                         and set(args[2]) <= {'pure','read','write','random','solver','service','interact'}
                         and ('pure' not in args[2] or len(args[2]) == 1)
                         and type(args[3]) is tuple and all(type(x) is str for x in args[3])
                         and len(set(args[3])) == len(args[3]) and (not args[3] or len(args[3]) == len(args[0])))
                if valid:
                    children = [*args[0], args[1]]
            elif n in self.checked.structure_parameters:
                if self.checked.structure_parameters[n]:
                    valid = len(args) == 1
                    if valid:
                        children = nominal(n, args[0])
                else:
                    # Inline concrete fields must match the original schema exactly.
                    valid = same_type_arguments(typ, self.checked.structure_type(n))
            else:
                valid = False
            if not valid:
                self.error('INPUT_TYPE', 'host type descriptor has no admitted source representation', node)
            active.add(key)
            pending.append((typ, depth, True))
            pending.extend((child, depth + 1, False) for child in children)

        # Even a phantom argument can specialize another record to an
        # oversized matrix or a nested array. Check its entire source schema.
        try:
            variables = self.checked.structure_parameters[name]
            template = self.checked.structure_type(name)
            applied = substitute_type(template, dict(zip(variables, arguments)))
            return self.checked.validate_type(applied, node)
        except LanguageError as error:
            self.error('INPUT_TYPE', error.message, node)

    def closure_call(self, callee, args, node, signature):
        declaration = callee.declaration
        # Source effects are permissions, not implementations. Every actual
        # effect in this fragment comes from a checked, admitted foreign call.
        names = tuple(p['name'] for p in declaration['parameters'])
        values = self.arrange(names, args, node)
        if signature is None or signature.name != 'Function':
            self.error('RUNTIME_TYPE_MISMATCH', 'function has no checked signature', node)
        for name, expected in zip(names, signature.args[0]):
            if not self.input_matches(expected, values[name]):
                self.error('RUNTIME_TYPE_MISMATCH', f'argument {name} differs from its checked type', node)
        env = _Env(self)
        for name, value in callee.captures.items(): env.define(name, value, node=node)
        for parameter in declaration.get('generics',()):
            if parameter['type']['name']=='Integer':
                size=self.concrete_type(Type('$SizeVariable',(declaration['name'],parameter['name'])))
                if type(size) is not int or not 0<=size<=65536:
                    self.error('GENERIC_INFERENCE', 'a size index must be concrete before execution', node)
                env.define(parameter['name'],Fraction(size),node=node)
        for name, value in values.items(): env.define(name, value, node=node)
        group = self.groups.get(callee.name)
        # Dynamic higher-order recursion still cannot renew an active call's fuel.
        if group is None and callee.name in self.call_stack: group = (callee.name,)
        own_budget = False
        if group is not None or declaration.get('limit') is not None:
            group = group or (callee.name,)
            if group not in self.group_fuel:
                if declaration.get('limit') is None:
                    self.error('RECURSION_LIMIT_REQUIRED', 'recursive call group requires declared fuel', node)
                limit = self.integer(self.expression(declaration['limit'], env), node, 'call limit')
                if limit < 0: self.error('INVALID_LIMIT', 'call limit must be nonnegative', node)
                self.group_fuel[group] = limit
                own_budget = True
            if self.group_fuel[group] <= 0:
                if own_budget: self.group_fuel.pop(group, None)
                self.error('RESOURCE_LIMIT', 'recursive call fuel exhausted', node)
            self.group_fuel[group] -= 1
        self.call_stack.append(callee.name)
        try:
            self.event('call', node, function=callee.name)
            try: self.statements(declaration['body'], env)
            except _Return as result:
                if not self.input_matches(signature.args[1], result.value):
                    self.error('RUNTIME_TYPE_MISMATCH', 'return value differs from the checked function result', node)
                self.event('return', node, function=callee.name)
                return result.value
            except (_Break, _Continue, _Emit):
                self.error('CONTROL_BOUNDARY', 'control flow cannot cross a function boundary', node)
            self.error('MISSING_RETURN', 'function terminated without a return value', declaration)
        except LanguageError as error:
            self.failure_event('call_failed', node, function=callee.name, reason=error.code)
            raise
        finally:
            self.call_stack.pop()
            if own_budget: self.group_fuel.pop(group, None)

    def foreign(self, callee, args, node):
        declaration = callee.declaration
        signature = self.checked.binding_types.get(callee.name)
        if signature is None or signature.name != 'Function':
            self.error('RUNTIME_TYPE_MISMATCH', 'foreign function has no checked signature', node)
        parameter_types, result_type = signature.args[:2]
        names = tuple(parameter['name'] for parameter in declaration['parameters'])
        values = self.arrange(names, args, node)
        for name, expected in zip(names, parameter_types):
            if not self.input_matches(expected, values[name]):
                self.error('RUNTIME_TYPE_MISMATCH', f'foreign argument {name} differs from its checked type', node)
        typed_arguments = MappingProxyType({
            name: MathematicalObject(expected, values[name])
            for name, expected in zip(names, parameter_types)
        })
        self.event('foreign_call', node, function=callee.name, binding=declaration['binding'],
                   contract_identity=callee.binding.identity, effects=signature.args[2],
                   arguments={name: encode_value(values[name]) for name in names})
        try:
            try:
                produced = callee.binding.handler(typed_arguments)
            except LanguageError:
                raise
            except Exception as error:
                self.error('FOREIGN_EXECUTION_FAILED',
                           f'admitted binding {declaration["binding"]} failed: {type(error).__name__}: {error}', node)
            if not isinstance(produced, MathematicalObject):
                self.error('FOREIGN_RESULT_TYPE', 'foreign handler must return a MathematicalObject', node)
            if produced.type != result_type:
                self.error('FOREIGN_RESULT_TYPE',
                           f'foreign result envelope is {produced.type}, expected {result_type}', node)
            try:
                value = self.normalize(produced.value)
            except LanguageError as error:
                self.error(error.code, error.message, node)
            if not self.input_matches(result_type, value):
                self.error('FOREIGN_RESULT_TYPE', 'foreign result value differs from its declared type', node)
            self.bounded(value, node)
            self.event('foreign_return', node, function=callee.name, binding=declaration['binding'],
                       contract_identity=callee.binding.identity, result=encode_value(value))
            return value
        except LanguageError as error:
            self.failure_event('foreign_failed', node, function=callee.name, binding=declaration['binding'],
                               contract_identity=callee.binding.identity, reason=error.code)
            if error.span == Span():
                self.error(error.code, error.message, node)
            raise

    def positive_support(self, samples, weights, node):
        if len(samples) != len(weights):
            self.error('SHAPE_MISMATCH', 'one weight is required for each sample', node)
        indices = []
        total = Fraction(0)
        for i, weight in enumerate(weights):
            self.tick(node)
            if weight < 0:
                self.error('INVALID_WEIGHT', 'negative sample weight', node)
            if weight:
                total = self.bounded(total + weight, node)
                indices.append(i)
        if not indices:
            self.error('EMPTY_REDUCTION', 'expected positive total weight', node)

        return indices, total

    def ordered_support(self, samples, weights, node):
        """Positive-weight indices in stable ascending order and total mass."""
        from functools import cmp_to_key

        indices, total = self.positive_support(samples, weights, node)

        def compare(i, j):
            self.tick(node)
            left, right = samples[i], samples[j]
            if self.binary('<', left, right, node):
                return -1
            return 1 if self.binary('>', left, right, node) else 0

        indices.sort(key=cmp_to_key(compare))
        return indices, total

    def weighted_quantile(self, samples, weights, probability, node):
        """Left inverse of a finite weighted empirical CDF, with positive support at zero."""
        if not 0 <= probability <= 1:
            self.error('INVALID_PROBABILITY', 'quantile probability must lie in [0,1]', node)
        indices, total = self.ordered_support(samples, weights, node)
        threshold = self.bounded(probability * total, node)
        cumulative = Fraction(0)
        for i in indices:
            self.tick(node)
            cumulative = self.bounded(cumulative + weights[i], node)
            if cumulative >= threshold:
                self.event('weighted_quantile', node, selected=i, count=len(indices))
                return samples[i]
        self.error('RUNTIME_TYPE_MISMATCH', 'quantile threshold exceeds total weight', node)

    def weighted_crps(self, name, samples, weights, lower, upper, node):
        """Exact empirical CRPS and sharp bounds for a closed observation interval."""
        if self.binary('>', lower, upper, node):
            self.error('INVALID_INTERVAL', 'lower endpoint exceeds upper endpoint', node)
        indices, total = self.ordered_support(samples, weights, node)
        zero = self.binary('-', lower, lower, node)
        spread = zero
        cumulative = Fraction(0)
        median = None
        # Each adjacent gap contributes once for pairs straddling that gap.
        # This is half the mean pair distance, without a quadratic pair matrix.
        for j, i in enumerate(indices):
            self.tick(node)
            cumulative = self.bounded(cumulative + weights[i], node)
            left = self.bounded(cumulative / total, node)
            if median is None and left >= Fraction(1, 2):
                median = i
            if j + 1 < len(indices):
                gap = self.binary('-', samples[indices[j + 1]], samples[i], node)
                mass = self.bounded(left * (1 - left), node)
                spread = self.binary('+', spread, self.binary('*', gap, mass, node), node)

        def score(target):
            loss = zero
            for i in indices:
                self.tick(node)
                a, b = samples[i], target
                if self.binary('<', a, b, node):
                    a, b = b, a
                gap = self.binary('-', a, b, node)
                mass = self.bounded(weights[i] / total, node)
                loss = self.binary('+', loss, self.binary('*', gap, mass, node), node)
            return self.binary('-', loss, spread, node)

        low = score(lower)
        self.event(name, node, median=median, count=len(indices))
        if name == 'weighted_crps':
            return low
        high = score(upper)
        # Score is convex in the observation. A projected median minimizes it.
        center = samples[median]
        if self.binary('<=', center, lower, node):
            best = low
        elif self.binary('>=', center, upper, node):
            best = high
        else:
            best = score(center)
        return (best, high if self.binary('>', high, low, node) else low)

    def directed_root(self, x, bits, node):
        """Enclose a nonnegative magnitude in reference units."""
        from math import isqrt

        if x < 0:
            self.error('SQRT_DOMAIN', 'a real square root requires a nonnegative argument', node)
        if bits < 0:
            self.error('SQRT_PRECISION', 'fractional bit count must be nonnegative', node)
        if bits >= self.limits.max_bits:
            self.error('RESOURCE_LIMIT', 'square-root precision exceeds the arithmetic budget', node)
        self.tick(node)
        n, d = x.numerator, x.denominator
        a, b = isqrt(n), isqrt(d)
        exact = a*a == n and b*b == d
        if exact:
            lower = upper = Fraction(a, b)
        else:
            # Bound the temporary before shifting by a user-controlled count.
            if n.bit_length() + 2*bits > self.limits.max_bits:
                self.error('RESOURCE_LIMIT', 'scaled radicand exceeds the arithmetic budget', node)
            self.tick(node)
            scaled = n << (2*bits)
            k = isqrt(scaled // d)
            if not k*k*d <= scaled < (k+1)*(k+1)*d:
                self.error('SQRT_ENCLOSURE', 'directed square-root bounds failed', node)
            lower, upper = Fraction(k, 1 << bits), Fraction(k + 1, 1 << bits)
        return lower, upper, exact

    def typed_interval(self, lower, upper, node):
        result = self.concrete_type(self.checked.expression_types[id(node)]).args[0]
        if result.name == 'Quantity':
            return tuple(_quantity(endpoint, *result.args) for endpoint in (lower, upper))
        return lower, upper

    def sqrt_bounds(self, value, precision, node):
        x = self.numeric(value, node)[0]
        bits = self.integer(precision, node, 'fractional bit count')
        lower, upper, exact = self.directed_root(x, bits, node)
        self.event('sqrt_bounds', node, fractional_bits=bits, exact=exact,
                   lower=format_rational(lower), upper=format_rational(upper))
        return self.typed_interval(lower, upper, node)

    def vector_distance(self, vector, other, bits, node):
        if not vector:
            self.error('EMPTY_REDUCTION', 'an empty vector has no measurement support', node)
        if other is not None and len(vector) != len(other):
            self.error('SHAPE_MISMATCH', 'expected one target per component', node)
        squared = Fraction(0)
        for i, item in enumerate(vector):
            self.tick(node)
            delta = self.numeric(item, node)[0]
            if other is not None:
                delta = self.bounded(delta - self.numeric(other[i], node)[0], node)
            squared = self.bounded(squared + self.bounded(delta * delta, node), node)
        return self.directed_root(squared, bits, node)[:2]

    def energy_score_bounds(self, samples, weights, target, precision, node):
        """Score complete draws. Pair distances enter with a negative sign."""
        bits = self.integer(precision, node, 'fractional bit count')
        indices, total = self.positive_support(samples, weights, node)
        for row in samples:
            self.tick(node)
            if len(row) != len(target):
                self.error('SHAPE_MISMATCH', 'target width differs from ensemble width', node)
        masses = [self.bounded(weights[i] / total, node) for i in indices]
        lower = upper = Fraction(0)
        for k, i in enumerate(indices):
            a, b = self.vector_distance(samples[i], target, bits, node)
            lower = self.bounded(lower + self.bounded(masses[k] * a, node), node)
            upper = self.bounded(upper + self.bounded(masses[k] * b, node), node)
            # Count each unordered pair once. Diagonal distances are zero.
            for j in range(k):
                a, b = self.vector_distance(samples[i], samples[indices[j]], bits, node)
                mass = self.bounded(masses[k] * masses[j], node)
                lower = self.bounded(lower - self.bounded(mass * b, node), node)
                upper = self.bounded(upper - self.bounded(mass * a, node), node)
        lower = max(lower, Fraction(0))  # triangle inequality
        self.event('energy_score_bounds', node, fractional_bits=bits,
                   count=len(indices), components=len(target),
                   lower=format_rational(lower), upper=format_rational(upper))
        return self.typed_interval(lower, upper, node)

    def builtin(self, name, args, node):
        if name == 'replace_fields':
            # Arguments were evaluated once, in source order, before this call.
            original = args[0][1]
            nominal = isinstance(original, RecordValue)
            fields = original.fields if nominal else original
            if not isinstance(fields, Mapping):
                self.error('RUNTIME_TYPE_MISMATCH', 'expected a record value', node)
            updated = dict(fields)
            for key, value in args[1:]:
                if key not in updated:
                    self.error('UNKNOWN_FIELD', str(key), node)
                updated[key] = value
            self.event('replace_fields', node, fields=tuple(key for key, _ in args[1:]))
            if nominal:
                return RecordValue(original.name, updated, original.type_arguments)
            return freeze(updated)
        if any(key is not None for key, _ in args): self.error('UNKNOWN_ARGUMENT', 'builtin arguments are positional', node)
        values = [value for _, value in args]
        if name == 'weighted_composition':
            from .weighted_composition import weighted_composition
            return weighted_composition(self, node, *values)
        if name == 'weighted_quantile':
            return self.weighted_quantile(*values, node)
        if name in {'weighted_crps', 'weighted_crps_bounds'}:
            return self.weighted_crps(name, values[0], values[1], values[2], values[-1], node)
        if name == 'sqrt_bounds':
            return self.sqrt_bounds(*values, node)
        if name == 'oscillator_bounds':
            from .oscillator import peak_response

            samples, errors, dt, omega, damping, substeps, precision = values
            count = self.integer(substeps, node, 'substeps')
            bits = self.integer(precision, node, 'fractional bit count')
            result = peak_response(samples, errors, dt.reference_value, omega.reference_value,
                                   damping, count, bits, max_bits=self.limits.max_bits,
                                   tick=lambda: self.tick(node),
                                   bounded=lambda x: self.bounded(x, node),
                                   fail=lambda code, message: self.error(code, message, node))
            self.event(name, node, method='implicit-midpoint/1', intervals=len(samples),
                       substeps=count, fractional_bits=bits, time_step=format_rational(dt.reference_value),
                       angular_frequency=format_rational(omega.reference_value),
                       damping=format_rational(damping), lower=format_rational(result[0]),
                       upper=format_rational(result[1]), defect=format_rational(result[5]),
                       rounding=format_rational(result[6]), between=format_rational(result[7]),
                       forcing=format_rational(result[8]))
            return tuple(Quantity(x, samples[0].dimension) for x in result)
        if name == 'select_where':
            items, mask = values
            if len(items) != len(mask):
                self.error('SHAPE_MISMATCH', 'one selection flag is required per item', node)
            indices = []
            for i, include in enumerate(mask):
                self.tick(node)
                if self.truth(include, node):
                    indices.append(i)
            self.event(name, node, count=len(items), selected=tuple(indices))
            return self.bounded(tuple(items[i] for i in indices), node)
        if name in {'log_mixture_bounds', 'bootstrap_mean_bounds'}:
            from .ensemble_bounds import bootstrap_means, log_mixture

            def tick():
                self.tick(node)

            def bounded(value):
                return self.bounded(value, node)

            def fail(code, message):
                self.error(code, message, node)

            if name == 'log_mixture_bounds':
                indices, total = self.positive_support(values[0], values[1], node)
                bits = self.integer(values[2], node, 'fractional bit count')
                lo, hi = log_mixture(values[0], values[1], indices, total, bits, self.limits.max_bits,
                                     tick, bounded, fail)
                details = dict(fractional_bits=bits, positive_weights=len(indices))
            else:
                draws = self.integer(values[2], node, 'bootstrap replicates')
                seed = self.integer(values[4], node, 'bootstrap seed')
                left, right = ([self.numeric(x, node)[0] for x in v] for v in values[:2])
                lo, hi, rank = bootstrap_means(left, right, draws, values[3], seed,
                                               self.limits.max_elements, tick, bounded, fail)
                details = dict(replicates=draws, seed=seed, units=len(left), rank=rank,
                               tail=format_rational(values[3]), generator='paired-bootstrap/1')
            self.event(name, node, lower=format_rational(lo), upper=format_rational(hi), **details)
            return self.typed_interval(lo, hi, node)
        if name in {'log_bounds', 'exp_bounds'}:
            from .transcendental import enclose

            bits = self.integer(values[1], node, 'fractional bit count')
            lo, hi = enclose(name, values[0], bits, self.limits.max_bits, lambda: self.tick(node),
                             lambda code, message: self.error(code, message, node))
            self.event(name, node, fractional_bits=bits,
                       lower=format_rational(lo), upper=format_rational(hi))
            return lo, hi
        if name == 'norm_bounds':
            bits = self.integer(values[1], node, 'fractional bit count')
            lo, hi = self.vector_distance(values[0], None, bits, node)
            self.event(name, node, fractional_bits=bits, components=len(values[0]),
                       lower=format_rational(lo), upper=format_rational(hi))
            return self.typed_interval(lo, hi, node)
        if name == 'energy_score_bounds':
            return self.energy_score_bounds(*values, node)
        if name == 'interval_distance':
            a, b, c, d = values
            if self.binary('>', a, b, node) or self.binary('>', c, d, node):
                self.error('INVALID_INTERVAL', 'lower endpoint exceeds upper endpoint', node)
            if self.binary('<', b, c, node):
                return self.binary('-', c, b, node)
            if self.binary('<', d, a, node):
                return self.binary('-', a, d, node)
            return self.binary('-', a, a, node)
        if name in COMPLEX_BUILTINS:
            if name == 'complex':
                component = self.concrete_type(self.checked.expression_types[id(node)]).args[0]
                return self.make_complex(component, self.numeric(values[0], node)[0], self.numeric(values[1], node)[0], node)
            value = values[0]
            if not isinstance(value, ComplexValue):
                self.error('COMPLEX_ARGUMENT', 'intrinsic requires a complex value', node)
            component, real, imag = self.complex_parts(value, node)
            if name == 'real_part': return value.real
            if name == 'imag_part': return value.imag
            if name == 'conjugate': return self.make_complex(component, real, -imag, node)
            def scalar(op, a, b):
                return self.binary(op, a, b, node)
            if name == 'norm_squared':
                norm = scalar('+', scalar('*', real, real), scalar('*', imag, imag))
                result = self.concrete_type(self.checked.expression_types[id(node)])
                return Quantity(norm, result.args[0]) if result.name == 'Quantity' else norm
            other, br, bi = self.complex_parts(values[1], node)
            complex_arithmetic_type('==', complex_type(component), complex_type(other))
            if real == imag == 0 or br == bi == 0:
                self.error('PHASE_UNDEFINED', 'zero has no defined complex phase', node)
            cross = scalar('-', scalar('*', real, bi), scalar('*', imag, br))
            dot = scalar('+', scalar('*', real, br), scalar('*', imag, bi))
            return cross == 0 and dot > 0
        if name in {'proposition', 'assumption_set', 'claim_target', 'evidence', 'formal_evidence_matches'}:
            from scicert.core.language_types import (
                assumption_set_type, check_formal_evidence, claim_target_type, evidence_type, proposition_type,
            )
            if name == 'proposition':
                return proposition_type(values[0], values[1], node.span)
            if name == 'assumption_set':
                return assumption_set_type(values, node.span)
            if name == 'claim_target':
                return claim_target_type(values[0], values[1], node.span)
            if name == 'evidence':
                return evidence_type(values[0], values[1], node.span)
            check_formal_evidence(values[0], values[1], node.span)
            return True
        if name == 'quantity_of':
            value, catalog, member = values
            if not isinstance(value, Quantity):
                self.error('QUANTITY_KIND', 'quantity_of requires an unlabelled quantity', node)
            return KindedQuantity(value.reference_value,value.dimension,quantity_kinds.single(catalog,member))
        if name == 'magnitude_in':
            from .types import unit_info
            value, unit = values
            dimension, scale = unit_info(unit)
            if dimension != value.dimension:
                self.error('MEASURE_DIMENSION', 'the requested unit has different dimensions', node)
            return self.bounded(value.reference_value / scale,node)
        if name == 'affine_point':
            return self.bounded(AffinePoint.from_coordinate(*values), node)
        if name == 'point_coordinate':
            return self.bounded(values[0].coordinate(values[1]), node)
        if name == 'range':
            if not 1 <= len(values) <= 3: self.error('ARGUMENT_COUNT', 'range takes one to three arguments', node)
            integers = [self.integer(value, node, 'range argument') for value in values]
            if len(integers) == 1: integers = [0, integers[0]]
            if len(integers) == 2: integers.append(1)
            if integers[2] == 0: self.error('INVALID_RANGE', 'range step is zero', node)
            start, stop, step = integers
            count = max(0, (stop - start + step - (1 if step > 0 else -1)) // step)
            if count > self.limits.max_elements: self.error('RESOURCE_LIMIT', 'range allocation budget exhausted', node)
            return tuple(Fraction(i) for i in range(start, stop, step))
        if len(values) != 1: self.error('ARGUMENT_COUNT', f'{name} takes one argument', node)
        value = values[0]
        if name == 'abs':
            scalar, dimension, quantity = self.numeric(value, node)
            return _quantity(abs(scalar), dimension, getattr(value,'kinds',())) if quantity else abs(scalar)
        if name == 'len' and type(value) in (tuple, str): return Fraction(len(value))
        if type(value) is not tuple: self.error('ARRAY_REQUIRED', f'{name} requires an array', node)
        if name in ('sum', 'mean'):
            if name == 'mean' and not value:
                self.error('EMPTY_REDUCTION', 'mean needs a nonempty array', node)
            if name == 'mean' and isinstance(value[0], AffinePoint):
                reference = value[0]
                offset = Fraction(0)
                for point in value:
                    self.tick(node)
                    displacement = self.binary('-', point, reference, node)
                    offset = self.bounded(offset + displacement.reference_value, node)
                return self.binary('+', reference, Quantity(offset / len(value), reference.dimension), node)
            if not value:
                result_type = self.checked.expression_types.get(id(node))
                if result_type is not None and result_type.name == 'Complex':
                    return self.make_complex(self.concrete_type(result_type).args[0], Fraction(0), Fraction(0), node)
                if result_type is not None and result_type.name == 'Quantity':
                    return _quantity(Fraction(0), *result_type.args)
                return Fraction(0)
            result = value[0]
            for item in value[1:]:
                self.tick(node); result = self.binary('+', result, item, node)
            return self.binary('/', result, Fraction(len(value)), node) if name == 'mean' else result
        if name in ('min', 'max'):
            if not value: self.error('EMPTY_REDUCTION', f'{name} needs a nonempty array', node)
            result = value[0]
            for item in value[1:]:
                self.tick(node)
                if self.binary('<' if name == 'min' else '>', item, result, node): result = item
            return result
        self.error('UNSUPPORTED_BUILTIN', f'unsupported builtin {name}', node)

    def statements(self, statements, env):
        for statement in statements:
            self.tick(statement)
            kind = statement.kind
            if kind in ('let', 'var'):
                env.define(statement['name'], self.expression(statement['value'], env), kind == 'var', statement)
            elif kind == 'assign':
                cell = env.cell(statement['name'])
                if cell is None or not cell.mutable:
                    self.error('IMMUTABLE_ASSIGNMENT', 'assignment requires a local mutable variable', statement)
                cell.value = self.expression(statement['value'], env)
            elif kind == 'return':
                result = self.expression(statement['value'], env)
                if self.guard is not None and statement['value'].kind == 'bool':
                    self.guard.literal_return(len(self.call_stack))
                raise _Return(result)
            elif kind == 'emit': raise _Emit(self.expression(statement['value'], env))
            elif kind == 'break':
                self.event('break', statement); raise _Break()
            elif kind == 'continue':
                self.event('continue', statement); raise _Continue()
            elif kind == 'expression': self.expression(statement['value'], env)
            elif kind == 'if':
                condition = self.truth(self.expression(statement['condition'], env), statement)
                self.event('branch', statement, selected='then' if condition else 'otherwise')
                if self.guard is not None:
                    previous = self.guard.condition
                    self.guard.condition = (len(self.call_stack), self.guard.last)
                try:
                    self.statements(statement['then'] if condition else statement['otherwise'], _Env(self, env))
                finally:
                    if self.guard is not None:
                        self.guard.condition = previous
            elif kind == 'for':
                values = self.expression(statement['iterable'], env)
                if type(values) is not tuple: self.error('ARRAY_REQUIRED', 'for requires a finite array', statement)
                for index, value in enumerate(values):
                    self.tick(statement)
                    child = _Env(self, env); child.define(statement['name'], value, node=statement)
                    self.event('iteration', statement, iteration=index)
                    if self.guard is not None:
                        self.guard.loops.append((statement['name'], index, statement.span, self.source_of(statement)))
                    try: self.statements(statement['body'], child)
                    except _Continue: continue
                    except _Break: break
                    finally:
                        if self.guard is not None:
                            self.guard.loops.pop()
            elif kind == 'while':
                limit = self.integer(self.expression(statement['limit'], env), statement, 'iteration limit')
                if limit < 0: self.error('INVALID_LIMIT', 'iteration limit must be nonnegative', statement)
                count = 0
                while self.truth(self.expression(statement['condition'], env), statement):
                    if count >= limit: self.error('RESOURCE_LIMIT', 'while iteration limit exhausted', statement)
                    self.event('iteration', statement, iteration=count); count += 1
                    if self.guard is not None:
                        self.guard.loops.append(('while', count-1, statement.span, self.source_of(statement)))
                        prior_condition = self.guard.enter_while(len(self.call_stack))
                    try: self.statements(statement['body'], _Env(self, env))
                    except _Continue: continue
                    except _Break: break
                    finally:
                        if self.guard is not None:
                            self.guard.condition = prior_condition
                            self.guard.loops.pop()
            elif kind == 'scan':
                values = self.expression(statement['iterable'], env)
                if type(values) is not tuple:
                    self.error('ARRAY_REQUIRED', 'ordered collection requires a finite array', statement)
                result = []
                # Reserve the outer tuple once, charge each complete emitted tree once.
                budget = [self.limits.max_elements - len(values)]
                self.event('scan_start', statement, count=len(values))
                for index, value in enumerate(values):
                    try:
                        self.tick(statement)
                        self.event('iteration', statement, iteration=index)
                        if self.guard is not None:
                            self.guard.loops.append((statement['name'], index, statement.span, self.source_of(statement)))
                        child = _Env(self, env)
                        child.define(statement['name'], value, node=statement)
                        try:
                            self.statements(statement['body'], child)
                        except _Emit as emitted:
                            result.append(self.bounded(emitted.value, statement, 1, budget=budget))
                        except (_Return, _Break, _Continue):
                            self.error('CONTROL_BOUNDARY', 'control flow cannot exit a collection', statement)
                        else:
                            self.error('SCAN_RESULT', 'iteration terminated without a value', statement)
                        finally:
                            if self.guard is not None:
                                self.guard.loops.pop()
                    except LanguageError as error:
                        self.failure_event('scan_aborted', statement, index=index, reason=error.code)
                        raise
                env.define(statement['collect'], tuple(result), node=statement)
            elif kind == 'parallel':
                values = self.expression(statement['iterable'], env)
                if type(values) is not tuple: self.error('ARRAY_REQUIRED', 'parallel requires a finite array', statement)
                snapshot = env.snapshot()
                result = []
                # Unused results must respect the same aggregate limit as a scan.
                budget = [self.limits.max_elements - len(values)]
                self.event('parallel_start', statement, tasks=len(values))
                # This reference scheduler is serial, with isolated tasks and input-order collection.
                # It establishes deterministic semantics, not a wall-clock parallel speedup.
                for index, value in enumerate(values):
                    task = _Env(self)
                    for name, cell in snapshot.items():
                        if name != statement['name']: task.define(name, cell.value, False, statement)
                    task.define(statement['name'], value, node=statement)
                    self.event('task_start', statement, index=index)
                    if self.guard is not None:
                        self.guard.loops.append((statement['name'], index, statement.span, self.source_of(statement)))
                    try:
                        try:
                            self.statements(statement['body'], task)
                        except _Emit as emitted:
                            result.append(self.bounded(emitted.value, statement, 1, budget=budget))
                        except (_Return, _Break, _Continue):
                            self.error('CONTROL_BOUNDARY', 'control flow cannot cross a parallel task boundary', statement)
                        else:
                            self.error('MISSING_EMIT', 'parallel task terminated without a value', statement)
                        self.event('task_success', statement, index=index)
                    except LanguageError as error:
                        self.failure_event('task_failed', statement, index=index, reason=error.code)
                        self.failure_event('parallel_aborted', statement,
                                           never_started=tuple(range(index + 1, len(values))))
                        raise
                    finally:
                        if self.guard is not None:
                            self.guard.loops.pop()
                env.define(statement['collect'], tuple(result), node=statement)
            else: self.error('UNSUPPORTED_EXECUTION', f'unsupported statement {kind}', statement)
            if self.track_actions:
                self.last_action = (statement, self.steps, self.trace_count)

    def initialize(self):
        for declaration in self.module.declarations:
            if declaration.kind in ('import', 'scientific'):
                self.error('UNSUPPORTED_EXECUTION', f'{declaration.kind} needs an admitted implementation', declaration)
            if declaration.kind == 'let': self.global_value(declaration['name'], declaration)

    def run(self, binding):
        self.initialize()
        value = self.global_value(binding, None)
        return RunResult(value, tuple(self.trace), self.steps)

    def invoke(self, binding, arguments):
        """Invoke a source/foreign function with explicit named host arguments."""
        self.initialize()
        declaration = self.declarations.get(binding)
        if declaration is None or declaration.kind not in ('function', 'foreign'):
            self.error('NOT_CALLABLE', f'{binding} is not a declared function', declaration)
        if not isinstance(arguments, Mapping) or any(type(name) is not str for name in arguments):
            self.error('ARGUMENT_BINDING', 'arguments must map parameter names to exact values', declaration)
        values = [(name, self.normalize(value)) for name, value in arguments.items()]
        callee = self.global_value(binding, declaration)
        value = self.call(callee, values, declaration)
        return RunResult(value, tuple(self.trace), self.steps)


def execute(module: Module, inputs=None, binding='result', limits=None, bindings=None, arguments=None) -> RunResult:
    """Type-check, bind exact inputs, and execute the admitted source fragment.

    Foreign declarations require explicit ``bindings`` with exactly matching
    signatures. Supplying ``arguments`` invokes the named source/foreign function
    with named exact arguments; omitting it preserves value-binding execution.
    On failure LanguageError carries ``execution_trace`` and ``execution_steps``
    for attempts completed before the error. No failure is converted to success
    or treated as scientific qualification.
    """
    from .checker import check
    checked = check(module, bindings=bindings)
    return _execute_checked(checked, inputs, binding, limits, arguments)


def _execute_checked(checked, inputs, binding, limits, arguments=None, *, origins=None, guard=None, meter=None, archive=None):
    """Run a fresh invocation, optionally reporting costs outside the v1 trace.

    Each admitted tick completes one budget charge, including internal work
    of numerical operations. This does not imply its expression returned.
    A denied tick or call still counts as an attempt. Diagnostic emissions
    suppressed while unwinding a full trace also count as attempts.
    """
    limits = Limits() if limits is None else limits
    if not isinstance(limits, Limits): raise TypeError('limits must be runtime.Limits')
    if meter is not None and type(meter) is not dict:
        raise TypeError('meter must be a dict')
    runner = None
    try:
        runner = _Runner(checked, {} if inputs is None else inputs, limits, origins)
        runner.guard = guard
        runner.archive = archive
        runner.track_actions = meter is not None
        return runner.run(binding) if arguments is None else runner.invoke(binding, arguments)
    except LanguageError as error:
        error.execution_trace = tuple(runner.trace) if runner is not None else ()
        error.execution_steps = runner.steps if runner is not None else 0
        raise
    except (RecursionError, OverflowError) as error:
        failure = LanguageError('RESOURCE_LIMIT', 'host recursion or arithmetic limit reached')
        failure.execution_trace = tuple(runner.trace) if runner is not None else ()
        failure.execution_steps = runner.steps if runner is not None else 0
        raise failure from error
    finally:
        if meter is not None:
            steps = runner.steps if runner is not None else 0
            action = None
            if runner is not None and runner.last_action is not None:
                # Keep one fully evaluated source location even when the
                # following trace append failed. Never retain the value.
                node, step, events = runner.last_action
                action = {"kind": node.kind, "source_start": node.span.start,
                          "source_sha256": runner.source_of(node) or checked.module.source_sha256,
                          "step": step, "events": events}
            meter.update(attempted_events=runner.attempted_events if runner is not None else 0,
                         attempted_calls=runner.calls if runner is not None else 0,
                         attempted_steps=steps, completed_steps=min(steps, limits.max_steps),
                         last_action=action)
