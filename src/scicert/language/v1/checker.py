"""Static checking for the experimental exact-computation 1.0 profile.

Every branch is checked before execution. Scientific method profiles and foreign
operations need their own admitted adapters; a parsed declaration is not an
implemented scientific method.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from graphlib import CycleError, TopologicalSorter
from collections.abc import Mapping
from types import MappingProxyType

from .ast import Module, Node, Span, LanguageError
from .affine import point_type, point_chart, arithmetic_type
from .complex import BUILTINS as COMPLEX_BUILTINS, arithmetic_type as complex_arithmetic_type, scalar_type as complex_scalar_type
from . import quantity_kinds
from .types import (Type, INTEGER, RATIONAL, REAL, BOOL, STRING, NUMERIC,
                    quantity_type, quantity_product, array_type, function_type, compatible, join, unit_info,
                    specialize_function, infer_type_arguments, substitute_type, nominal_arguments, validate_specialization, complex_type)

EFFECTS = {"pure", "read", "write", "random", "solver", "service", "interact"}
CLAIM_TYPES = {"Proposition", "AssumptionSet", "ClaimTarget", "Evidence"}
BUILTINS = {"weighted_composition", "interval_distance", "weighted_quantile", "weighted_crps", "weighted_crps_bounds", "sqrt_bounds",
            "norm_bounds", "energy_score_bounds", "log_bounds", "exp_bounds", "log_mixture_bounds",
            "bootstrap_mean_bounds", "select_where", "oscillator_bounds", "replace_fields",
            "range", "len", "sum", "mean", "min", "max", "abs", "affine_point", "point_coordinate", "quantity_of", "magnitude_in",
            "proposition", "assumption_set", "claim_target", "evidence", "formal_evidence_matches"} | COMPLEX_BUILTINS
RESERVED_TYPES = NUMERIC | CLAIM_TYPES | {"Bool", "String", "Array", "Vector", "Tensor", "Quantity", "QuantityProduct", "QuantityRatio", "AffinePoint", "Complex", "Type", "Integer", "Function", "GenericFunction", "Record"}


@dataclass(frozen=True)
class Symbol:
    type: Type
    mutable: bool = False


class _Schemas:
    """Resolve nominal references using the declaring module's schemas."""

    # Only the mutable checker caches validated schemas across expressions.
    validated_types = None

    def validate_type(self, value, node=None):
        """Check reachable instantiated schemas with finite cycle detection.

        Equal recursive specializations close a cycle. Changing type arguments
        must converge within the existing type-work/depth bounds; declarations
        cannot hide an invalid allocation or nested array behind a nominal edge.
        """
        span = node.span if node else Span()
        pending = [(value, 0)]
        visits = 0
        seen = set()
        while pending:
            item, depth = pending.pop()
            visits += 1
            if depth > 128 or visits > 65536:
                raise LanguageError('TYPE_RESOURCE_LIMIT', 'nominal specialization exceeds its node or depth bound', span)
            if not isinstance(item, Type):
                if isinstance(item, tuple):
                    pending.extend((child, depth + 1) for child in item)
                continue
            if item in seen or (self.validated_types is not None and item in self.validated_types):
                continue
            seen.add(item)
            validate_specialization(item, span)
            if item.name in self.structure_parameters:
                variables = self.structure_parameters[item.name]
                arguments = nominal_arguments(item)
                if len(arguments) != len(variables):
                    raise LanguageError('TYPE_ARITY', 'nominal type has an incomplete parameter list', span)
                substitutions = dict(zip(variables, arguments))
                members = (self.records[item.name].args[0] if item.name in self.records
                           else tuple(self.enums[item.name].items()))
                # Each member is a (name, type-or-payload) pair.
                payload = tuple(t for _, t in members)
                if substitutions:
                    payload = substitute_type(payload, substitutions)
                pending.append((payload, depth + 1))
            pending.append((item.args, depth + 1))
        if self.validated_types is not None:
            self.validated_types.update(seen)
        return value

    def structure_type(self, name):
        if name in self.inline_records:
            return self.records[name]
        variables = self.structure_parameters[name]
        return Type(name, (variables,)) if variables else Type(name)

    def record_fields(self, typ):
        if typ.name == "Record":
            return typ.args[0]
        fields = self.records[typ.name].args[0]
        parameters = self.structure_parameters[typ.name]
        return substitute_type(fields, dict(zip(parameters, nominal_arguments(typ)))) if parameters else fields

    def enum_cases(self, typ):
        return substitute_type(tuple(self.enums[typ.name].items()),
                               dict(zip(self.structure_parameters[typ.name], nominal_arguments(typ))))


@dataclass(frozen=True)
class CheckedModule(_Schemas):
    module: Module
    binding_types: Mapping
    expression_types: Mapping
    input_types: Mapping
    records: Mapping
    enums: Mapping
    functions: Mapping
    foreign_bindings: Mapping = field(default_factory=dict)
    structure_parameters: Mapping = field(default_factory=dict)
    inline_records: frozenset = frozenset()


class Checker(_Schemas):
    def __init__(self, module, input_types=None, bindings=None):
        self.module = module
        self.declarations = {}
        self.environment = {}
        self.expression_types = {}
        self.records, self.enums, self.aliases, self.functions, self.input_types = {}, {}, {}, {}, {}
        self.active = set()
        self.type_active = set()
        self.supplied_types = {} if input_types is None else input_types
        self.supplied_bindings = {} if bindings is None else bindings
        self.foreign_bindings = {}
        self.call_edges = {}
        self.current_function = None
        self.depth = 0
        self.alias_expansions = 0
        self.alias_nodes = 0
        self.type_parameters = {}
        self.structure_parameters = {}
        self.inline_records = frozenset()
        self.equality_requirements = {}
        self.schemas_ready = False
        self.validated_types = set()

    def error(self, code, message, node=None):
        raise LanguageError(code, message, node.span if node else Span())

    def need(self, actual, expected, node):
        if not compatible(actual, expected):
            self.error("TYPE_MISMATCH", f"expected {expected}, received {actual}", node)

    def effects(self, node):
        values = tuple(node.get("effects", ("pure",)))
        if not values or len(values) != len(set(values)) or not set(values) <= EFFECTS:
            self.error("INVALID_EFFECTS", "effects must be distinct admitted names", node)
        if "pure" in values and len(values) != 1:
            self.error("INVALID_EFFECTS", "pure cannot be combined with another effect", node)
        return values

    def unit_dimension(self, text, node):
        try:
            return unit_info(text)[0]
        except LanguageError as error:
            self.error(error.code, error.message, node)

    def resolve_type(self, node):
        self.alias_nodes += 1
        if self.alias_nodes > 65536:
            self.error('TYPE_RESOURCE_LIMIT', 'type resolution exceeds its node bound', node)
        if node.kind == "function_type":
            return function_type([self.resolve_type(t) for t in node["parameters"]],
                                 self.resolve_type(node["result"]), self.effects(node))
        if node.kind != "type":
            self.error("TYPE_SYNTAX", "expected a type", node)
        name, args = node["name"], node.get("args", ())
        if name in self.type_parameters:
            if args:
                self.error("TYPE_ARITY", "a type parameter cannot take arguments", node)
            value = self.type_parameters[name]
            if type(value) is int or value.name == '$SizeVariable':
                self.error('GENERIC_KIND', 'a size index cannot be used as a type', node)
            return value
        if name in NUMERIC | {"Bool", "String"}:
            if args:
                self.error("TYPE_ARITY", f"{name} has no type arguments", node)
            return Type(name)
        if name == 'Complex':
            if len(args) != 1 or not isinstance(args[0], Node):
                self.error('TYPE_ARITY', 'Complex requires one scalar component type', node)
            return complex_type(self.resolve_type(args[0]))
        if name == "AffinePoint":
            if len(args) != 2 or not all(type(arg) is str for arg in args):
                self.error("TYPE_ARITY", "AffinePoint requires a unit and origin digest", node)
            try:
                return point_type(point_chart(args[0])[0], args[1])
            except LanguageError as error:
                self.error(error.code, error.message, node)
        if name == "Quantity":
            if len(args) not in (1,3) or not all(type(arg) is str for arg in args):
                self.error("TYPE_ARITY", "Quantity requires a unit, optionally followed by a catalog digest and member", node)
            kinds = quantity_kinds.single(*args[1:]) if len(args) == 3 else ()
            return quantity_type(self.unit_dimension(args[0], node),kinds)
        if name in {"QuantityProduct","QuantityRatio"}:
            if len(args) != 2 or not all(isinstance(arg, Node) for arg in args):
                self.error("TYPE_ARITY", f"{name} requires two quantity types", node)
            left, right = (self.resolve_type(arg) for arg in args)
            if left.name != "Quantity" or right.name != "Quantity":
                self.error("TYPE_MISMATCH", f"{name} requires two quantity types", node)
            return quantity_product(left,right,1 if name == "QuantityProduct" else -1,node.span)
        if name in CLAIM_TYPES:
            from scicert.core.language_types import (
                assumption_set_type, claim_target_type, evidence_type, proposition_type,
            )
            try:
                if name == "Proposition":
                    if len(args) != 2 or not all(type(arg) is str for arg in args):
                        self.error("TYPE_ARITY", "Proposition requires exact subject and target strings", node)
                    return proposition_type(args[0], args[1], node.span)
                if name == "AssumptionSet":
                    if not all(isinstance(arg, Node) for arg in args):
                        self.error("TYPE_ARITY", "AssumptionSet arguments must be Proposition types", node)
                    return assumption_set_type(tuple(self.resolve_type(arg) for arg in args), node.span)
                if name == "ClaimTarget":
                    if len(args) != 2 or not all(isinstance(arg, Node) for arg in args):
                        self.error("TYPE_ARITY", "ClaimTarget requires Proposition and AssumptionSet types", node)
                    return claim_target_type(self.resolve_type(args[0]), self.resolve_type(args[1]), node.span)
                if len(args) != 2 or not isinstance(args[0], Node) or type(args[1]) is not str:
                    self.error("TYPE_ARITY", "Evidence requires a ClaimTarget type and authority string", node)
                return evidence_type(self.resolve_type(args[0]), args[1], node.span)
            except LanguageError as error:
                self.error(error.code, error.message, node)
        if name in {"Array", "Tensor", "Vector"}:
            if not 1 <= len(args) <= 2 or not isinstance(args[0], Node):
                self.error("TYPE_ARITY", "array requires an element type and optional shape", node)
            element = self.resolve_type(args[0])
            shape = None
            if len(args) == 2:
                raw_shape = args[1] if isinstance(args[1], tuple) else (args[1],)
                shape = tuple(self.resolve_size(axis, node, axis_name=isinstance(args[1],tuple)) for axis in raw_shape)
            return validate_specialization(array_type(element, shape), node.span)
        if name in self.aliases:
            return self.resolve_alias(node)
        decl = self.declarations.get(name)
        if decl is not None and decl.kind in {"record", "enum"}:
            variables = self.structure_parameters[name]
            if len(args) != len(variables):
                self.error("TYPE_ARITY", f"{name} requires {len(variables)} type arguments", node)
            arguments = self.generic_arguments(decl, args, node)
            template = self.structure_type(name)
            result = validate_specialization(substitute_type(template, dict(zip(variables, arguments))), node.span)
            return self.validate_type(result, node) if self.schemas_ready else result
        if args:
            self.error("UNSUPPORTED_GENERIC_TYPE", f"generic {name} is not yet admitted by this execution profile", node)
        self.error("UNSUPPORTED_TYPE", f"type {name} has no admitted implementation in this profile", node)

    def prepare_layouts(self):
        """Keep the native record ABI for concrete acyclic declarations.

        The first pass builds compact field references, including forward
        references under aliases. Expand concrete records in dependency order.
        A cycle, or a dependency on one, stays a source-owned nominal reference.
        """
        concrete = {name for name in self.records if not self.structure_parameters[name]}

        def dependencies(value):
            if isinstance(value, Type):
                if value.name in concrete:
                    yield value.name
                yield from dependencies(value.args)
            elif isinstance(value, tuple):
                for part in value:
                    yield from dependencies(part)

        order = TopologicalSorter({n: set(dependencies(self.records[n].args)) for n in sorted(concrete)})
        try:
            order.prepare()
        except CycleError:
            # get_ready() still returns exactly the nodes outside blocked paths.
            pass
        inline = {}

        def expand(value):
            if isinstance(value, Type):
                if value.name in inline:
                    return inline[value.name]
                return Type(value.name, expand(value.args))
            if isinstance(value, tuple):
                return tuple(expand(item) for item in value)
            return value

        while order.is_active():
            for name in order.get_ready():
                inline[name] = expand(self.records[name])
                order.done(name)
        for name, schema in self.records.items():
            self.records[name] = expand(schema)
        for name, cases in self.enums.items():
            self.enums[name] = MappingProxyType({case: expand(payload) for case, payload in cases.items()})
        self.inline_records = frozenset(inline)

    def constructor_signature(self, name, case=None):
        result = self.structure_type(name)
        if case is None:
            fields = self.records[name].args[0]
            signature = function_type([typ for _, typ in fields], result, names=[key for key, _ in fields])
        else:
            signature = function_type(self.enums[name][case], result)
        variables = self.structure_parameters[name]
        return Type("GenericFunction", (signature, variables)) if variables else signature

    def alias_parameters(self, decl):
        parameters = decl.get("generics", ())
        names = [p["name"] for p in parameters]
        if len(names) != len(set(names)) or set(names) & RESERVED_TYPES:
            self.error("INVALID_GENERIC_PARAMETER", "generic parameter names must be distinct and cannot shadow built-in types", decl)
        for parameter in parameters:
            bound = parameter["type"]
            if bound.kind != "type" or bound["name"] not in {'Type','Integer'} or bound.get("args"):
                self.error("UNSUPPORTED_GENERIC_BOUND", "generic parameters require Type or Integer bounds", parameter)
            if bound['name']=='Integer' and parameter['name'] in BUILTINS:
                self.error('INVALID_GENERIC_PARAMETER', 'size indices cannot shadow intrinsics', parameter)
        return names

    def generic_variables(self, decl):
        names = self.alias_parameters(decl)
        return tuple(Type('$SizeVariable' if p['type']['name']=='Integer' else '$TypeVariable',
                          (decl['name'], name)) for p,name in zip(decl.get('generics',()),names))

    def resolve_size(self, argument, node, *, axis_name=False):
        if isinstance(argument, Node) and argument.kind=='type' and not argument.get('args'):
            argument = self.type_parameters.get(argument['name'])
        elif isinstance(argument, str) and axis_name:
            argument = self.type_parameters.get(argument)
        if type(argument) is int and 0 <= argument <= 65536:
            return argument
        if isinstance(argument, Type) and argument.name=='$SizeVariable':
            return argument
        self.error('GENERIC_KIND', 'size indices require bounded nonnegative Integer arguments', node)

    def generic_arguments(self, decl, args, node):
        result=[]
        for parameter,argument in zip(decl.get('generics',()),args):
            if parameter['type']['name']=='Integer':
                result.append(self.resolve_size(argument,node))
            else:
                if not isinstance(argument,Node):
                    self.error('TYPE_ARGUMENT', 'Type arguments must be types', node)
                result.append(self.resolve_type(argument))
        return tuple(result)

    def resolve_alias(self, node):
        name, args = node["name"], node.get("args", ())
        decl = self.declarations[name]
        names = self.alias_parameters(decl)
        if len(args) != len(names):
            self.error("TYPE_ARITY", f"{name} requires {len(names)} type arguments", node)
        # Bound total expansion work as well as depth, including unused aliases.
        self.alias_expansions += 1
        if self.alias_expansions > 4096 or len(self.type_active) >= 64:
            self.error("TYPE_RESOURCE_LIMIT", "type alias expansion exceeds the admitted bound", node)
        resolved = self.generic_arguments(decl,args,node)
        if name in self.type_active:
            self.error("TYPE_CYCLE", f"cyclic type definition {name}", node)
        self.type_active.add(name)
        outer_parameters = self.type_parameters
        self.type_parameters = dict(zip(names,resolved))
        try:
            return validate_specialization(self.resolve_type(self.aliases[name]), node.span)
        finally:
            self.type_parameters = outer_parameters
            self.type_active.remove(name)

    def prepare_structure(self, decl):
        name = decl["name"]
        if name in self.records or name in self.enums:
            return
        parameters = self.alias_parameters(decl)
        variables = self.structure_parameters[name]
        outer_parameters = self.type_parameters
        self.type_parameters = dict(zip(parameters, variables))
        try:
            if decl.kind == "record":
                fields = []
                for member in decl["members"]:
                    if member["name"] in {key for key, _ in fields}:
                        self.error("DUPLICATE_FIELD", member["name"], member)
                    fields.append((member["name"], self.resolve_type(member["type"])))
                self.records[name] = Type(name, (tuple(fields), variables) if variables else (tuple(fields),))
            else:
                cases = {}
                for case in decl["cases"]:
                    if case["name"] in cases:
                        self.error("DUPLICATE_CASE", case["name"], case)
                    cases[case["name"]] = tuple(self.resolve_type(t) for t in case["types"])
                self.enums[name] = MappingProxyType(cases)
        finally:
            self.type_parameters = outer_parameters

    def signature(self, node):
        generic_names = self.alias_parameters(node)
        variables = self.generic_variables(node) if generic_names else ()
        outer_parameters = self.type_parameters
        self.type_parameters = {**outer_parameters, **dict(zip(generic_names, variables))}
        try:
            result = self._signature(node)
            return Type("GenericFunction", (result, variables)) if variables else result
        finally:
            self.type_parameters = outer_parameters

    def _signature(self, node):
        parameters = node["parameters"]
        names = [p["name"] for p in parameters]
        if len(names) != len(set(names)):
            self.error("DUPLICATE_PARAMETER", "parameter names must be unique", node)
        if any(name in self.type_parameters and isinstance(self.type_parameters[name],Type)
               and self.type_parameters[name].name=='$SizeVariable' for name in names):
            self.error('DUPLICATE_PARAMETER', 'value parameters cannot shadow static size indices', node)
        return function_type([self.resolve_type(p["type"]) for p in parameters],
                             self.resolve_type(node["result"]), self.effects(node), names)

    def admit_foreign(self, decl, signature):
        """Match a declaration to an explicitly supplied immutable host binding."""
        from .runtime import ForeignBinding
        name = decl["binding"]
        binding = self.supplied_bindings.get(name)
        if binding is None:
            self.error("UNKNOWN_FOREIGN_BINDING", f"no admitted binding for {name}", decl)
        if not isinstance(binding, ForeignBinding):
            self.error("INVALID_FOREIGN_BINDING", f"binding {name} is not a ForeignBinding", decl)
        if binding.name != name:
            self.error("FOREIGN_BINDING_MISMATCH", "binding registry key and binding name differ", decl)
        if binding.signature != signature:
            self.error("FOREIGN_SIGNATURE_MISMATCH",
                       f"source signature {signature} differs from binding signature {binding.signature}", decl)
        self.foreign_bindings[name] = binding
        return signature

    def global_type(self, name, node):
        if name in self.environment:
            return self.environment[name].type
        decl = self.declarations.get(name)
        if decl is None:
            self.error("UNKNOWN_NAME", f"unbound name {name}", node)
        if name in self.active:
            self.error("DEPENDENCY_CYCLE", f"cyclic binding {name}", node)
        self.active.add(name)
        try:
            if decl.kind == "let":
                expected = self.resolve_type(decl["type"]) if decl.get("type") else None
                result = self.expr(decl["value"], {}, frozenset(), expected)
                if expected:
                    self.need(result, expected, decl)
                    result = expected
            elif decl.kind == "input":
                result = self.resolve_type(decl["type"])
                self.input_types[name] = result
                if name in self.supplied_types:
                    supplied = self.supplied_types[name]
                    if not isinstance(supplied, Type):
                        self.error("INVALID_INPUT_TYPE", f"input type for {name} is not a language Type", decl)
                    self.need(supplied, result, decl)
            elif decl.kind in {"function", "foreign"}:
                result = self.signature(decl)
                if decl.kind == "foreign":
                    self.admit_foreign(decl, result)
            elif decl.kind == "record":
                result = self.constructor_signature(name)
            else:
                self.error("NOT_A_VALUE", f"{name} is a {decl.kind}, not a value", node)
            self.environment[name] = Symbol(result)
            return result
        finally:
            self.active.remove(name)

    def expr(self, node, env, effects=frozenset(), expected=None):
        self.depth += 1
        if self.depth > 128:
            self.error("TYPE_RESOURCE_LIMIT", "expression checking depth exceeded", node)
        try:
            result = self._expr(node, env, effects, expected)
            self.validate_type(result, node)
            self.expression_types[id(node)] = result
            return result
        finally:
            self.depth -= 1

    def _expr(self, n, env, effects, expected):
        kind = n.kind
        if kind == "number":
            result = RATIONAL if any(c in n["text"] for c in ".eE") else INTEGER
            return expected if expected and expected.name in NUMERIC and compatible(result, expected) else result
        if kind == "bool":
            return BOOL
        if kind == "string":
            return STRING
        if kind == "quantity":
            return quantity_type(self.unit_dimension(n["unit"], n))
        if kind == "name":
            name = n["name"]
            if self.current_function and name not in env:
                self.call_edges[self.current_function].update(self.function_references(name))
            return env[name].type if name in env else self.global_type(name, n)
        if kind == "array":
            items = n["items"]
            target = expected.args[0] if expected and expected.name == "Array" else None
            if not items:
                if target is None:
                    self.error("EMPTY_ARRAY_TYPE", "empty array needs an element type annotation", n)
                return array_type(target, (0,))
            item_types = [self.expr(item, env, effects, target) for item in items]
            element = item_types[0]
            for other in item_types[1:]:
                element = join(element, other, n.span)
            if element.name == "Array":
                if element.args[1] is None:
                    self.error("ARRAY_SHAPE", "nested array shape must be determined", n)
                return array_type(element.args[0], (len(items),) + element.args[1])
            return array_type(element, (len(items),))
        if kind == "record_value":
            declared = dict(self.record_fields(expected)) if expected is not None and expected.name in self.records else None
            fields = {}
            for member in n["members"]:
                name = member["name"]
                if name in fields:
                    self.error("DUPLICATE_FIELD", name, member)
                if declared is not None and name not in declared:
                    self.error("UNKNOWN_FIELD", name, member)
                field_type = None if declared is None else declared[name]
                value = member["value"]
                actual = self.expr(value, env, effects, field_type)
                if field_type is not None:
                    self.need(actual, field_type, value)
                fields[name] = actual
            if declared is not None:
                missing = declared.keys() - fields.keys()
                if missing:
                    self.error("MISSING_FIELD", ", ".join(sorted(missing)), n)
                return expected
            return Type("Record", (tuple(fields.items()),))
        if kind == "unary":
            value = self.expr(n["operand"], env, effects)
            if n["op"] == "not":
                self.need(value, BOOL, n)
                return BOOL
            if value.name not in NUMERIC | {"Quantity", "Complex"}:
                self.error("TYPE_MISMATCH", "numeric unary operator needs a numerical value", n)
            return value
        if kind == "binary":
            left, right = self.expr(n["left"], env, effects), self.expr(n["right"], env, effects)
            op = n["op"]
            if 'Complex' in {left.name, right.name}:
                if op not in {'+', '-', '*', '/', '==', '!='}:
                    self.error('COMPLEX_OPERATION', 'complex values admit arithmetic and equality; order and power need an admitted rule', n)
                try:
                    return complex_arithmetic_type(op, left, right)
                except LanguageError as error:
                    self.error(error.code, error.message, n)
            if op in {"and", "or"}:
                self.need(left, BOOL, n)
                self.need(right, BOOL, n)
                return BOOL
            if op in {"==", "!=", "<", "<=", ">", ">="}:
                join(left, right, n.span)
                if op in {"==", "!="} and not self.equatable(left):
                    self.error("UNRESOLVED_COMPARISON", "function values have no admitted extensional equality", n)
                if op not in {"==", "!="} and left.name not in NUMERIC | {"Quantity", "AffinePoint", "String"}:
                    self.error("TYPE_MISMATCH", "ordered comparison requires ordered scalar values", n)
                return BOOL
            if op in {"+", "-"}:
                if "AffinePoint" in {left.name, right.name}:
                    try:
                        return arithmetic_type(op, left, right)
                    except LanguageError as error:
                        self.error(error.code, error.message, n)
                result = join(left, right, n.span)
                if result.name not in NUMERIC | {"Quantity"}:
                    self.error("TYPE_MISMATCH", "addition/subtraction require numeric or compatible quantity values", n)
                return result
            if op in {"*", "/"}:
                if left.name in NUMERIC and right.name in NUMERIC:
                    result = join(left, right, n.span)
                    return RATIONAL if op == "/" and result == INTEGER else result
                if left.name not in NUMERIC | {"Quantity"} or right.name not in NUMERIC | {"Quantity"}:
                    self.error("TYPE_MISMATCH", "product needs scalar numeric or quantity values", n)
                return quantity_product(left,right,1 if op == "*" else -1,n.span)
            if op == "^":
                self.need(right, INTEGER, n)
                if left.name in NUMERIC:
                    exponent = self.constant_integer(n["right"])
                    if left == INTEGER and exponent is not None and exponent >= 0:
                        return INTEGER
                    return REAL if left.name == "Real" else RATIONAL
                if left.name != "Quantity":
                    self.error("TYPE_MISMATCH", "power requires a numeric base", n)
                exponent = self.constant_integer(n["right"])
                if exponent is None or abs(exponent) > 32:
                    self.error("DIMENSIONAL_EXPONENT", "dimensional power requires a constant integer exponent within32", n)
                return quantity_product(INTEGER,left,exponent,n.span)
            self.error("UNSUPPORTED_OPERATOR", op, n)
        if kind == "conditional":
            self.need(self.expr(n["condition"], env, effects), BOOL, n)
            left = self.expr(n["then"], env, effects, expected)
            return join(left, self.expr(n["otherwise"], env, effects, expected or left), n.span)
        if kind == "field":
            base = n["value"]
            if base.kind == "name" and base["name"] not in env and base["name"] in self.enums:
                name = base["name"]
                if n["name"] not in self.enums[name]:
                    self.error("UNKNOWN_CASE", n["name"], n)
                args = self.enums[name][n["name"]]
                if args:
                    return self.constructor_signature(name, n["name"])
                if self.structure_parameters[name]:
                    if expected is None or expected.name != name:
                        self.error("GENERIC_INFERENCE", "a generic nullary case requires a contextual enum type", n)
                    return expected
                return Type(name)
            value = self.expr(base, env, effects)
            if value.name == "Record" or value.name in self.records:
                fields = dict(self.record_fields(value))
                if n["name"] not in fields:
                    self.error("UNKNOWN_FIELD", n["name"], n)
                return fields[n["name"]]
            self.error("TYPE_MISMATCH", "field access needs a declared record or enum", n)
        if kind == "index":
            value = self.expr(n["value"], env, effects)
            if value.name != "Array":
                self.error("TYPE_MISMATCH", "indexing requires an array", n)
            for index in n["indices"]:
                self.need(self.expr(index, env, effects), INTEGER, index)
            element, shape = value.args
            if shape is None:
                if len(n["indices"]) != 1:
                    self.error("ARRAY_SHAPE", "multiple indices need a statically known array rank", n)
                return element
            if len(n["indices"]) > len(shape):
                self.error("ARRAY_SHAPE", "too many indices", n)
            tail = shape[len(n["indices"]):]
            return array_type(element, tail) if tail else element
        if kind == "call":
            return self.call(n, env, effects, expected)
        if kind == "lambda":
            signature = self.signature(n)
            for name in sorted(self.free_names(n["body"], {p["name"] for p in n["parameters"]})):
                if name in env and env[name].mutable:
                    self.error("MUTABLE_CAPTURE", f"closure captures mutable variable {name}", n)
            self.function_body(n, signature, env)
            return signature
        if kind == "match":
            return self.match(n, env, effects, expected)
        self.error("UNSUPPORTED_EXPRESSION", f"expression {kind} is not admitted", n)

    def replace_fields(self, call, arguments, env, effects):
        if len(arguments) < 2 or arguments[0].get("name") is not None:
            self.error("CALL_ARGUMENT", "give one record followed by named replacements", call)
        source = self.expr(arguments[0]["value"], env, effects)
        if source.name != "Record" and source.name not in self.records:
            self.error("TYPE_MISMATCH", "replace_fields requires a record", arguments[0])
        fields = dict(self.record_fields(source))
        seen = set()
        for argument in arguments[1:]:
            key = argument.get("name")
            if key is None:
                self.error("CALL_ARGUMENT", "name each replacement field", argument)
            if key not in fields:
                self.error("UNKNOWN_FIELD", key, argument)
            if key in seen:
                self.error("DUPLICATE_ARGUMENT", key, argument)
            seen.add(key)
            actual = self.expr(argument["value"], env, effects, fields[key])
            self.need(actual, fields[key], argument)
        return source

    def call(self, n, env, effects, expected=None):
        callee, arguments = n["callee"], n["arguments"]
        if callee.kind == "name" and callee["name"] in BUILTINS and callee["name"] not in env:
            if callee["name"] == "replace_fields":
                return self.replace_fields(n, arguments, env, effects)
            if any(arg.get("name") is not None for arg in arguments):
                self.error("CALL_ARGUMENT", "intrinsics use positional arguments", n)
            target = expected.args[0] if callee["name"] == "complex" and expected is not None and expected.name == "Complex" else None
            values = [self.expr(arg["value"], env, effects, target) for arg in arguments]
            name = callee["name"]
            if name == "weighted_composition":
                if len(values) != 3:
                    self.error("CALL_ARITY", "weighted_composition needs shapes, flat likelihoods and target", n)
                self.need(values[0], array_type(RATIONAL), n)
                self.need(values[1], array_type(RATIONAL), n)
                self.need(values[2], INTEGER, n)
                return array_type(RATIONAL)
            if name in COMPLEX_BUILTINS:
                count = 2 if name in {"complex", "same_phase"} else 1
                if len(values) != count:
                    self.error("CALL_ARGUMENT", f"{name} requires {count} positional arguments", n)
                try:
                    if name == "complex":
                        component = join(*values, n.span)
                        if component.name == "$TypeVariable":
                            self.error("COMPLEX_COMPONENT_TYPE", "unrestricted Type values do not establish numeric components", n)
                        if target is not None:
                            self.need(component, target, n)
                            component = target
                        return complex_type(component)
                    if any(value.name != "Complex" for value in values):
                        self.error("COMPLEX_ARGUMENT", f"{name} requires complex values", n)
                    component = values[0].args[0]
                    if name in {"real_part", "imag_part"}:
                        return component
                    if name == "conjugate":
                        return values[0]
                    if name == "norm_squared":
                        return complex_scalar_type("*", component, component)
                    complex_scalar_type("+", component, values[1].args[0])
                    return BOOL
                except LanguageError as error:
                    self.error(error.code, error.message, n)
            if name in {"proposition", "assumption_set", "claim_target", "evidence", "formal_evidence_matches"}:
                from scicert.core.language_types import (
                    assumption_set_type, check_formal_evidence, claim_target_type, evidence_type, proposition_type,
                )
                if name == "proposition":
                    if len(arguments) != 2 or any(arg["value"].kind != "string" for arg in arguments):
                        self.error("PROPOSITION_ARGUMENT", "proposition requires literal subject and target strings", n)
                    return proposition_type(arguments[0]["value"]["value"], arguments[1]["value"]["value"], n.span)
                if name == "assumption_set":
                    return assumption_set_type(values, n.span)
                if name == "claim_target":
                    if len(values) != 2:
                        self.error("CALL_ARITY", "claim_target requires a Proposition and AssumptionSet", n)
                    return claim_target_type(values[0], values[1], n.span)
                if name == "evidence":
                    if len(values) != 2 or arguments[1]["value"].kind != "string":
                        self.error("EVIDENCE_ARGUMENT", "evidence requires a ClaimTarget and literal authority", n)
                    return evidence_type(values[0], arguments[1]["value"]["value"], n.span)
                if len(values) != 2:
                    self.error("CALL_ARITY", "formal_evidence_matches requires a target and evidence", n)
                check_formal_evidence(values[0], values[1], n.span)
                return BOOL
            if name in {"quantity_of","magnitude_in"}:
                count = 3 if name == "quantity_of" else 2
                if len(values) != count or values[0].name != "Quantity" or any(a["value"].kind != "string" for a in arguments[1:]):
                    self.error("QUANTITY_ARGUMENT", f"{name} requires a quantity and literal identifiers or unit", n)
                if name == "quantity_of":
                    if len(values[0].args) != 1:
                        self.error("QUANTITY_KIND", "the quantity already has a kind", n)
                    kinds = quantity_kinds.single(*(a["value"]["value"] for a in arguments[1:]))
                    return quantity_type(values[0].args[0],kinds)
                if self.unit_dimension(arguments[1]["value"]["value"],n) != values[0].args[0]:
                    self.error("MEASURE_DIMENSION", "the requested unit has different dimensions", n)
                return RATIONAL
            if name in {"affine_point", "point_coordinate"}:
                count = 3 if name == "affine_point" else 2
                if len(values) != count or any(a["value"].kind != "string" for a in arguments[1:]):
                    self.error("AFFINE_POINT_ARGUMENT", "supply the coordinate or point, literal unit and any required origin", n)
                try:
                    axes = point_chart(arguments[1]["value"]["value"])[0]
                    if name == "affine_point":
                        self.need(values[0], REAL, n)
                        return point_type(axes, arguments[2]["value"]["value"])
                    if values[0].name != "AffinePoint" or values[0].args[0] != axes:
                        self.error("MEASURE_DIMENSION", "coordinate chart and point must have the same axes", n)
                    return RATIONAL
                except LanguageError as error:
                    self.error(error.code, error.message, n)
            if name == "oscillator_bounds":
                if len(values) != 7:
                    self.error("CALL_ARITY", "supply accelerations, errors, dt, omega, damping, substeps and bits", n)
                acceleration = quantity_type(self.unit_dimension("m/s^2", n))
                for i in (0, 1):
                    self.need(values[i], array_type(acceleration), arguments[i])
                a, b = values[0].args[1], values[1].args[1]
                if a and b and type(a[0]) is int and type(b[0]) is int and a[0] != b[0]:
                    self.error("SHAPE_MISMATCH", "one radius per acceleration interval", n)
                self.need(values[2], quantity_type(self.unit_dimension("s", n)), arguments[2])
                self.need(values[3], quantity_type(self.unit_dimension("1/s", n)), arguments[3])
                self.need(values[4], REAL, arguments[4])
                self.need(values[5], INTEGER, arguments[5])
                self.need(values[6], INTEGER, arguments[6])
                return array_type(acceleration, (9,))
            if name == "select_where":
                if len(values) != 2:
                    self.error("CALL_ARITY", "select_where needs a vector and a Boolean mask", n)
                for vector in values:
                    if vector.name != "Array" or (vector.args[1] and len(vector.args[1]) != 1):
                        self.error("SHAPE_MISMATCH", "select_where takes one-dimensional vectors", n)
                self.need(values[1].args[0], BOOL, arguments[1])
                a, b = values[0].args[1], values[1].args[1]
                if a and b and type(a[0]) is int and type(b[0]) is int and a[0] != b[0]:
                    self.error("SHAPE_MISMATCH", "one selection flag is required per item", n)
                return array_type(values[0].args[0])
            if name in {"log_mixture_bounds", "bootstrap_mean_bounds"}:
                mixture = name == "log_mixture_bounds"
                if len(values) != (3 if mixture else 5):
                    self.error("CALL_ARITY", f"wrong number of arguments to {name}", n)
                for vector in values[:2]:
                    if vector.name != "Array" or (vector.args[1] and len(vector.args[1]) != 1):
                        self.error("SHAPE_MISMATCH", f"{name} needs two vectors", n)
                first, second = values[:2]
                a, b = first.args[1], second.args[1]
                if a and b and type(a[0]) is int and type(b[0]) is int and a[0] != b[0]:
                    self.error("SHAPE_MISMATCH", f"{name} needs equal lengths", n)
                self.need(values[2], INTEGER, arguments[2])
                item = join(first.args[0], second.args[0], n.span)
                if mixture:
                    self.need(item, REAL, n)
                else:
                    self.need(values[3], REAL, arguments[3])
                    self.need(values[4], INTEGER, arguments[4])
                    if item.name not in NUMERIC | {"Quantity"}:
                        self.error("TYPE_MISMATCH", "bootstrap endpoints must be numbers or quantities", n)
                if item.name in NUMERIC:
                    item = join(item, RATIONAL, n.span)
                return array_type(item, (2,))
            if name in {"log_bounds", "exp_bounds"}:
                if len(values) != 2:
                    self.error("CALL_ARITY", f"{name} needs a scalar and fractional bit count", n)
                self.need(values[0], REAL, arguments[0])
                self.need(values[1], INTEGER, arguments[1])
                return array_type(join(values[0], RATIONAL, n.span), (2,))
            if name in {"norm_bounds", "energy_score_bounds"}:
                scoring = name == "energy_score_bounds"
                if len(values) != (4 if scoring else 2):
                    self.error("CALL_ARITY", f"{name} needs {4 if scoring else 2} arguments", n)
                self.need(values[-1], INTEGER, arguments[-1])
                vector = values[-2]
                if vector.name != "Array" or (vector.args[1] is not None and len(vector.args[1]) != 1):
                    self.error("CALL_ARGUMENT", "expected a one-dimensional vector", n)
                element, width = vector.args
                if element.name not in NUMERIC | {"Quantity"}:
                    self.error("CALL_ARGUMENT", "use numbers or commensurate coordinate differences", n)
                if scoring:
                    matrix, weights = values[:2]
                    if matrix.name != "Array" or matrix.args[1] is None or len(matrix.args[1]) != 2:
                        self.error("CALL_ARGUMENT", "expected a rectangular member-by-component matrix", n)
                    if weights.name != "Array" or (weights.args[1] is not None and len(weights.args[1]) != 1):
                        self.error("CALL_ARGUMENT", "expected a vector of weights", n)
                    self.need(weights.args[0], REAL, arguments[1])
                    rows, cols = matrix.args[1]
                    for dim, shape in ((rows, weights.args[1]), (cols, width)):
                        if shape and type(dim) is int and type(shape[0]) is int and dim != shape[0]:
                            self.error("SHAPE_MISMATCH", "match weights to members and target to columns", n)
                    element = join(element, matrix.args[0], n.span)
                    if element.name in NUMERIC:
                        element = join(element, weights.args[0], n.span)
                if element.name in NUMERIC:
                    element = join(element, RATIONAL, n.span)
                return array_type(element, (2,))
            if name == "sqrt_bounds":
                if len(values) != 2:
                    self.error("CALL_ARITY", "sqrt_bounds needs a value and a fractional bit count", n)
                self.need(values[1], INTEGER, arguments[1])
                value = values[0]
                if value.name in NUMERIC:
                    root = join(value, RATIONAL, n.span)
                elif value.name == "Quantity":
                    axes = value.args[0]
                    kinds = value.args[1] if len(value.args) == 2 else ()
                    if any(x % 2 for x in axes) or any(power % 2 for _, _, power in kinds):
                        self.error("SQRT_DIMENSION", "all dimension and quantity-kind powers must be even", n)
                    root = quantity_type(tuple(x // 2 for x in axes),
                                         tuple((c, m, power // 2) for c, m, power in kinds))
                else:
                    self.error("CALL_ARGUMENT", "expected a scalar number or a squared quantity", n)
                return array_type(root, (2,))
            if name == "interval_distance":
                if len(values) != 4:
                    self.error("CALL_ARITY", "interval_distance requires two pairs of endpoints", n)
                common = values[0]
                for other in values[1:]:
                    common = join(common, other, n.span)
                if common.name == "AffinePoint":
                    return arithmetic_type("-", common, common)
                if common.name not in NUMERIC | {"Quantity"}:
                    self.error("CALL_ARGUMENT", "expected ordered scalar, quantity or point endpoints", n)
                return common
            if name in {"weighted_quantile", "weighted_crps", "weighted_crps_bounds"}:
                arity = 4 if name == "weighted_crps_bounds" else 3
                if len(values) != arity:
                    self.error("CALL_ARITY", f"{name} requires {arity} arguments", n)
                samples, weights = values[:2]
                for vector in (samples, weights):
                    if vector.name != "Array" or (vector.args[1] is not None and len(vector.args[1]) != 1):
                        self.error("CALL_ARGUMENT", "use one-dimensional sample and weight arrays", n)
                if samples.args[0].name not in NUMERIC | {"Quantity", "AffinePoint"}:
                    self.error("CALL_ARGUMENT", "expected ordered numbers, quantities or points", n)
                self.need(weights.args[0], REAL, arguments[1])
                ns, nw = samples.args[1], weights.args[1]
                if ns and nw and type(ns[0]) is int and type(nw[0]) is int and ns[0] != nw[0]:
                    self.error("SHAPE_MISMATCH", "one weight is required for each sample", n)
                if name == "weighted_quantile":
                    self.need(values[2], REAL, arguments[2])
                    return samples.args[0]
                common = samples.args[0]
                for target in values[2:]:
                    common = join(common, target, n.span)
                if common.name == "AffinePoint":
                    score = arithmetic_type("-", common, common)
                elif common.name in NUMERIC:
                    score = join(join(common, weights.args[0], n.span), RATIONAL, n.span)
                else:
                    score = common
                return array_type(score, (2,)) if name == "weighted_crps_bounds" else score
            if name == "range":
                if not 1 <= len(values) <= 3:
                    self.error("CALL_ARITY", "range accepts one to three integers", n)
                for value in values:
                    self.need(value, INTEGER, n)
                if len(arguments)==1 and arguments[0]['value'].kind=='name':
                    bound=self.type_parameters.get(arguments[0]['value']['name'])
                    if isinstance(bound,Type) and bound.name=='$SizeVariable':
                        return array_type(INTEGER,(bound,))
                return array_type(INTEGER)
            if name == "len":
                if len(values) != 1 or values[0].name not in {"Array", "String"}:
                    self.error("CALL_ARGUMENT", "len requires one array or string", n)
                return INTEGER
            if len(values) != 1:
                self.error("CALL_ARITY", f"{name} requires one argument", n)
            value = values[0]
            if name != "abs":
                if value.name != "Array" or value.args[1] is not None and len(value.args[1]) != 1:
                    self.error("CALL_ARGUMENT", f"{name} requires a one-dimensional array", n)
                value = value.args[0]
            if value.name == "AffinePoint" and name in {"mean", "min", "max"}:
                return value
            if value.name == 'Complex' and name in {'sum','mean'}:
                return complex_arithmetic_type('/', value, INTEGER) if name=='mean' else value
            if value.name not in NUMERIC | {"Quantity"}:
                self.error("CALL_ARGUMENT", f"{name} requires numerical values", n)
            return RATIONAL if name == "mean" and value == INTEGER else value
        signature = self.expr(callee, env, effects)
        generic = signature if signature.name == "GenericFunction" else None
        if generic is not None:
            signature = generic.args[0]
        if signature.name != "Function":
            self.error("NOT_CALLABLE", str(signature), n)
        types, result, required, names = signature.args
        if not (set(required) - {"pure"}) <= effects:
            self.error("UNDECLARED_EFFECT", f"call requires {required}", n)
        if len(arguments) != len(types):
            self.error("CALL_ARITY", f"expected {len(types)} arguments, received {len(arguments)}", n)
        assigned = set()
        actual_types = list(types)
        checked_arguments = []
        deferred = []
        inferred = {}
        named = False
        for position, argument in enumerate(arguments):
            key = argument.get("name")
            if key is None:
                if named:
                    self.error("CALL_ARGUMENT_ORDER", "positional argument follows named argument", argument)
                index = position
            else:
                named = True
                if key not in names:
                    self.error("UNKNOWN_ARGUMENT", str(key), argument)
                index = names.index(key)
            if index in assigned:
                self.error("DUPLICATE_ARGUMENT", str(key or index), argument)
            assigned.add(index)
            try:
                actual = self.expr(argument["value"], env, effects, None if generic else types[index])
            except LanguageError as error:
                if generic is None or error.code not in {"EMPTY_ARRAY_TYPE", "GENERIC_INFERENCE"}:
                    raise
                deferred.append((index, argument))
                continue
            if generic:
                infer_type_arguments(types[index], actual, generic.args[1], inferred, argument.span)
            actual_types[index] = actual
            checked_arguments.append((index, actual, argument))
        if generic:
            if expected is not None:
                infer_type_arguments(result, expected, set(generic.args[1]) - inferred.keys(), inferred, n.span)
            for index, argument in deferred:
                target = substitute_type(types[index], inferred)
                unknown = {key: Type("$Unresolved") for key in generic.args[1] if key not in inferred}
                informative = target.args[0] if target.name=='Array' else target
                if substitute_type(informative, unknown) != informative:
                    self.error("GENERIC_INFERENCE", "empty arrays need an independently inferred element type", argument)
                actual = self.expr(argument["value"], env, effects, target)
                actual_types[index] = actual
                checked_arguments.append((index, actual, argument))
            signature, substitutions = specialize_function(generic, actual_types, n.span, expected)
            unbound = {v:Type('$Unresolved') for v in generic.args[1] if v not in self.type_parameters.values()}
            values = tuple(substitutions.values())
            if substitute_type(values, unbound) != values:
                self.error('GENERIC_INFERENCE', 'generic arguments require independent type or size information', n)
            types, result, _, _ = signature.args
        for index, actual, argument in checked_arguments:
            self.need(actual, types[index], argument)
        if self.current_function and callee.kind == "name" and callee["name"] not in env and callee["name"] in self.functions:
            self.call_edges[self.current_function].add(callee["name"])
        return result

    @staticmethod
    def constant_integer(node):
        if node.kind == "number" and node["text"].isdigit():
            return int(node["text"])
        if node.kind == "unary" and node["op"] in {"+", "-"}:
            value = Checker.constant_integer(node["operand"])
            return value * (-1 if node["op"] == "-" else 1) if value is not None else None
        if node.kind == "binary" and node["op"] in {"+", "-", "*", "^"}:
            left = Checker.constant_integer(node["left"])
            right = Checker.constant_integer(node["right"])
            if left is None or right is None or max(abs(left), abs(right)) > 65536:
                return None
            if node["op"] == "+":
                return left + right
            if node["op"] == "-":
                return left - right
            if node["op"] == "*":
                return left * right
            if 0 <= right <= 32 and left.bit_length() * right <= 4096:
                return left ** right
        return None

    def function_references(self, name, seen=None):
        seen = set() if seen is None else seen
        if name in seen:
            return set()
        seen.add(name)
        if name in self.functions:
            return {name}
        node = self.declarations.get(name)
        if node is not None and node.kind == "let":
            return set().union(*(self.function_references(n, seen) for n in self.free_names(node["value"])))
        return set()

    def equality_dependencies(self, value, requirements, budget):
        """Compute the type parameters needed for structural equality.

        Nominal schemas refer to a finite fixed point, rather than recursively
        expanding fields. This also handles nonregular recursion such as
        Tree<Array<T>> without assuming that unseen payloads are equatable.
        """
        budget[0] -= 1
        if budget[0] < 0:
            self.error('TYPE_RESOURCE_LIMIT', 'equality schema analysis exceeds its node bound')
        if value.name in {'Function', 'GenericFunction'}:
            return None
        if value.name == '$TypeVariable':
            return {value}
        if value.name == 'Array':
            children = (value.args[0],)
        elif value.name == 'Record':
            children = tuple(t for _, t in value.args[0])
        elif value.name in requirements:
            needed = requirements[value.name]
            if needed is None:
                return None
            substitutions = dict(zip(self.structure_parameters[value.name], nominal_arguments(value)))
            children = tuple(substitutions[v] for v in needed)
        else:
            return set()
        result = set()
        for child in children:
            found = self.equality_dependencies(child, requirements, budget)
            if found is None:
                return None
            result.update(found)
        return result

    def prepare_equality(self):
        requirements = {name: set() for name in self.structure_parameters}
        budget = [65536]
        while True:
            updated = {}
            for name in requirements:
                fields = (tuple(t for _, t in self.records[name].args[0]) if name in self.records
                          else tuple(t for payload in self.enums[name].values() for t in payload))
                needed = set()
                for typ in fields:
                    found = self.equality_dependencies(typ, requirements, budget)
                    if found is None:
                        needed = None
                        break
                    needed.update(found)
                updated[name] = needed
            if updated == requirements:
                self.equality_requirements = updated
                return
            requirements = updated

    def equatable(self, value):
        return self.equality_dependencies(value, self.equality_requirements, [65536]) == set()

    @staticmethod
    def names_in(value):
        if isinstance(value, Node):
            return ({value["name"]} if value.kind == "name" else set()) | Checker.names_in(value.fields)
        if isinstance(value, Mapping):
            return set().union(*(Checker.names_in(v) for v in value.values()))
        if isinstance(value, (tuple, list)):
            return set().union(*(Checker.names_in(v) for v in value))
        return set()

    def components(self, resolution):
        """Check all selected port declarations in their resolved lexical environment."""
        from .scientific_components import declarations

        cached = getattr(self, "_checked_components", None)
        if cached is None or cached[0] is not resolution:
            cached = self._checked_components = (resolution, declarations(self, resolution))
        return cached[1]

    @staticmethod
    def reservoir_premises(system):
        """Select a theorem by normalized typed roles. Never infer a rate from its spelling."""
        from .studies.proof_premises import Match

        return Match(system)

    def measurement(self, graph, name, fields, types, support, payload):
        """Bind temporal and response semantics after dimensional and role checks."""
        from .measurement_clock import lower

        return lower(graph, name, fields, types, support, payload)

    def investigation(self, resolution, questions):
        """Check scientific expressions in the same lexical and type environment as their question."""
        from .investigations import lower
        return lower(self, resolution, questions)

    @staticmethod
    def free_names(value, bound=frozenset()):
        """Free value references, respecting function, block and pattern scopes."""
        bound = set(bound)
        if isinstance(value, tuple):
            result = set()
            for item in value:
                result |= Checker.free_names(item, bound)
                if isinstance(item, Node) and item.kind in {"let", "var", "parallel", "scan"}:
                    bound.add(item["collect"] if item.kind in {"parallel", "scan"} else item["name"])
            return result
        if isinstance(value, Mapping):
            return set().union(*(Checker.free_names(v, bound) for v in value.values()))
        if not isinstance(value, Node):
            return set()
        if value.kind == "name":
            return {value["name"]} - bound
        if value.kind == "assign":
            return ({value["name"]} - bound) | Checker.free_names(value["value"], bound)
        if value.kind == "lambda":
            names = bound | {p["name"] for p in value["parameters"]}
            return Checker.free_names(value["body"], names) | Checker.free_names(value.get("limit"), names)
        if value.kind in {"for", "parallel", "scan"}:
            return Checker.free_names(value["iterable"], bound) | Checker.free_names(value["body"], bound | {value["name"]})
        if value.kind == "arm":
            return Checker.free_names(value["value"], bound | set(value["pattern"].get("bindings", ())))
        return Checker.free_names(value.fields, bound)

    def match(self, n, env, effects, expected):
        subject = self.expr(n["value"], env, effects)
        covered, wildcard, result = set(), False, None
        for index, arm in enumerate(n["arms"]):
            pattern = arm["pattern"]
            local = dict(env)
            if pattern.kind == "wildcard":
                if wildcard or index != len(n["arms"]) - 1:
                    self.error("OVERLAPPING_PATTERN", "wildcard must appear once and last", pattern)
                wildcard = True
            elif pattern.kind == "pattern":
                pieces = pattern["name"].split(".")
                case = pieces[-1]
                if subject.name not in self.enums or len(pieces) > 1 and ".".join(pieces[:-1]) != subject.name or case not in self.enums[subject.name]:
                    self.error("PATTERN_TYPE", "pattern is not a constructor of the subject enum", pattern)
                if case in covered:
                    self.error("OVERLAPPING_PATTERN", case, pattern)
                covered.add(case)
                types = dict(self.enum_cases(subject))[case]
                bindings = pattern["bindings"]
                if len(types) != len(bindings) or len(bindings) != len(set(bindings)):
                    self.error("PATTERN_ARITY", "constructor binding count or names are invalid", pattern)
                for name, t in zip(bindings, types):
                    if name in self.type_parameters and isinstance(self.type_parameters[name],Type) and self.type_parameters[name].name=='$SizeVariable':
                        self.error('DUPLICATE_BINDING', 'static size indices cannot be pattern bindings', pattern)
                    local[name] = Symbol(t)
            else:
                t = self.expr(pattern, env, effects)
                join(t, subject, pattern.span)
                from fractions import Fraction
                key = (pattern.kind, Fraction(pattern["text"]) if pattern.kind == "number" else pattern["value"])
                if key in covered:
                    self.error("OVERLAPPING_PATTERN", "duplicate literal", pattern)
                covered.add(key)
            t = self.expr(arm["value"], local, effects, expected)
            result = t if result is None else join(result, t, arm.span)
        exhaustive = wildcard or subject == BOOL and {("bool", True), ("bool", False)} <= covered
        exhaustive = exhaustive or subject.name in self.enums and set(self.enums[subject.name]) <= covered
        if not exhaustive:
            self.error("NONEXHAUSTIVE_MATCH", "match omits possible values", n)
        return result

    def block(self, statements, env, expected, effects, *, loop=0, parallel=False, protected=frozenset()):
        env = dict(env)
        declared = set()
        flow = {"normal"}
        for statement in statements:
            k = statement.kind
            outcomes = {"normal"}
            if k in {"let", "var"}:
                name = statement["name"]
                if name in self.type_parameters and isinstance(self.type_parameters[name],Type) and self.type_parameters[name].name=='$SizeVariable':
                    self.error('DUPLICATE_BINDING', 'static size indices cannot be shadowed', statement)
                if name in declared or name in BUILTINS:
                    self.error("DUPLICATE_BINDING", name, statement)
                t = self.resolve_type(statement["type"]) if statement.get("type") else None
                actual = self.expr(statement["value"], env, effects, t)
                if t:
                    self.need(actual, t, statement)
                env[name] = Symbol(t or actual, k == "var")
                declared.add(name)
                protected = protected - {name}
            elif k == "assign":
                name = statement["name"]
                if name not in env or not env[name].mutable:
                    self.error("IMMUTABLE_ASSIGNMENT", name, statement)
                if name in protected:
                    self.error("PARALLEL_MUTATION", "parallel task cannot modify an outer variable", statement)
                self.need(self.expr(statement["value"], env, effects, env[name].type), env[name].type, statement)
            elif k in {"return", "emit"}:
                if (k == "return" and parallel) or (k == "emit" and not parallel):
                    self.error("CONTROL_BOUNDARY", f"{k} crosses a task boundary", statement)
                actual = self.expr(statement["value"], env, effects, expected)
                if expected:
                    self.need(actual, expected, statement)
                outcomes = {k}
            elif k == "expression":
                self.expr(statement["value"], env, effects)
            elif k == "if":
                self.need(self.expr(statement["condition"], env, effects), BOOL, statement)
                outcomes = set()
                for branch in [statement["then"], statement["otherwise"]]:
                    outcomes |= self.block(branch, env, expected, effects, loop=loop, parallel=parallel, protected=protected)[0]
            elif k in {"break", "continue"}:
                if not loop:
                    self.error("CONTROL_BOUNDARY", f"{k} requires a sequential loop within this task", statement)
                outcomes = {k}
            elif k in {"for", "parallel", "scan"}:
                name = statement['name']
                if name in self.type_parameters and isinstance(self.type_parameters[name],Type) and self.type_parameters[name].name=='$SizeVariable':
                    self.error('DUPLICATE_BINDING', 'static size indices cannot be loop bindings', statement)
                collection = self.expr(statement["iterable"], env, effects)
                if collection.name != "Array":
                    self.error("ITERATION_TYPE", "for iterates over a finite array", statement)
                element, shape = collection.args
                if shape and len(shape) > 1:
                    element = array_type(element, shape[1:])
                local = dict(env)
                local[statement["name"]] = Symbol(element)
                if k in {"parallel", "scan"}:
                    # An ordered collection inherits any surrounding isolation boundary.
                    isolated = frozenset(env) if k == "parallel" else protected
                    result_flow, _ = self.block(statement["body"], local, None, effects, loop=0,
                                                parallel=True, protected=isolated)
                    if result_flow != {"emit"}:
                        code = "PARALLEL_RESULT" if k == "parallel" else "SCAN_RESULT"
                        self.error(code, "every normal collection path must emit one result", statement)
                    emitted = []
                    def collect(value):
                        if isinstance(value, Node):
                            if value.kind == "emit":
                                emitted.append(self.expression_types[id(value["value"])])
                            elif value.kind not in {"parallel", "scan", "lambda"}:
                                collect(value.fields)
                        elif isinstance(value, Mapping):
                            for v in value.values():
                                collect(v)
                        elif isinstance(value, tuple):
                            for v in value:
                                collect(v)
                    collect(statement["body"])
                    out = emitted[0]
                    for t in emitted[1:]:
                        out = join(out, t, statement.span)
                    name = statement["collect"]
                    if name in env or name in declared or (k == "scan" and (
                            name == statement["name"] or name in BUILTINS or name in self.type_parameters)):
                        self.error("DUPLICATE_BINDING", name, statement)
                    env[name] = Symbol(array_type(out, (shape[0],) if shape else None))
                    declared.add(name)
                else:
                    self.block(statement["body"], local, expected, effects, loop=loop + 1, parallel=parallel, protected=protected)
            elif k == "while":
                self.need(self.expr(statement["condition"], env, effects), BOOL, statement)
                self.need(self.expr(statement["limit"], env, effects), INTEGER, statement)
                self.block(statement["body"], env, expected, effects, loop=loop + 1, parallel=parallel, protected=protected)
            else:
                self.error("UNSUPPORTED_STATEMENT", k, statement)
            if "normal" in flow:
                flow = (flow - {"normal"}) | outcomes
        return flow, env

    def function_body(self, node, signature, outer=None):
        previous = self.type_parameters
        if signature.name == "GenericFunction":
            signature, variables = signature.args
            self.type_parameters = dict(zip(self.alias_parameters(node), variables))
        try:
            self._function_body(node, signature, outer)
        finally:
            self.type_parameters = previous

    def _function_body(self, node, signature, outer=None):
        types, result, effects, names = signature.args
        env = dict(outer or {})
        for name,value in self.type_parameters.items():
            if isinstance(value,Type) and value.name=='$SizeVariable':
                env[name]=Symbol(INTEGER)
        for name, t in zip(names, types):
            env[name] = Symbol(t)
        if node.get("limit") is not None:
            self.need(self.expr(node["limit"], env, frozenset()), INTEGER, node)
        flow, _ = self.block(node["body"], env, result, frozenset(effects) - {"pure"})
        if flow != {"return"}:
            self.error("MISSING_RETURN", "every normal function path must return a value", node)

    def run(self):
        if self.module.language != "1.0":
            self.error("UNSUPPORTED_LANGUAGE_VERSION", "this profile requires source language1.0")
        if not isinstance(self.supplied_types, Mapping):
            self.error("INVALID_INPUT_TYPES", "input_types must map source names to language types")
        if not isinstance(self.supplied_bindings, Mapping):
            self.error("INVALID_FOREIGN_BINDINGS", "bindings must map qualified names to ForeignBinding objects")
        for decl in self.module.declarations:
            if decl.kind in {"import", "scientific"}:
                self.error("UNSUPPORTED_" + decl.kind.upper(), f"{decl.kind} requires a pinned admitted adapter", decl)
            name = decl["name"]
            if name in self.declarations or name in BUILTINS or name in RESERVED_TYPES:
                self.error("DUPLICATE_DECLARATION", name, decl)
            self.declarations[name] = decl
            if decl.kind == "type_alias":
                self.alias_parameters(decl)
                self.aliases[name] = decl["type"]
        # Register every nominal header first. Mutually recursive schemas may
        # then use each other's identities without unfolding their members.
        for decl in self.module.declarations:
            if decl.kind in {"record", "enum"}:
                self.structure_parameters[decl['name']] = self.generic_variables(decl)
        for decl in self.module.declarations:
            if decl.kind in {"record", "enum"}:
                self.prepare_structure(decl)
        self.prepare_layouts()
        self.schemas_ready = True
        for name in self.structure_parameters:
            self.validate_type(self.structure_type(name), self.declarations[name])
        self.prepare_equality()
        for name in self.aliases:
            decl = self.declarations[name]
            # Check even unused templates. Type parameters can occur only in
            # type positions; concrete instantiations are checked again in full.
            arguments = tuple(0 if p['type']['name']=='Integer' else Node("type", {"name": "Integer", "args": ()}, p.span)
                              for p in decl.get("generics", ()))
            self.resolve_type(Node("type", {"name": name, "args": arguments}, decl.span))
        for name, decl in self.declarations.items():
            if decl.kind in {"function", "foreign"}:
                signature = self.signature(decl)
                if decl.kind == "foreign":
                    self.admit_foreign(decl, signature)
                else:
                    self.functions[name] = decl
                    self.call_edges[name] = set()
                self.environment[name] = Symbol(signature)
        for name, decl in self.declarations.items():
            if decl.kind in {"input", "let"}:
                self.global_type(name, decl)
        if set(self.supplied_types) - set(self.input_types):
            self.error("UNKNOWN_INPUT", "input types include undeclared names")
        for name, node in self.functions.items():
            self.current_function = name
            self.function_body(node, self.environment[name].type)
        self.current_function = None
        for name in self.functions:
            seen = set()
            def reaches(current):
                for other in self.call_edges[current]:
                    if other == name:
                        return True
                    if other not in seen:
                        seen.add(other)
                        if reaches(other):
                            return True
                return False
            if reaches(name) and self.functions[name].get("limit") is None:
                self.error("RECURSION_LIMIT_REQUIRED", f"recursive function {name} needs limit(count)", self.functions[name])
        return CheckedModule(self.module, MappingProxyType({k: v.type for k, v in self.environment.items()}),
                             MappingProxyType(self.expression_types), MappingProxyType(self.input_types),
                             MappingProxyType(self.records), MappingProxyType(self.enums), MappingProxyType(self.functions),
                             MappingProxyType(self.foreign_bindings), MappingProxyType(self.structure_parameters),
                             self.inline_records)


def check(module, input_types=None, bindings=None):
    return Checker(module, input_types, bindings).run()


def resolve_type(annotation):
    return Checker(Module(b"", "types", "1", ())).resolve_type(annotation)
