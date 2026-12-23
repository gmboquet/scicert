"""Fail-closed lowering of scientific 1.0 syntax into explicit core objects.

The frontend remains unchanged and continues to reject scientific declarations in
its exact-execution profile.  This separate adapter accepts only the bounded
scientific semantics implemented here.  It performs no model execution and gives
no empirical, physical, native-proof, or reviewer authority to the result.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Mapping

from .errors import VerificationError, require
from .scientific_objects import (
    BOOL,
    INTEGER,
    RATIONAL,
    REAL,
    STRING,
    ArrayType,
    Constant,
    ConstantReference,
    Constraint,
    Dataset,
    Dimension,
    Domain,
    Equation,
    FiniteDistribution,
    MathematicalOperator,
    MeasurementModel,
    Model,
    Observation,
    ObservationOperator,
    ProbabilityAtom,
    QuantityType,
    RandomVariable,
    RecordType,
    ScalarType,
    ScientificContext,
    ScientificType,
    Space,
    TimeDerivative,
    Unit,
    Variable,
    VariableReference,
    apply_operator,
    array,
    binary,
    common_type,
    compatible,
    evaluate,
    literal,
    record,
    unary,
)
from ..language.v1.ast import LanguageError, Module, Node
from ..language.v1.types import unit_info


_NUMERIC_TYPES = {"Integer": INTEGER, "Rational": RATIONAL, "Real": REAL}
_SCALAR_TYPES = {**_NUMERIC_TYPES, "Bool": BOOL, "String": STRING}


def _error(code: str, message: str, node: Node | None = None):
    if node is not None:
        message = f"line {node.span.line}, column {node.span.column}: {message}"
    raise VerificationError(code, message)


def _kind(node, kind: str, code: str = "SCIENTIFIC_SOURCE_SHAPE") -> Node:
    if not isinstance(node, Node) or node.kind != kind:
        _error(code, f"expected {kind}", node if isinstance(node, Node) else None)
    return node


def unit_from_text(text: str, node: Node | None = None) -> Unit:
    """Reuse the frontend's admitted unit parser, retaining exact scale and axes."""
    try:
        dimension, scale = unit_info(text)
    except LanguageError as error:
        _error(error.code, error.message, node)
    return Unit(Dimension(tuple(dimension)), Fraction(scale))


def lower_type(node: Node) -> ScientificType:
    _kind(node, "type", "TYPE_SYNTAX")
    name, arguments = node["name"], node.get("args", ())
    if name in _SCALAR_TYPES:
        if arguments:
            _error("TYPE_ARITY", f"{name} takes no type arguments", node)
        return _SCALAR_TYPES[name]
    if name == "Quantity":
        if len(arguments) != 1 or type(arguments[0]) is not str:
            _error("TYPE_ARITY", "Quantity requires one unit string", node)
        return QuantityType(unit_from_text(arguments[0], node).dimension)
    if name in {"Array", "Vector", "Tensor"}:
        if not 1 <= len(arguments) <= 2 or not isinstance(arguments[0], Node):
            _error("TYPE_ARITY", "array requires an element type and optional shape", node)
        element = lower_type(arguments[0])
        shape = None
        if len(arguments) == 2:
            shape = (arguments[1],) if type(arguments[1]) is int else arguments[1]
            if type(shape) is not tuple or any(type(axis) is not int for axis in shape):
                _error("ARRAY_SHAPE", "scientific array axes must be exact integer literals", node)
        try:
            return ArrayType(element, shape)
        except VerificationError as error:
            _error(error.code, error.message, node)
    _error("UNSUPPORTED_SCIENTIFIC_TYPE", f"type {name} has no scientific-object lowering", node)


def _reference(node: Node, context: ScientificContext, expected, code: str = "SCIENTIFIC_REFERENCE"):
    if node.kind != "name":
        _error(code, "expected a bound scientific object name", node)
    try:
        return context.lookup(node["name"], expected)
    except VerificationError as error:
        _error(error.code, error.message, node)


def _named_arguments(node: Node, operator: MathematicalOperator | TimeDerivative,
                     context: ScientificContext) -> tuple:
    arguments = node["arguments"]
    if type(operator) is TimeDerivative:
        if len(arguments) != 1 or arguments[0].get("name") is not None:
            _error("OPERATOR_ARITY", "time differentiation takes one positional argument", node)
        return (lower_expression(arguments[0]["value"], context),)
    parameters = operator.parameters
    if len(arguments) != len(parameters):
        _error("OPERATOR_ARITY", f"expected {len(parameters)} arguments", node)
    values = {}
    named = False
    for position, argument in enumerate(arguments):
        name = argument.get("name")
        if name is None:
            if named:
                _error("CALL_ARGUMENT_ORDER", "positional argument follows named argument", argument)
            name = parameters[position][0]
        else:
            named = True
        if name in values or name not in {key for key, _ in parameters}:
            _error("CALL_ARGUMENT", f"unknown or duplicate argument {name}", argument)
        values[name] = lower_expression(argument["value"], context)
    return tuple(values[name] for name, _ in parameters)


def lower_expression(node: Node, context: ScientificContext, expected: ScientificType | None = None):
    """Lower one pure expression, resolving every name to an internal object."""
    require(isinstance(node, Node) and type(context) is ScientificContext,
            "SCIENTIFIC_SOURCE_SHAPE")
    kind = node.kind
    if kind == "number":
        try:
            value = Fraction(node["text"])
        except (ValueError, ZeroDivisionError, OverflowError):
            _error("INVALID_EXACT_NUMBER", "invalid exact numeric literal", node)
        inferred = INTEGER if node["text"].isdigit() else RATIONAL
        result_type = inferred
        if expected is not None and expected in _NUMERIC_TYPES.values() and compatible(inferred, expected):
            result_type = expected
        return literal(value, result_type)
    if kind == "quantity":
        unit = unit_from_text(node["unit"], node)
        try:
            reading = Fraction(node["text"])
        except (ValueError, ZeroDivisionError, OverflowError):
            _error("INVALID_EXACT_NUMBER", "invalid exact quantity literal", node)
        result = literal(unit.read(reading))
        if expected is not None:
            require(compatible(result.scientific_type, expected), "UNIT_MISMATCH")
        return result
    if kind == "bool":
        return literal(node["value"], BOOL)
    if kind == "string":
        return literal(node["value"], STRING)
    if kind == "name":
        obj = _reference(node, context, (Variable, Constant), "UNKNOWN_SCIENTIFIC_NAME")
        result = VariableReference(obj) if type(obj) is Variable else ConstantReference(obj)
        if expected is not None and not compatible(result.scientific_type, expected):
            _error("SCIENTIFIC_TYPE_MISMATCH", f"{obj.name} does not have the required type", node)
        return result
    if kind == "array":
        expected_element = expected.element if type(expected) is ArrayType else None
        items = tuple(lower_expression(item, context, expected_element) for item in node["items"])
        try:
            result = array(items, expected_element)
        except VerificationError as error:
            _error(error.code, error.message, node)
        if expected is not None and not compatible(result.scientific_type, expected):
            _error("ARRAY_SHAPE", "array value differs from its declared shape", node)
        return result
    if kind == "record_value":
        values = {}
        for member in node["members"]:
            if member["name"] in values:
                _error("DUPLICATE_RECORD_FIELD", member["name"], member)
            values[member["name"]] = lower_expression(member["value"], context)
        result = record(values)
        if expected is not None and not compatible(result.scientific_type, expected):
            _error("RECORD_TYPE_MISMATCH", "record value differs from its declared type", node)
        return result
    if kind == "unary":
        return unary(node["op"], lower_expression(node["operand"], context))
    if kind == "binary":
        left = lower_expression(node["left"], context)
        right = lower_expression(node["right"], context)
        try:
            result = binary(node["op"], left, right)
        except VerificationError as error:
            _error(error.code, error.message, node)
        if expected is not None and not compatible(result.scientific_type, expected):
            _error("SCIENTIFIC_TYPE_MISMATCH", "expression result differs from its declared type", node)
        return result
    if kind == "conditional":
        condition = lower_expression(node["condition"], context)
        if condition.scientific_type != BOOL:
            _error("SCIENTIFIC_TYPE_MISMATCH", "conditional predicate must be Bool", node)
        then = lower_expression(node["then"], context, expected)
        otherwise = lower_expression(node["otherwise"], context, expected)
        try:
            common_type(then.scientific_type, otherwise.scientific_type)
        except VerificationError as error:
            _error(error.code, error.message, node)
        # A conditional is represented as an explicit pure operator application.
        result_type = common_type(then.scientific_type, otherwise.scientific_type)
        operator = MathematicalOperator(
            f"conditional@{node.span.start}",
            (("condition", BOOL), ("then", result_type), ("otherwise", result_type)),
            result_type,
        )
        return apply_operator(operator, (condition, then, otherwise))
    if kind == "call":
        if node["callee"].kind != "name":
            _error("UNSUPPORTED_SCIENTIFIC_OPERATOR", "only named admitted operators are accepted", node)
        operator = _reference(node["callee"], context, (MathematicalOperator, TimeDerivative),
                              "UNKNOWN_SCIENTIFIC_OPERATOR")
        arguments = _named_arguments(node, operator, context)
        try:
            return apply_operator(operator, arguments)
        except VerificationError as error:
            _error(error.code, error.message, node)
    _error("UNSUPPORTED_SCIENTIFIC_EXPRESSION", f"expression {kind} has no scientific-object lowering", node)


def _properties(node: Node, *, properties_only: bool = False) -> dict[str, Node]:
    properties = {}
    for member in node["members"]:
        if properties_only and member.kind != "property":
            _error("SCIENTIFIC_DECLARATION_FIELDS", f"unexpected {member.kind} member", member)
        if member.kind == "property":
            if member["name"] in properties:
                _error("DUPLICATE_SCIENTIFIC_FIELD", member["name"], member)
            properties[member["name"]] = member
    return properties


def _exact_fields(node: Node, properties: Mapping[str, Node], required: set[str], optional: set[str] = frozenset()):
    if set(properties) - required - optional or required - set(properties):
        _error("SCIENTIFIC_DECLARATION_FIELDS",
               f"required={sorted(required)}, optional={sorted(optional)}, actual={sorted(properties)}", node)


def lower_model(node: Node, context: ScientificContext) -> Model:
    _kind(node, "scientific")
    if node["category"] != "model":
        _error("MODEL_REQUIRED", "expected a model declaration", node)
    properties = _properties(node)
    _exact_fields(node, properties, {"domain"})
    names = set()
    declarations = [member for member in node["members"] if member.kind != "property"]
    for member in declarations:
        if member.kind not in {"model_variable", "equation", "constraint"}:
            _error("UNSUPPORTED_MODEL_MEMBER", member.kind, member)
        if member["name"] in names or member["name"] in properties:
            _error("DUPLICATE_MODEL_MEMBER", member["name"], member)
        names.add(member["name"])

    # Declare all ports before lowering initializers and equations, so references
    # are checked against objects rather than collected as free-name strings.
    scope = context.child()
    variables = {}
    for member in declarations:
        if member.kind == "model_variable":
            variable = Variable(member["name"], lower_type(member["type"]), member["role"])
            scope.define(variable)
            variables[variable.name] = variable
    domain = _reference(properties["domain"]["value"], context, Domain, "MODEL_DOMAIN")

    initialized = {}
    preliminary = scope
    for member in declarations:
        if member.kind != "model_variable":
            continue
        variable = variables[member["name"]]
        initializer = None
        if member["value"] is not None:
            initializer = lower_expression(member["value"], preliminary, variable.value_type)
        initialized[variable.name] = Variable(
            variable.name, variable.value_type, variable.role, variable.space, initializer)
    scope = ScientificContext(initialized.values(), parent=context)

    equations = []
    constraints = []
    for member in declarations:
        if member.kind == "equation":
            left = lower_expression(member["left"], scope)
            right = lower_expression(member["right"], scope)
            try:
                equations.append(Equation(member["name"], left, right))
            except VerificationError as error:
                _error("EQUATION_TYPE_MISMATCH" if error.code == "SCIENTIFIC_TYPE_MISMATCH" else error.code,
                       error.message, member)
        elif member.kind == "constraint":
            constraints.append(Constraint(member["name"], lower_expression(member["value"], scope)))
    try:
        model = Model(node["name"], domain, tuple(initialized.values()), tuple(equations), tuple(constraints))
    except VerificationError as error:
        _error(error.code, error.message, node)
    context.define(model)
    return model


def _closed_value(node: Node, context: ScientificContext):
    expression = lower_expression(node, context)
    try:
        return evaluate(expression)
    except VerificationError as error:
        _error(error.code, "scientific declaration values must be closed and exact", node)


def lower_distribution(node: Node, context: ScientificContext) -> FiniteDistribution:
    _kind(node, "scientific")
    if node["category"] != "distribution":
        _error("DISTRIBUTION_REQUIRED", "expected a distribution declaration", node)
    properties = _properties(node, properties_only=True)
    _exact_fields(node, properties, {"law", "support", "dependence", "atoms"})
    law = properties["law"]["value"]
    if law.kind != "string" or law["value"] != "finite-discrete/v1":
        _error("UNSUPPORTED_PROBABILITY_LAW", "only explicit finite-discrete/v1 atoms are admitted", law)
    dependence = properties["dependence"]["value"]
    if dependence.kind != "string" or dependence["value"] != "explicit-joint":
        _error("UNSUPPORTED_PROBABILITY_DEPENDENCE",
               "a finite joint law must explicitly retain dependence", dependence)
    sample_space = _reference(properties["support"]["value"], context, Space, "PROBABILITY_SAMPLE_SPACE")
    atoms_node = _kind(properties["atoms"]["value"], "array", "PROBABILITY_ATOMS")
    atoms = []
    for item in atoms_node["items"]:
        _kind(item, "record_value", "PROBABILITY_ATOM")
        fields = {}
        for member in item["members"]:
            if member["name"] in fields:
                _error("DUPLICATE_PROBABILITY_ATOM_FIELD", member["name"], member)
            fields[member["name"]] = member["value"]
        if set(fields) != {"value", "probability"}:
            _error("PROBABILITY_ATOM_FIELDS", "atoms require exactly value and probability", item)
        value = _closed_value(fields["value"], context)
        mass = _closed_value(fields["probability"], context)
        if type(mass) not in (int, Fraction) or type(mass) is bool:
            _error("PROBABILITY_MASS", "probability masses must be dimensionless exact numbers", fields["probability"])
        atoms.append(ProbabilityAtom(value, mass))
    try:
        result = FiniteDistribution(node["name"], sample_space, tuple(atoms))
    except VerificationError as error:
        _error(error.code, error.message, node)
    context.define(result)
    return result


def lower_observation(node: Node, context: ScientificContext) -> Observation:
    _kind(node, "scientific")
    if node["category"] != "observation":
        _error("OBSERVATION_REQUIRED", "expected an observation declaration", node)
    properties = _properties(node, properties_only=True)
    _exact_fields(node, properties, {"source", "operator", "errors", "role", "subject", "value"})
    source = _reference(properties["source"]["value"], context, Dataset, "OBSERVATION_SOURCE")
    operator = _reference(properties["operator"]["value"], context, ObservationOperator,
                          "OBSERVATION_OPERATOR")
    errors = _reference(properties["errors"]["value"], context, MeasurementModel, "OBSERVATION_ERRORS")
    subject = _reference(properties["subject"]["value"], context, (Variable, RandomVariable),
                         "OBSERVATION_SUBJECT")
    role_node = properties["role"]["value"]
    if role_node.kind != "string":
        _error("OBSERVATION_ROLE", "observation role must be explicit", role_node)
    value = _closed_value(properties["value"]["value"], context)
    try:
        result = Observation(node["name"], subject, value, source, operator, errors, role_node["value"])
    except VerificationError as error:
        _error(error.code, error.message, node)
    context.define(result)
    return result


def lower_declaration(node: Node, context: ScientificContext):
    """Lower one declaration and return its actual internal scientific object."""
    require(type(context) is ScientificContext, "SCIENTIFIC_CONTEXT_REQUIRED")
    if node.kind == "let":
        annotation = lower_type(node["type"]) if node.get("type") is not None else None
        value = lower_expression(node["value"], context, annotation)
        if annotation is not None and not compatible(value.scientific_type, annotation):
            _error("SCIENTIFIC_TYPE_MISMATCH", f"constant {node['name']} has the wrong type", node)
        result = Constant(node["name"], value)
    elif node.kind == "input":
        result = Variable(node["name"], lower_type(node["type"]), "input")
    elif node.kind == "scientific" and node["category"] == "model":
        return lower_model(node, context)
    elif node.kind == "scientific" and node["category"] == "distribution":
        return lower_distribution(node, context)
    elif node.kind == "scientific" and node["category"] == "observation":
        return lower_observation(node, context)
    elif node.kind == "scientific":
        _error("UNSUPPORTED_SCIENTIFIC_DECLARATION",
               f"{node['category']} has no admitted scientific-object lowering", node)
    else:
        _error("UNSUPPORTED_SCIENTIFIC_DECLARATION", f"{node.kind} is outside this scientific slice", node)
    context.define(result)
    return result


def lower_module(module: Module, context: ScientificContext | None = None) -> ScientificContext:
    """Lower a complete module into a fresh scoped context without executing it."""
    require(type(module) is Module, "SCIENTIFIC_MODULE_REQUIRED")
    if module.language != "1.0":
        _error("UNSUPPORTED_LANGUAGE_VERSION", "scientific-object lowering requires language 1.0")
    result = ScientificContext() if context is None else context.child()
    for declaration in module.declarations:
        lower_declaration(declaration, result)
    return result


def lower_source(source: bytes, context: ScientificContext | None = None) -> ScientificContext:
    """Parse exact source bytes and lower them through the unchanged 1.0 parser."""
    require(type(source) is bytes, "SCIENTIFIC_SOURCE_BYTES")
    from ..language.v1.parser import parse
    return lower_module(parse(source), context)
