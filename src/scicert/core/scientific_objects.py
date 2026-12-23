"""Explicit mathematical objects for typed scientific source correspondence.

This module is deliberately independent of the language frontend.  It represents
exact dimensions, units, spaces, expressions, equations, finite probability laws
and observations as objects with checkable structure.  It does not infer physical
meaning from identifiers, execute models, or turn observations into empirical
evidence.  Non-finite probability laws and unproved function-space membership
remain outside this bounded slice.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from types import MappingProxyType
from typing import Any, Mapping

from .errors import VerificationError, require


_NUMERIC_ORDER = {"Integer": 0, "Rational": 1, "Real": 2}
_ROLES = frozenset({"parameter", "state", "input", "output"})
_OBSERVATION_ROLES = frozenset({"fitting", "calibration", "validation", "confirmation"})


def _name(value: Any, code: str = "SCIENTIFIC_OBJECT_NAME") -> str:
    require(type(value) is str and bool(value) and len(value) <= 256, code)
    return value


def _fraction(value: Any, code: str = "EXACT_RATIONAL_REQUIRED") -> Fraction:
    require(type(value) in (int, Fraction, str), code)
    try:
        result = value if type(value) is Fraction else Fraction(value)
    except (TypeError, ValueError, ZeroDivisionError, OverflowError):
        raise VerificationError(code) from None
    require(max(abs(result.numerator).bit_length(), result.denominator.bit_length()) <= 16384,
            "EXACT_RATIONAL_RESOURCE_LIMIT")
    return result


@dataclass(frozen=True)
class Dimension:
    """Seven exact SI exponents, shared by scalar and compound objects."""

    exponents: tuple[Fraction, ...]

    def __post_init__(self):
        require(type(self.exponents) is tuple and len(self.exponents) == 7,
                "SCIENTIFIC_DIMENSION_ARITY")
        normalized = tuple(_fraction(entry, "SCIENTIFIC_DIMENSION_EXPONENT")
                           for entry in self.exponents)
        require(all(abs(entry) <= 127 for entry in normalized), "SCIENTIFIC_DIMENSION_LIMIT")
        object.__setattr__(self, "exponents", normalized)

    @classmethod
    def of(cls, *exponents: Any) -> Dimension:
        return cls(tuple(exponents))

    def __add__(self, other: Dimension) -> Dimension:
        require(type(other) is Dimension, "SCIENTIFIC_DIMENSION_REQUIRED")
        return Dimension(tuple(a + b for a, b in zip(self.exponents, other.exponents, strict=True)))

    def __sub__(self, other: Dimension) -> Dimension:
        require(type(other) is Dimension, "SCIENTIFIC_DIMENSION_REQUIRED")
        return Dimension(tuple(a - b for a, b in zip(self.exponents, other.exponents, strict=True)))

    def power(self, exponent: int) -> Dimension:
        require(type(exponent) is int and abs(exponent) <= 32, "DIMENSIONAL_EXPONENT")
        return Dimension(tuple(entry * exponent for entry in self.exponents))


DIMENSIONLESS = Dimension((Fraction(0),) * 7)
TIME_DIMENSION = Dimension.of(0, 0, 1, 0, 0, 0, 0)


@dataclass(frozen=True)
class Unit:
    """A positive exact scale from source readings to reference differences.

    Affine point origins are intentionally not guessed here.  Existing affine
    unit APIs remain responsible for point/offset semantics.
    """

    dimension: Dimension
    scale: Fraction = Fraction(1)

    def __post_init__(self):
        require(type(self.dimension) is Dimension, "SCIENTIFIC_DIMENSION_REQUIRED")
        object.__setattr__(self, "scale", _fraction(self.scale, "UNIT_SCALE"))
        require(self.scale > 0, "UNIT_SCALE")

    def read(self, value: Any) -> Quantity:
        return Quantity(self.scale * _fraction(value), self.dimension)

    def convert(self, value: Quantity, destination: Unit) -> Quantity:
        require(type(value) is Quantity and type(destination) is Unit,
                "UNIT_CONVERSION", "quantity and destination unit required")
        require(value.dimension == self.dimension == destination.dimension, "UNIT_MISMATCH")
        return Quantity(value.reference_value / destination.scale, destination.dimension)


@dataclass(frozen=True)
class Quantity:
    """An exact value already expressed in reference-unit differences."""

    reference_value: Fraction
    dimension: Dimension

    def __post_init__(self):
        object.__setattr__(self, "reference_value", _fraction(self.reference_value))
        require(type(self.dimension) is Dimension, "SCIENTIFIC_DIMENSION_REQUIRED")


class ScientificType:
    """Marker base class for admitted mathematical value types."""


@dataclass(frozen=True)
class ScalarType(ScientificType):
    kind: str

    def __post_init__(self):
        require(self.kind in _NUMERIC_ORDER or self.kind in {"Bool", "String"},
                "UNSUPPORTED_SCIENTIFIC_TYPE", self.kind)


INTEGER = ScalarType("Integer")
RATIONAL = ScalarType("Rational")
REAL = ScalarType("Real")
BOOL = ScalarType("Bool")
STRING = ScalarType("String")


@dataclass(frozen=True)
class QuantityType(ScientificType):
    dimension: Dimension

    def __post_init__(self):
        require(type(self.dimension) is Dimension, "SCIENTIFIC_DIMENSION_REQUIRED")


DIMENSIONLESS_QUANTITY = QuantityType(DIMENSIONLESS)


@dataclass(frozen=True)
class ArrayType(ScientificType):
    element: ScientificType
    shape: tuple[int, ...] | None = None

    def __post_init__(self):
        require(type(self.element) is ScientificType or isinstance(self.element, ScientificType),
                "SCIENTIFIC_TYPE_REQUIRED")
        if self.shape is not None:
            require(type(self.shape) is tuple and bool(self.shape), "ARRAY_SHAPE")
            require(all(type(axis) is int and 0 <= axis <= 65536 for axis in self.shape), "ARRAY_SHAPE")
            size = 1
            for axis in self.shape:
                size *= axis
            require(size <= 65536, "ARRAY_RESOURCE_LIMIT")


@dataclass(frozen=True)
class RecordType(ScientificType):
    fields: tuple[tuple[str, ScientificType], ...]

    def __post_init__(self):
        require(type(self.fields) is tuple, "RECORD_TYPE_FIELDS")
        names = []
        for name, field_type in self.fields:
            _name(name, "RECORD_FIELD_NAME")
            require(isinstance(field_type, ScientificType), "SCIENTIFIC_TYPE_REQUIRED")
            names.append(name)
        require(len(names) == len(set(names)), "DUPLICATE_RECORD_FIELD")
        object.__setattr__(self, "fields", tuple(sorted(self.fields, key=lambda field: field[0])))


TypeAnnotation = ScalarType | QuantityType | ArrayType | RecordType


def compatible(actual: TypeAnnotation, expected: TypeAnnotation) -> bool:
    """Check safe exact-type compatibility without dimensional erasure."""
    if actual == expected:
        return True
    if type(actual) is type(expected) is ScalarType:
        if actual.kind in _NUMERIC_ORDER and expected.kind in _NUMERIC_ORDER:
            return _NUMERIC_ORDER[actual.kind] <= _NUMERIC_ORDER[expected.kind]
        return False
    if type(actual) is type(expected) is ArrayType:
        return actual.shape == expected.shape and compatible(actual.element, expected.element)
    return False


def common_type(left: TypeAnnotation, right: TypeAnnotation) -> TypeAnnotation:
    if compatible(left, right):
        return right
    if compatible(right, left):
        return left
    if type(left) is type(right) is ArrayType and left.shape == right.shape:
        return ArrayType(common_type(left.element, right.element), left.shape)
    raise VerificationError("SCIENTIFIC_TYPE_MISMATCH", f"{left!r} versus {right!r}")


def value_matches(value: Any, expected: TypeAnnotation) -> bool:
    if type(expected) is ScalarType:
        if expected.kind == "Bool":
            return type(value) is bool
        if expected.kind == "String":
            return type(value) is str
        if type(value) not in (int, Fraction) or type(value) is bool:
            return False
        return expected.kind != "Integer" or _fraction(value).denominator == 1
    if type(expected) is QuantityType:
        return type(value) is Quantity and value.dimension == expected.dimension
    if type(expected) is ArrayType:
        if type(value) is not tuple:
            return False

        def shape(item):
            if type(item) is not tuple:
                return ()
            if not item:
                return (0,)
            tails = [shape(child) for child in item]
            return (len(item),) + tails[0] if all(tail == tails[0] for tail in tails) else None

        actual_shape = shape(value)
        if actual_shape is None or expected.shape is not None and actual_shape != expected.shape:
            return False
        if expected.shape is None and len(actual_shape) != 1:
            return False

        def leaves(item):
            if type(item) is tuple:
                return all(leaves(child) for child in item)
            return value_matches(item, expected.element)
        return leaves(value)
    if type(expected) is RecordType:
        if not isinstance(value, Mapping):
            return False
        fields = dict(expected.fields)
        return set(value) == set(fields) and all(value_matches(value[name], field_type)
                                                  for name, field_type in fields.items())
    return False


@dataclass(frozen=True)
class Interval:
    lower: Fraction
    upper: Fraction
    dimension: Dimension = DIMENSIONLESS

    def __post_init__(self):
        object.__setattr__(self, "lower", _fraction(self.lower))
        object.__setattr__(self, "upper", _fraction(self.upper))
        require(type(self.dimension) is Dimension, "SCIENTIFIC_DIMENSION_REQUIRED")
        require(self.lower <= self.upper, "DOMAIN_INTERVAL_ORDER")

    def contains(self, value: Any) -> bool:
        if self.dimension == DIMENSIONLESS and type(value) in (int, Fraction) and type(value) is not bool:
            scalar = _fraction(value)
        else:
            require(type(value) is Quantity and value.dimension == self.dimension, "UNIT_MISMATCH")
            scalar = value.reference_value
        return self.lower <= scalar <= self.upper


@dataclass(frozen=True)
class Domain:
    """A rectangular mathematical domain with exact interval membership."""

    name: str
    axes: Mapping[str, Interval]
    time: Interval | None = None

    def __post_init__(self):
        _name(self.name, "DOMAIN_NAME")
        require(isinstance(self.axes, Mapping) and bool(self.axes), "DOMAIN_AXES")
        axes = {}
        for axis, interval in self.axes.items():
            _name(axis, "DOMAIN_AXIS")
            require(type(interval) is Interval, "DOMAIN_INTERVAL")
            axes[axis] = interval
        object.__setattr__(self, "axes", MappingProxyType(axes))
        require(self.time is None or type(self.time) is Interval, "DOMAIN_TIME")

    @property
    def spatial_dimension(self) -> int:
        return len(self.axes)

    def contains(self, point: Mapping[str, Any], *, time: Any = None) -> bool:
        require(isinstance(point, Mapping) and set(point) == set(self.axes), "DOMAIN_POINT_AXES")
        spatial = all(interval.contains(point[axis]) for axis, interval in self.axes.items())
        if self.time is None:
            require(time is None, "DOMAIN_TIME_NOT_APPLICABLE")
            return spatial
        require(time is not None, "DOMAIN_TIME_REQUIRED")
        return spatial and self.time.contains(time)


@dataclass(frozen=True)
class Space:
    """A typed carrier, optionally with a domain and exhaustive finite members."""

    name: str
    value_type: TypeAnnotation
    domain: Domain | None = None
    members: tuple[Any, ...] | None = None

    def __post_init__(self):
        _name(self.name, "SPACE_NAME")
        require(isinstance(self.value_type, ScientificType), "SCIENTIFIC_TYPE_REQUIRED")
        require(self.domain is None or type(self.domain) is Domain, "SPACE_DOMAIN")
        if self.members is not None:
            require(type(self.members) is tuple, "SPACE_MEMBERS")
            keys = []
            for member in self.members:
                require(value_matches(member, self.value_type), "SPACE_MEMBER_TYPE")
                keys.append(_value_key(member))
            require(len(keys) == len(set(keys)), "DUPLICATE_SPACE_MEMBER")

    def contains(self, value: Any) -> bool:
        require(value_matches(value, self.value_type), "SPACE_MEMBER_TYPE")
        require(self.members is not None, "UNRESOLVED_OBLIGATION",
                "Membership in a non-enumerated space is not established by its type")
        return _value_key(value) in {_value_key(member) for member in self.members}


class Expression:
    """Marker base class for typed symbolic mathematical expressions."""

    @property
    def scientific_type(self) -> TypeAnnotation:
        raise NotImplementedError


@dataclass(frozen=True)
class Variable:
    name: str
    value_type: TypeAnnotation
    role: str
    space: Space | None = None
    initializer: Expression | None = None

    def __post_init__(self):
        _name(self.name, "VARIABLE_NAME")
        require(isinstance(self.value_type, ScientificType), "SCIENTIFIC_TYPE_REQUIRED")
        require(self.role in _ROLES, "VARIABLE_ROLE")
        require(self.space is None or type(self.space) is Space, "VARIABLE_SPACE")
        if self.space is not None:
            require(self.value_type == self.space.value_type, "VARIABLE_SPACE_TYPE")
        require(self.initializer is None or isinstance(self.initializer, Expression),
                "VARIABLE_INITIALIZER")
        if self.initializer is not None:
            require(compatible(self.initializer.scientific_type, self.value_type),
                    "VARIABLE_INITIALIZER_TYPE")

    @property
    def scientific_type(self) -> TypeAnnotation:
        return self.value_type


@dataclass(frozen=True)
class Constant:
    name: str
    value: Expression

    def __post_init__(self):
        _name(self.name, "CONSTANT_NAME")
        require(isinstance(self.value, Expression), "CONSTANT_VALUE")

    @property
    def scientific_type(self) -> TypeAnnotation:
        return self.value.scientific_type


@dataclass(frozen=True)
class Literal(Expression):
    value: Any
    value_type: TypeAnnotation

    def __post_init__(self):
        require(isinstance(self.value_type, ScientificType), "SCIENTIFIC_TYPE_REQUIRED")
        require(value_matches(self.value, self.value_type), "LITERAL_TYPE")

    @property
    def scientific_type(self) -> TypeAnnotation:
        return self.value_type


@dataclass(frozen=True)
class VariableReference(Expression):
    variable: Variable

    def __post_init__(self):
        require(type(self.variable) is Variable, "VARIABLE_REQUIRED")

    @property
    def scientific_type(self) -> TypeAnnotation:
        return self.variable.value_type


@dataclass(frozen=True)
class ConstantReference(Expression):
    constant: Constant

    def __post_init__(self):
        require(type(self.constant) is Constant, "CONSTANT_REQUIRED")

    @property
    def scientific_type(self) -> TypeAnnotation:
        return self.constant.scientific_type


@dataclass(frozen=True)
class UnaryExpression(Expression):
    operator: str
    operand: Expression
    result_type: TypeAnnotation

    def __post_init__(self):
        require(self.operator in {"+", "-", "not"}, "UNSUPPORTED_OPERATOR")
        require(isinstance(self.operand, Expression), "EXPRESSION_REQUIRED")
        require(self.result_type == self.operand.scientific_type, "UNARY_RESULT_TYPE")

    @property
    def scientific_type(self) -> TypeAnnotation:
        return self.result_type


@dataclass(frozen=True)
class BinaryExpression(Expression):
    operator: str
    left: Expression
    right: Expression
    result_type: TypeAnnotation

    def __post_init__(self):
        require(self.operator in {"+", "-", "*", "/", "^", "==", "!=", "<", "<=", ">", ">=", "and", "or"},
                "UNSUPPORTED_OPERATOR")
        require(isinstance(self.left, Expression) and isinstance(self.right, Expression),
                "EXPRESSION_REQUIRED")
        require(isinstance(self.result_type, ScientificType), "SCIENTIFIC_TYPE_REQUIRED")

    @property
    def scientific_type(self) -> TypeAnnotation:
        return self.result_type


@dataclass(frozen=True)
class ArrayExpression(Expression):
    items: tuple[Expression, ...]
    array_type: ArrayType

    def __post_init__(self):
        require(type(self.items) is tuple and type(self.array_type) is ArrayType, "ARRAY_EXPRESSION")
        expected_shape = (len(self.items),) if self.array_type.shape is not None else None
        require(expected_shape is None or self.array_type.shape == expected_shape, "ARRAY_SHAPE")
        require(all(isinstance(item, Expression) and compatible(item.scientific_type, self.array_type.element)
                    for item in self.items), "ARRAY_ELEMENT_TYPE")

    @property
    def scientific_type(self) -> TypeAnnotation:
        return self.array_type


@dataclass(frozen=True)
class RecordExpression(Expression):
    values: Mapping[str, Expression]
    record_type: RecordType

    def __post_init__(self):
        require(isinstance(self.values, Mapping) and type(self.record_type) is RecordType,
                "RECORD_EXPRESSION")
        expected = dict(self.record_type.fields)
        require(set(self.values) == set(expected), "RECORD_FIELDS")
        values = {}
        for name, expression in self.values.items():
            require(isinstance(expression, Expression) and
                    compatible(expression.scientific_type, expected[name]), "RECORD_FIELD_TYPE")
            values[name] = expression
        object.__setattr__(self, "values", MappingProxyType(values))

    @property
    def scientific_type(self) -> TypeAnnotation:
        return self.record_type


@dataclass(frozen=True)
class MathematicalOperator:
    """An explicit typed mathematical function signature, not an implementation."""

    name: str
    parameters: tuple[tuple[str, TypeAnnotation], ...]
    result_type: TypeAnnotation

    def __post_init__(self):
        _name(self.name, "OPERATOR_NAME")
        require(type(self.parameters) is tuple and bool(self.parameters), "OPERATOR_PARAMETERS")
        for name, parameter_type in self.parameters:
            _name(name, "OPERATOR_PARAMETER")
            require(isinstance(parameter_type, ScientificType), "SCIENTIFIC_TYPE_REQUIRED")
        require(len({name for name, _ in self.parameters}) == len(self.parameters),
                "DUPLICATE_OPERATOR_PARAMETER")
        require(isinstance(self.result_type, ScientificType), "SCIENTIFIC_TYPE_REQUIRED")


@dataclass(frozen=True)
class TimeDerivative:
    """Explicit time differentiation; the name ``dt`` has no global meaning."""

    time_dimension: Dimension = TIME_DIMENSION
    name: str = "dt"

    def __post_init__(self):
        _name(self.name, "OPERATOR_NAME")
        require(type(self.time_dimension) is Dimension, "SCIENTIFIC_DIMENSION_REQUIRED")


@dataclass(frozen=True)
class OperatorApplication(Expression):
    operator: MathematicalOperator | TimeDerivative
    arguments: tuple[Expression, ...]
    result_type: TypeAnnotation

    def __post_init__(self):
        require(type(self.operator) in (MathematicalOperator, TimeDerivative), "OPERATOR_REQUIRED")
        require(type(self.arguments) is tuple and all(isinstance(item, Expression) for item in self.arguments),
                "OPERATOR_ARGUMENTS")
        require(isinstance(self.result_type, ScientificType), "SCIENTIFIC_TYPE_REQUIRED")

    @property
    def scientific_type(self) -> TypeAnnotation:
        return self.result_type


@dataclass(frozen=True)
class Equation:
    """An equation object; equality is not evaluated to a Boolean."""

    name: str
    left: Expression
    right: Expression

    def __post_init__(self):
        _name(self.name, "EQUATION_NAME")
        require(isinstance(self.left, Expression) and isinstance(self.right, Expression),
                "EQUATION_EXPRESSION")
        common_type(self.left.scientific_type, self.right.scientific_type)

    @property
    def residual(self) -> BinaryExpression:
        return binary("-", self.left, self.right)


@dataclass(frozen=True)
class Constraint:
    name: str
    predicate: Expression

    def __post_init__(self):
        _name(self.name, "CONSTRAINT_NAME")
        require(isinstance(self.predicate, Expression) and self.predicate.scientific_type == BOOL,
                "CONSTRAINT_PREDICATE")


@dataclass(frozen=True)
class Dataset:
    """A typed data source descriptor; origin and acquisition remain separate."""

    name: str
    schema: TypeAnnotation

    def __post_init__(self):
        _name(self.name, "DATASET_NAME")
        require(isinstance(self.schema, ScientificType), "SCIENTIFIC_TYPE_REQUIRED")


@dataclass(frozen=True)
class ObservationOperator:
    """Typed model-to-observation correspondence over explicit support."""

    name: str
    subject_type: TypeAnnotation
    observed_type: TypeAnnotation
    support: Domain | None = None

    def __post_init__(self):
        _name(self.name, "OBSERVATION_OPERATOR_NAME")
        require(isinstance(self.subject_type, ScientificType) and
                isinstance(self.observed_type, ScientificType), "SCIENTIFIC_TYPE_REQUIRED")
        require(self.support is None or type(self.support) is Domain, "OBSERVATION_SUPPORT")


@dataclass(frozen=True)
class MeasurementModel:
    """A typed error-model slot; no error distribution is invented by default."""

    name: str
    observed_type: TypeAnnotation

    def __post_init__(self):
        _name(self.name, "MEASUREMENT_MODEL_NAME")
        require(isinstance(self.observed_type, ScientificType), "SCIENTIFIC_TYPE_REQUIRED")


@dataclass(frozen=True)
class ProbabilityAtom:
    value: Any
    mass: Fraction

    def __post_init__(self):
        object.__setattr__(self, "mass", _fraction(self.mass, "PROBABILITY_MASS"))
        require(0 <= self.mass <= 1, "PROBABILITY_MASS")


@dataclass(frozen=True)
class FiniteDistribution:
    """A normalized finite law over a typed sample space."""

    name: str
    sample_space: Space
    atoms: tuple[ProbabilityAtom, ...]
    dependence: str = "explicit-joint"

    def __post_init__(self):
        _name(self.name, "DISTRIBUTION_NAME")
        require(type(self.sample_space) is Space, "PROBABILITY_SAMPLE_SPACE")
        require(type(self.atoms) is tuple and bool(self.atoms), "PROBABILITY_ATOMS")
        require(self.dependence == "explicit-joint", "UNSUPPORTED_PROBABILITY_DEPENDENCE")
        seen = set()
        for atom in self.atoms:
            require(type(atom) is ProbabilityAtom, "PROBABILITY_ATOM")
            require(value_matches(atom.value, self.sample_space.value_type), "PROBABILITY_SUPPORT_TYPE")
            if self.sample_space.members is not None:
                require(self.sample_space.contains(atom.value), "PROBABILITY_SUPPORT")
            key = _value_key(atom.value)
            require(key not in seen, "DUPLICATE_PROBABILITY_ATOM")
            seen.add(key)
        require(sum((atom.mass for atom in self.atoms), Fraction(0)) == 1,
                "PROBABILITY_NORMALIZATION")

    def probability(self, values: tuple[Any, ...]) -> Fraction:
        require(type(values) is tuple, "PROBABILITY_EVENT")
        for value in values:
            require(value_matches(value, self.sample_space.value_type), "PROBABILITY_SUPPORT_TYPE")
            if self.sample_space.members is not None:
                require(self.sample_space.contains(value), "PROBABILITY_SUPPORT")
        keys = {_value_key(value) for value in values}
        return sum((atom.mass for atom in self.atoms if _value_key(atom.value) in keys), Fraction(0))


@dataclass(frozen=True)
class RandomVariable:
    """A total finite measurable assignment from law atoms to typed outputs."""

    name: str
    law: FiniteDistribution
    output_space: Space
    images: tuple[Any, ...]

    def __post_init__(self):
        _name(self.name, "RANDOM_VARIABLE_NAME")
        require(type(self.law) is FiniteDistribution and type(self.output_space) is Space,
                "RANDOM_VARIABLE_SPACES")
        require(type(self.images) is tuple and len(self.images) == len(self.law.atoms),
                "RANDOM_VARIABLE_IMAGES")
        for image in self.images:
            require(value_matches(image, self.output_space.value_type), "RANDOM_VARIABLE_IMAGE_TYPE")
            if self.output_space.members is not None:
                require(self.output_space.contains(image), "RANDOM_VARIABLE_IMAGE_SUPPORT")

    @property
    def scientific_type(self) -> TypeAnnotation:
        return self.output_space.value_type

    def expectation(self) -> Fraction | Quantity:
        values = [image for image in self.images]
        require(all(type(image) in (int, Fraction) and type(image) is not bool for image in values) or
                all(type(image) is Quantity for image in values), "UNSUPPORTED_EXPECTATION")
        if values and type(values[0]) is Quantity:
            dimension = values[0].dimension
            require(all(image.dimension == dimension for image in values), "UNIT_MISMATCH")
            return Quantity(sum((atom.mass * image.reference_value
                                 for atom, image in zip(self.law.atoms, self.images, strict=True)), Fraction(0)),
                            dimension)
        return sum((atom.mass * _fraction(image)
                    for atom, image in zip(self.law.atoms, self.images, strict=True)), Fraction(0))


@dataclass(frozen=True)
class Observation:
    """A typed realized value linked to source, operator and measurement model.

    This correspondence does not establish acquisition, independence, empirical
    adequacy, reviewer acceptance, or fitness for any scientific use.
    """

    name: str
    subject: Variable | RandomVariable
    value: Any
    source: Dataset
    operator: ObservationOperator
    errors: MeasurementModel
    role: str

    def __post_init__(self):
        _name(self.name, "OBSERVATION_NAME")
        require(type(self.subject) in (Variable, RandomVariable), "OBSERVATION_SUBJECT")
        require(type(self.source) is Dataset and type(self.operator) is ObservationOperator and
                type(self.errors) is MeasurementModel, "OBSERVATION_CORRESPONDENCE")
        require(value_matches(self.value, self.operator.observed_type), "OBSERVATION_VALUE_TYPE")
        require(self.role in _OBSERVATION_ROLES, "OBSERVATION_ROLE")
        require(self.source.schema == self.operator.observed_type == self.errors.observed_type,
                "OBSERVATION_TYPE_MISMATCH")
        require(self.operator.subject_type == self.subject.scientific_type,
                "OBSERVATION_SUBJECT_TYPE")


@dataclass(frozen=True)
class Model:
    name: str
    domain: Domain
    variables: tuple[Variable, ...]
    equations: tuple[Equation, ...] = ()
    constraints: tuple[Constraint, ...] = ()

    def __post_init__(self):
        _name(self.name, "MODEL_NAME")
        require(type(self.domain) is Domain, "MODEL_DOMAIN")
        require(type(self.variables) is tuple and type(self.equations) is tuple and
                type(self.constraints) is tuple, "MODEL_MEMBERS")
        names = []
        for variable in self.variables:
            require(type(variable) is Variable, "MODEL_VARIABLE")
            if variable.space is not None and variable.space.domain is not None:
                require(variable.space.domain == self.domain, "MODEL_VARIABLE_DOMAIN")
            names.append(variable.name)
        for equation in self.equations:
            require(type(equation) is Equation, "MODEL_EQUATION")
            names.append(equation.name)
        for constraint in self.constraints:
            require(type(constraint) is Constraint, "MODEL_CONSTRAINT")
            names.append(constraint.name)
        require(len(names) == len(set(names)), "DUPLICATE_MODEL_MEMBER")

    def variable(self, name: str) -> Variable:
        matches = [variable for variable in self.variables if variable.name == name]
        require(len(matches) == 1, "UNKNOWN_SCIENTIFIC_NAME", name)
        return matches[0]

    def equation(self, name: str) -> Equation:
        matches = [equation for equation in self.equations if equation.name == name]
        require(len(matches) == 1, "UNKNOWN_SCIENTIFIC_NAME", name)
        return matches[0]


ContextObject = (Variable | Constant | Domain | Space | MathematicalOperator | TimeDerivative |
                 Dataset | ObservationOperator | MeasurementModel | FiniteDistribution |
                 RandomVariable | Observation | Model)


class ScientificContext:
    """Lexically scoped, duplicate-free and kind/type-checked object lookup."""

    def __init__(self, objects=(), *, parent: ScientificContext | None = None):
        require(parent is None or type(parent) is ScientificContext, "SCIENTIFIC_CONTEXT_PARENT")
        self._parent = parent
        self._objects: dict[str, Any] = {}
        for item in objects:
            self.define(item)

    @property
    def parent(self) -> ScientificContext | None:
        return self._parent

    @property
    def objects(self) -> Mapping[str, Any]:
        return MappingProxyType(dict(self._objects))

    def child(self) -> ScientificContext:
        return ScientificContext(parent=self)

    def define(self, item: Any):
        require(hasattr(item, "name") and isinstance(item, ContextObject),
                "UNSUPPORTED_SCIENTIFIC_OBJECT")
        _name(item.name)
        require(item.name not in self._objects, "DUPLICATE_SCIENTIFIC_OBJECT", item.name)
        self._objects[item.name] = item
        return item

    def lookup(self, name: str, expected: type | tuple[type, ...] | None = None, *,
               scientific_type: TypeAnnotation | None = None):
        _name(name, "SCIENTIFIC_CONTEXT_REFERENCE")
        if name in self._objects:
            result = self._objects[name]
        elif self._parent is not None:
            result = self._parent.lookup(name)
        else:
            raise VerificationError("UNKNOWN_SCIENTIFIC_NAME", name)
        if expected is not None:
            require(isinstance(result, expected), "SCIENTIFIC_OBJECT_KIND",
                    f"{name} is {type(result).__name__}")
        if scientific_type is not None:
            require(hasattr(result, "scientific_type") and
                    compatible(result.scientific_type, scientific_type),
                    "SCIENTIFIC_TYPE_MISMATCH", name)
        return result

    def require(self, name: str, expected: type | tuple[type, ...] | None = None, *,
                scientific_type: TypeAnnotation | None = None):
        return self.lookup(name, expected, scientific_type=scientific_type)


def literal(value: Any, value_type: TypeAnnotation | None = None) -> Literal:
    if value_type is None:
        if type(value) is Quantity:
            value_type = QuantityType(value.dimension)
        elif type(value) is bool:
            value_type = BOOL
        elif type(value) is str:
            value_type = STRING
        elif type(value) in (int, Fraction) and type(value) is not bool:
            value_type = INTEGER if _fraction(value).denominator == 1 else RATIONAL
        else:
            raise VerificationError("LITERAL_TYPE")
    return Literal(value, value_type)


def unary(operator: str, operand: Expression) -> UnaryExpression:
    require(isinstance(operand, Expression), "EXPRESSION_REQUIRED")
    if operator == "not":
        require(operand.scientific_type == BOOL, "SCIENTIFIC_TYPE_MISMATCH")
    else:
        require(operator in {"+", "-"} and
                (type(operand.scientific_type) is QuantityType or
                 type(operand.scientific_type) is ScalarType and operand.scientific_type.kind in _NUMERIC_ORDER),
                "SCIENTIFIC_TYPE_MISMATCH")
    return UnaryExpression(operator, operand, operand.scientific_type)


def _numeric_type(value_type: TypeAnnotation) -> bool:
    return type(value_type) is ScalarType and value_type.kind in _NUMERIC_ORDER


def _dimension_of(value_type: TypeAnnotation) -> Dimension:
    return value_type.dimension if type(value_type) is QuantityType else DIMENSIONLESS


def _arithmetic_result(operator: str, left: TypeAnnotation, right: TypeAnnotation) -> TypeAnnotation:
    numeric = _numeric_type(left) and _numeric_type(right)
    quantities = type(left) is QuantityType or type(right) is QuantityType
    require(numeric or quantities and (_numeric_type(left) or type(left) is QuantityType) and
            (_numeric_type(right) or type(right) is QuantityType), "SCIENTIFIC_TYPE_MISMATCH")
    if operator in {"+", "-"}:
        require(type(left) is type(right), "UNIT_MISMATCH" if quantities else "SCIENTIFIC_TYPE_MISMATCH")
        if quantities:
            require(left.dimension == right.dimension, "UNIT_MISMATCH")
        return common_type(left, right)
    dimension = _dimension_of(left) + _dimension_of(right) if operator == "*" else _dimension_of(left) - _dimension_of(right)
    if quantities:
        return QuantityType(dimension)
    result = common_type(left, right)
    if operator == "/" and result == INTEGER:
        return RATIONAL
    return result


def _constant_integer(expression: Expression) -> int | None:
    try:
        value = evaluate(expression)
    except VerificationError:
        return None
    if type(value) in (int, Fraction) and type(value) is not bool and _fraction(value).denominator == 1:
        return _fraction(value).numerator
    return None


def binary(operator: str, left: Expression, right: Expression) -> BinaryExpression:
    require(isinstance(left, Expression) and isinstance(right, Expression), "EXPRESSION_REQUIRED")
    lt, rt = left.scientific_type, right.scientific_type
    if operator in {"and", "or"}:
        require(lt == rt == BOOL, "SCIENTIFIC_TYPE_MISMATCH")
        result = BOOL
    elif operator in {"==", "!=", "<", "<=", ">", ">="}:
        common_type(lt, rt)
        if operator not in {"==", "!="}:
            require(_numeric_type(lt) and _numeric_type(rt) or
                    type(lt) is type(rt) is QuantityType or lt == rt == STRING,
                    "SCIENTIFIC_TYPE_MISMATCH")
        result = BOOL
    elif operator == "^":
        require(_numeric_type(rt), "EXPONENT_TYPE")
        exponent = _constant_integer(right)
        require(exponent is not None and abs(exponent) <= 32, "DIMENSIONAL_EXPONENT")
        if type(lt) is QuantityType:
            result = QuantityType(lt.dimension.power(exponent))
        else:
            require(_numeric_type(lt), "SCIENTIFIC_TYPE_MISMATCH")
            result = INTEGER if lt == INTEGER and exponent >= 0 else lt
    elif operator in {"+", "-", "*", "/"}:
        result = _arithmetic_result(operator, lt, rt)
        if operator == "/" and _constant_integer(right) == 0:
            raise VerificationError("DIVISION_BY_ZERO")
    else:
        raise VerificationError("UNSUPPORTED_OPERATOR", operator)
    return BinaryExpression(operator, left, right, result)


def array(items: tuple[Expression, ...], element_type: TypeAnnotation | None = None) -> ArrayExpression:
    require(type(items) is tuple, "ARRAY_ITEMS")
    if not items:
        require(element_type is not None, "EMPTY_ARRAY_TYPE")
        return ArrayExpression(items, ArrayType(element_type, (0,)))
    result = items[0].scientific_type
    for item in items[1:]:
        result = common_type(result, item.scientific_type)
    if element_type is not None:
        require(compatible(result, element_type), "ARRAY_ELEMENT_TYPE")
        result = element_type
    return ArrayExpression(items, ArrayType(result, (len(items),)))


def record(values: Mapping[str, Expression]) -> RecordExpression:
    require(isinstance(values, Mapping), "RECORD_FIELDS")
    fields = tuple((name, expression.scientific_type) for name, expression in values.items())
    return RecordExpression(values, RecordType(fields))


def apply_operator(operator: MathematicalOperator | TimeDerivative,
                   arguments: tuple[Expression, ...]) -> OperatorApplication:
    require(type(operator) in (MathematicalOperator, TimeDerivative), "OPERATOR_REQUIRED")
    require(type(arguments) is tuple and all(isinstance(item, Expression) for item in arguments),
            "OPERATOR_ARGUMENTS")
    if type(operator) is TimeDerivative:
        require(len(arguments) == 1, "OPERATOR_ARITY")
        argument_type = arguments[0].scientific_type
        require(type(argument_type) is QuantityType, "DERIVATIVE_ARGUMENT_TYPE")
        result = QuantityType(argument_type.dimension - operator.time_dimension)
    else:
        require(len(arguments) == len(operator.parameters), "OPERATOR_ARITY")
        for argument, (_, parameter_type) in zip(arguments, operator.parameters, strict=True):
            require(compatible(argument.scientific_type, parameter_type), "OPERATOR_ARGUMENT_TYPE")
        result = operator.result_type
    return OperatorApplication(operator, arguments, result)


def _value_key(value: Any):
    if type(value) in (int, Fraction) and type(value) is not bool:
        return ("number", _fraction(value))
    if type(value) is Quantity:
        return ("quantity", value.reference_value, value.dimension.exponents)
    if type(value) is tuple:
        return ("array", tuple(_value_key(item) for item in value))
    if isinstance(value, Mapping):
        return ("record", tuple(sorted((name, _value_key(item)) for name, item in value.items())))
    return (type(value).__name__, value)


def _numeric_value(value: Any) -> tuple[Fraction, Dimension, bool]:
    if type(value) is Quantity:
        return value.reference_value, value.dimension, True
    require(type(value) in (int, Fraction) and type(value) is not bool, "NUMERIC_VALUE_REQUIRED")
    return _fraction(value), DIMENSIONLESS, False


def _make_numeric(value: Fraction, dimension: Dimension, quantity: bool) -> Fraction | Quantity:
    return Quantity(value, dimension) if quantity else value


def evaluate(expression: Expression, variables: Mapping[str, Any] | None = None) -> Any:
    """Evaluate only closed exact expressions; symbolic operators stay symbolic."""
    require(isinstance(expression, Expression), "EXPRESSION_REQUIRED")
    if type(expression) is Literal:
        return expression.value
    if type(expression) is ConstantReference:
        return evaluate(expression.constant.value, variables)
    if type(expression) is VariableReference:
        require(variables is not None and expression.variable.name in variables,
                "UNBOUND_VALUE", expression.variable.name)
        value = variables[expression.variable.name]
        require(value_matches(value, expression.variable.value_type), "VARIABLE_VALUE_TYPE")
        return value
    if type(expression) is UnaryExpression:
        value = evaluate(expression.operand, variables)
        if expression.operator == "not":
            require(type(value) is bool, "SCIENTIFIC_TYPE_MISMATCH")
            return not value
        scalar, dimension, quantity = _numeric_value(value)
        return _make_numeric(scalar if expression.operator == "+" else -scalar, dimension, quantity)
    if type(expression) is ArrayExpression:
        return tuple(evaluate(item, variables) for item in expression.items)
    if type(expression) is RecordExpression:
        return MappingProxyType({name: evaluate(item, variables) for name, item in expression.values.items()})
    if type(expression) is OperatorApplication:
        raise VerificationError("UNRESOLVED_MATHEMATICAL_OPERATOR", expression.operator.name)
    require(type(expression) is BinaryExpression, "UNSUPPORTED_EXPRESSION")
    operator = expression.operator
    left = evaluate(expression.left, variables)
    if operator in {"and", "or"}:
        require(type(left) is bool, "SCIENTIFIC_TYPE_MISMATCH")
        if operator == "and" and not left or operator == "or" and left:
            return left
        right = evaluate(expression.right, variables)
        require(type(right) is bool, "SCIENTIFIC_TYPE_MISMATCH")
        return right
    right = evaluate(expression.right, variables)
    if operator in {"==", "!="}:
        equal = _value_key(left) == _value_key(right)
        return equal if operator == "==" else not equal
    if type(left) is type(right) is str and operator in {"<", "<=", ">", ">="}:
        return {"<": left < right, "<=": left <= right, ">": left > right, ">=": left >= right}[operator]
    a, ad, aq = _numeric_value(left)
    b, bd, bq = _numeric_value(right)
    if operator in {"+", "-", "<", "<=", ">", ">="}:
        require(ad == bd and aq == bq, "UNIT_MISMATCH")
        if operator in {"<", "<=", ">", ">="}:
            return {"<": a < b, "<=": a <= b, ">": a > b, ">=": a >= b}[operator]
        return _make_numeric(a + b if operator == "+" else a - b, ad, aq)
    if operator in {"*", "/"}:
        require(operator != "/" or b != 0, "DIVISION_BY_ZERO")
        value = a * b if operator == "*" else a / b
        dimension = ad + bd if operator == "*" else ad - bd
        return _make_numeric(value, dimension, aq or bq)
    require(operator == "^", "UNSUPPORTED_OPERATOR")
    require(not bq and b.denominator == 1 and abs(b.numerator) <= 32, "EXPONENT_TYPE")
    exponent = b.numerator
    require(a != 0 or exponent >= 0, "DIVISION_BY_ZERO")
    return _make_numeric(a ** exponent, ad.power(exponent), aq)
