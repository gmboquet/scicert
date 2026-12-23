"""Bounded typed scientific IR with exact, effect-aware denotations.

The constructors in this module are the ingress boundary: a value cannot be
built with an unchecked shape, record schema, affine operation, or effect row.
All numerical denotations use :class:`fractions.Fraction`.  Unit operations are
delegated to ``scicert.core.measures`` so this IR does not grow a second affine
unit theory.

This is deliberately not an executor, parser, compiler, empirical validator, or
qualification mechanism.  Probability laws are identified descriptors, not
constructed measures; opaque terms retain their effects and have no exact value
denotation.  The admitted pure fragment is finite first-order data, arithmetic,
closed intervals, and finite unions of closed intervals.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from fractions import Fraction
import re
from typing import ClassVar, Iterable, TypeAlias

from scicert.core import measures
from scicert.core.errors import require
from scicert.numerics.rational import format_q, rational


EXPORT_FORMAT = "scicert-typed-ir-denotation/0.1"
MAX_ARRAY_RANK = 8
MAX_ARRAY_EXTENT = 4096
MAX_ARRAY_ELEMENTS = 65_536
MAX_SPAN_OFFSET = 2**31 - 1

_IDENTIFIER = re.compile(r"[A-Za-z][A-Za-z0-9_.:/-]{0,127}")
_FIELD = re.compile(r"[A-Za-z][A-Za-z0-9_]{0,63}")
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")


def exact_rational(value: Fraction | int | str) -> Fraction:
    """Return an exact rational, rejecting floats and non-canonical wire text."""
    if type(value) is Fraction:
        return value
    if type(value) is int:
        return Fraction(value)
    require(type(value) is str, "RATIONAL_TYPE", "Use Fraction, int, or canonical 'n/d' text")
    return rational(value)


def _identifier(value: str, code: str = "IDENTIFIER") -> str:
    require(type(value) is str and _IDENTIFIER.fullmatch(value) is not None, code)
    return value


def _field_name(value: str) -> str:
    require(type(value) is str and _FIELD.fullmatch(value) is not None, "FIELD_NAME")
    return value


def _dimension(value: Iterable[int]) -> tuple[int, ...]:
    require(type(value) in (list, tuple), "UNIT_TYPE")
    # Reuse the shared seven-axis bound rather than maintaining another bound.
    from scicert.core.types import unit_type

    return unit_type(list(value))


@dataclass(frozen=True, slots=True)
class SourceSpan:
    """Half-open byte offsets in one identified original source."""

    source: str
    start: int
    end: int

    def __post_init__(self) -> None:
        require(
            type(self.source) is str and 0 < len(self.source) <= 256 and "\x00" not in self.source,
            "SOURCE_SPAN_SOURCE",
        )
        require(
            type(self.start) is type(self.end) is int
            and 0 <= self.start <= self.end <= MAX_SPAN_OFFSET,
            "SOURCE_SPAN_RANGE",
        )

    def export(self) -> dict[str, object]:
        return {"source": self.source, "start": self.start, "end": self.end}


@dataclass(frozen=True, slots=True)
class FrameId:
    name: str

    def __post_init__(self) -> None:
        _identifier(self.name, "FRAME_IDENTITY")


@dataclass(frozen=True, slots=True)
class CoordinateId:
    name: str

    def __post_init__(self) -> None:
        _identifier(self.name, "COORDINATE_IDENTITY")


@dataclass(frozen=True, slots=True)
class TimeId:
    name: str

    def __post_init__(self) -> None:
        _identifier(self.name, "TIME_IDENTITY")


@dataclass(frozen=True, slots=True)
class SetId:
    name: str

    def __post_init__(self) -> None:
        _identifier(self.name, "SET_IDENTITY")


@dataclass(frozen=True, slots=True)
class LawId:
    name: str

    def __post_init__(self) -> None:
        _identifier(self.name, "LAW_IDENTITY")


@dataclass(frozen=True, slots=True)
class AssumptionId:
    name: str

    def __post_init__(self) -> None:
        _identifier(self.name, "ASSUMPTION_IDENTITY")


@dataclass(frozen=True, slots=True)
class ExecutionId:
    name: str

    def __post_init__(self) -> None:
        _identifier(self.name, "EXECUTION_IDENTITY")


class AffineKind(str, Enum):
    DIFFERENCE = "difference"
    POINT = "point"


@dataclass(frozen=True, slots=True)
class MeasureType:
    """The nominal affine carrier, independent of a reading's unit chart."""

    kind: AffineKind
    dimension: tuple[int, ...]
    origin: str | None = None

    def __post_init__(self) -> None:
        require(type(self.kind) is AffineKind, "MEASURE_TYPE")
        object.__setattr__(self, "dimension", _dimension(self.dimension))
        if self.kind is AffineKind.DIFFERENCE:
            require(self.origin is None, "MEASURE_ORIGIN")
        else:
            require(type(self.origin) is str and _DIGEST.fullmatch(self.origin) is not None, "MEASURE_ORIGIN")

    def wire(self) -> dict[str, object]:
        result: dict[str, object] = {"kind": self.kind.value, "dimension": list(self.dimension)}
        if self.kind is AffineKind.POINT:
            result["origin"] = self.origin
        return result

    def export(self) -> dict[str, object]:
        return self.wire()


@dataclass(frozen=True, slots=True)
class Unit:
    """An affine reading chart: ``reference = scale * reading + offset``.

    Difference units have zero offset and no origin.  Point units name a
    cryptographic origin identity.  Positive scales and all other shared unit
    invariants are checked by the existing measure implementation.
    """

    dimension: tuple[int, ...]
    scale: Fraction = Fraction(1)
    offset: Fraction = Fraction(0)
    kind: AffineKind = AffineKind.DIFFERENCE
    origin: str | None = None

    def __post_init__(self) -> None:
        object.__setattr__(self, "dimension", _dimension(self.dimension))
        object.__setattr__(self, "scale", exact_rational(self.scale))
        object.__setattr__(self, "offset", exact_rational(self.offset))
        require(type(self.kind) is AffineKind, "MEASURE_TYPE")
        # This checks scale positivity, origin syntax, and difference offsets.
        measures.unit(self.wire())

    @property
    def measure_type(self) -> MeasureType:
        return MeasureType(self.kind, self.dimension, self.origin)

    def wire(self) -> dict[str, object]:
        return {
            "type": self.measure_type.wire(),
            "scale": format_q(self.scale),
            "offset": format_q(self.offset),
        }

    def export(self) -> dict[str, object]:
        return self.wire()

    @classmethod
    def reference(cls, measure_type: MeasureType) -> Unit:
        return cls(measure_type.dimension, kind=measure_type.kind, origin=measure_type.origin)


@dataclass(frozen=True, slots=True)
class ScalarType:
    """An exact, dimensionless rational with no affine-unit interpretation."""


@dataclass(frozen=True, slots=True)
class BoolType:
    """An explicit Boolean used by comparisons and pure conditional tests."""


@dataclass(frozen=True, slots=True)
class QuantityType:
    unit: Unit
    frame: FrameId | None = None
    coordinate: CoordinateId | None = None
    time: TimeId | None = None

    def __post_init__(self) -> None:
        require(type(self.unit) is Unit, "QUANTITY_UNIT")
        require(self.frame is None or type(self.frame) is FrameId, "FRAME_IDENTITY")
        require(self.coordinate is None or type(self.coordinate) is CoordinateId, "COORDINATE_IDENTITY")
        require(self.time is None or type(self.time) is TimeId, "TIME_IDENTITY")
        require(self.coordinate is None or self.frame is not None, "COORDINATE_FRAME_REQUIRED")

    @property
    def context(self) -> tuple[FrameId | None, CoordinateId | None, TimeId | None]:
        return self.frame, self.coordinate, self.time

    @property
    def semantic_key(self) -> tuple[object, ...]:
        return (self.unit.measure_type, *self.context)

    def with_reference_unit(self, measure_type: MeasureType | None = None) -> QuantityType:
        return QuantityType(Unit.reference(measure_type or self.unit.measure_type), *self.context)


@dataclass(frozen=True, slots=True)
class RecordType:
    fields: tuple[tuple[str, ScientificType], ...]

    def __post_init__(self) -> None:
        normalized = []
        names = []
        for entry in self.fields:
            require(type(entry) in (tuple, list) and len(entry) == 2, "RECORD_FIELD")
            name, field_type = entry
            names.append(_field_name(name))
            require(_is_type(field_type), "RECORD_FIELD_TYPE")
            normalized.append((name, field_type))
        require(len(names) == len(set(names)), "DUPLICATE_FIELD")
        object.__setattr__(self, "fields", tuple(normalized))

    @property
    def names(self) -> tuple[str, ...]:
        return tuple(name for name, _ in self.fields)

    def field_type(self, name: str) -> ScientificType:
        for candidate, field_type in self.fields:
            if candidate == name:
                return field_type
        require(False, "UNKNOWN_FIELD", name)
        raise AssertionError("unreachable")


@dataclass(frozen=True, slots=True)
class ArrayType:
    """A bounded flat array; nested arrays and missing elements are not admitted."""

    element: ScalarType | QuantityType
    shape: tuple[int, ...]

    def __post_init__(self) -> None:
        require(type(self.element) in (ScalarType, QuantityType), "ARRAY_ELEMENT_TYPE")
        require(type(self.shape) in (tuple, list), "ARRAY_SHAPE")
        shape = tuple(self.shape)
        require(0 < len(shape) <= MAX_ARRAY_RANK, "ARRAY_RANK")
        require(
            all(type(extent) is int and 0 < extent <= MAX_ARRAY_EXTENT for extent in shape),
            "ARRAY_EXTENT",
        )
        count = 1
        for extent in shape:
            count *= extent
        require(count <= MAX_ARRAY_ELEMENTS, "ARRAY_ELEMENTS")
        object.__setattr__(self, "shape", shape)

    @property
    def element_count(self) -> int:
        count = 1
        for extent in self.shape:
            count *= extent
        return count


@dataclass(frozen=True, slots=True)
class IntervalType:
    element: ScalarType | QuantityType

    def __post_init__(self) -> None:
        require(type(self.element) in (ScalarType, QuantityType), "INTERVAL_ELEMENT_TYPE")


@dataclass(frozen=True, slots=True)
class IdentifiedSetType:
    element: ScalarType | QuantityType
    identity: SetId

    def __post_init__(self) -> None:
        require(type(self.element) in (ScalarType, QuantityType), "IDENTIFIED_SET_ELEMENT_TYPE")
        require(type(self.identity) is SetId, "SET_IDENTITY")


@dataclass(frozen=True, slots=True)
class ProbabilityLawType:
    sample: ScalarType | QuantityType
    identity: LawId

    def __post_init__(self) -> None:
        require(type(self.sample) in (ScalarType, QuantityType), "PROBABILITY_SAMPLE_TYPE")
        require(type(self.identity) is LawId, "LAW_IDENTITY")


@dataclass(frozen=True, slots=True)
class MissingType:
    """A typed absence, never an implicit zero or a present numeric value."""

    present: ScalarType | QuantityType

    def __post_init__(self) -> None:
        require(type(self.present) in (ScalarType, QuantityType), "MISSING_PRESENT_TYPE")


ScientificType: TypeAlias = (
    ScalarType | BoolType | QuantityType | RecordType | ArrayType | IntervalType | IdentifiedSetType
    | ProbabilityLawType | MissingType
)
NumericType: TypeAlias = ScalarType | QuantityType


def _is_type(value: object) -> bool:
    return type(value) in (
        ScalarType, BoolType, QuantityType, RecordType, ArrayType, IntervalType, IdentifiedSetType,
        ProbabilityLawType, MissingType,
    )


class Effect(str, Enum):
    RANDOM = "random"
    IO = "io"
    EXTERNAL = "external"
    RESOURCE = "resource"
    OPAQUE = "opaque"


@dataclass(frozen=True, slots=True)
class EffectRow:
    values: frozenset[Effect] = frozenset()

    def __post_init__(self) -> None:
        require(type(self.values) in (frozenset, set, tuple, list), "EFFECT_ROW")
        values = frozenset(self.values)
        require(all(type(value) is Effect for value in values), "EFFECT_ROW")
        object.__setattr__(self, "values", values)

    def union(self, *others: EffectRow) -> EffectRow:
        values = self.values
        for other in others:
            require(type(other) is EffectRow, "EFFECT_ROW")
            values = values | other.values
        return EffectRow(values)

    @property
    def is_pure(self) -> bool:
        return not self.values

    def export(self) -> list[str]:
        return sorted(value.value for value in self.values)


PURE = EffectRow()


class Expr:
    """Base class for checked terms; concrete constructors are immutable."""

    kind: ClassVar[str]

    @property
    def type(self) -> ScientificType:
        raise NotImplementedError

    @property
    def effects(self) -> EffectRow:
        return PURE

    span: SourceSpan


@dataclass(frozen=True, slots=True)
class ScalarLiteral(Expr):
    value: Fraction
    span: SourceSpan
    kind: ClassVar[str] = "scalar"

    def __post_init__(self) -> None:
        object.__setattr__(self, "value", exact_rational(self.value))
        require(type(self.span) is SourceSpan, "SOURCE_SPAN")

    @property
    def type(self) -> ScalarType:
        return ScalarType()


@dataclass(frozen=True, slots=True)
class BooleanLiteral(Expr):
    value: bool
    span: SourceSpan
    kind: ClassVar[str] = "boolean"

    def __post_init__(self) -> None:
        require(type(self.value) is bool, "BOOLEAN_VALUE")
        require(type(self.span) is SourceSpan, "SOURCE_SPAN")

    @property
    def type(self) -> BoolType:
        return BoolType()


@dataclass(frozen=True, slots=True)
class QuantityLiteral(Expr):
    quantity_type: QuantityType
    value: Fraction
    span: SourceSpan
    kind: ClassVar[str] = "quantity"

    def __post_init__(self) -> None:
        require(type(self.quantity_type) is QuantityType, "QUANTITY_TYPE")
        object.__setattr__(self, "value", exact_rational(self.value))
        require(type(self.span) is SourceSpan, "SOURCE_SPAN")

    @property
    def type(self) -> QuantityType:
        return self.quantity_type


@dataclass(frozen=True, slots=True)
class MissingExpr(Expr):
    present_type: NumericType
    reason: str
    span: SourceSpan
    kind: ClassVar[str] = "missing"

    def __post_init__(self) -> None:
        require(type(self.present_type) in (ScalarType, QuantityType), "MISSING_PRESENT_TYPE")
        require(type(self.reason) is str and 0 < len(self.reason) <= 256, "MISSING_REASON")
        require(type(self.span) is SourceSpan, "SOURCE_SPAN")

    @property
    def type(self) -> MissingType:
        return MissingType(self.present_type)


@dataclass(frozen=True, slots=True)
class RecordLiteral(Expr):
    record_type: RecordType
    fields: tuple[tuple[str, Expr], ...]
    span: SourceSpan
    kind: ClassVar[str] = "record"

    def __post_init__(self) -> None:
        require(type(self.record_type) is RecordType, "RECORD_TYPE")
        normalized = []
        names = []
        for entry in self.fields:
            require(type(entry) in (tuple, list) and len(entry) == 2, "RECORD_FIELD")
            name, value = entry
            names.append(_field_name(name))
            require(isinstance(value, Expr), "RECORD_FIELD_VALUE")
            normalized.append((name, value))
        require(len(names) == len(set(names)), "DUPLICATE_FIELD")
        declared = set(self.record_type.names)
        actual = set(names)
        require(actual <= declared, "UNKNOWN_FIELD", str(sorted(actual - declared)))
        require(declared <= actual, "MISSING_FIELD", str(sorted(declared - actual)))
        require(tuple(names) == self.record_type.names, "RECORD_FIELD_ORDER")
        for (_, value), (_, expected) in zip(normalized, self.record_type.fields, strict=True):
            require(value.type == expected, "RECORD_FIELD_TYPE")
        object.__setattr__(self, "fields", tuple(normalized))
        require(type(self.span) is SourceSpan, "SOURCE_SPAN")

    @property
    def type(self) -> RecordType:
        return self.record_type

    @property
    def effects(self) -> EffectRow:
        return PURE.union(*(value.effects for _, value in self.fields))


@dataclass(frozen=True, slots=True)
class ArrayLiteral(Expr):
    array_type: ArrayType
    values: tuple[Expr, ...]
    span: SourceSpan
    kind: ClassVar[str] = "array"

    def __post_init__(self) -> None:
        require(type(self.array_type) is ArrayType, "ARRAY_TYPE")
        values = tuple(self.values)
        require(len(values) == self.array_type.element_count, "ARRAY_SHAPE")
        for value in values:
            require(isinstance(value, Expr), "ARRAY_ELEMENT")
            require(value.type == self.array_type.element, "ARRAY_ELEMENT_TYPE")
        object.__setattr__(self, "values", values)
        require(type(self.span) is SourceSpan, "SOURCE_SPAN")

    @property
    def type(self) -> ArrayType:
        return self.array_type

    @property
    def effects(self) -> EffectRow:
        return PURE.union(*(value.effects for value in self.values))


class BinaryOperator(str, Enum):
    ADD = "add"
    SUB = "sub"
    MUL = "mul"


def _same_quantity_context(left: QuantityType, right: QuantityType) -> bool:
    return left.context == right.context


def _binary_type(operator: BinaryOperator, left: ScientificType, right: ScientificType) -> NumericType:
    if type(left) is ScalarType and type(right) is ScalarType:
        return ScalarType()
    require(type(left) is QuantityType and type(right) is QuantityType, "BINARY_TYPE")
    if operator is BinaryOperator.MUL:
        require(left.context == (None, None, None) and right.context == (None, None, None),
                "CONTEXT_MULTIPLICATION")
    else:
        require(_same_quantity_context(left, right), "QUANTITY_CONTEXT")
    # The shared implementation rejects point+point, all point products, and
    # point subtraction with different origins, and checks all dimensions.
    result = measures.infer(operator.value, left.unit.measure_type.wire(), right.unit.measure_type.wire())
    result_type = MeasureType(
        AffineKind(result["kind"]), tuple(result["dimension"]), result.get("origin"),
    )
    context = left.context if operator is not BinaryOperator.MUL else (None, None, None)
    return QuantityType(Unit.reference(result_type), *context)


@dataclass(frozen=True, slots=True)
class BinaryExpr(Expr):
    operator: BinaryOperator
    left: Expr
    right: Expr
    span: SourceSpan
    kind: ClassVar[str] = "binary"

    def __post_init__(self) -> None:
        require(type(self.operator) is BinaryOperator, "BINARY_OPERATOR")
        require(isinstance(self.left, Expr) and isinstance(self.right, Expr), "BINARY_OPERAND")
        require(type(self.left.type) is not MissingType and type(self.right.type) is not MissingType,
                "MISSINGNESS_CONFUSION")
        _binary_type(self.operator, self.left.type, self.right.type)
        require(type(self.span) is SourceSpan, "SOURCE_SPAN")

    @property
    def type(self) -> NumericType:
        return _binary_type(self.operator, self.left.type, self.right.type)

    @property
    def effects(self) -> EffectRow:
        return self.left.effects.union(self.right.effects)


class ComparisonOperator(str, Enum):
    EQ = "eq"
    NE = "ne"
    LT = "lt"
    LE = "le"
    GT = "gt"
    GE = "ge"


def _compatible_numeric_type(left: ScientificType, right: ScientificType) -> NumericType | None:
    if type(left) is ScalarType and type(right) is ScalarType:
        return ScalarType()
    if (type(left) is QuantityType and type(right) is QuantityType
            and left.semantic_key == right.semantic_key):
        return left.with_reference_unit()
    return None


@dataclass(frozen=True, slots=True)
class ComparisonExpr(Expr):
    operator: ComparisonOperator
    left: Expr
    right: Expr
    span: SourceSpan
    kind: ClassVar[str] = "comparison"

    def __post_init__(self) -> None:
        require(type(self.operator) is ComparisonOperator, "COMPARISON_OPERATOR")
        require(isinstance(self.left, Expr) and isinstance(self.right, Expr), "COMPARISON_OPERAND")
        require(_compatible_numeric_type(self.left.type, self.right.type) is not None, "COMPARISON_TYPE")
        require(type(self.span) is SourceSpan, "SOURCE_SPAN")

    @property
    def type(self) -> BoolType:
        return BoolType()

    @property
    def effects(self) -> EffectRow:
        return self.left.effects.union(self.right.effects)


@dataclass(frozen=True, slots=True)
class ConditionalExpr(Expr):
    condition: Expr
    then_branch: Expr
    else_branch: Expr
    span: SourceSpan
    kind: ClassVar[str] = "conditional"
    _result: NumericType = field(init=False, repr=False, compare=False)

    def __post_init__(self) -> None:
        require(
            isinstance(self.condition, Expr) and isinstance(self.then_branch, Expr)
            and isinstance(self.else_branch, Expr),
            "CONDITIONAL_OPERAND",
        )
        require(type(self.condition.type) is BoolType, "CONDITION_TYPE")
        result = _compatible_numeric_type(self.then_branch.type, self.else_branch.type)
        require(result is not None, "CONDITIONAL_TYPE")
        object.__setattr__(self, "_result", result)
        require(type(self.span) is SourceSpan, "SOURCE_SPAN")

    @property
    def type(self) -> NumericType:
        return self._result

    @property
    def effects(self) -> EffectRow:
        return self.condition.effects.union(self.then_branch.effects, self.else_branch.effects)


@dataclass(frozen=True, slots=True)
class ReferenceQuantity:
    measure_type: MeasureType
    value: Fraction

    def __post_init__(self) -> None:
        require(type(self.measure_type) is MeasureType, "MEASURE_TYPE")
        object.__setattr__(self, "value", exact_rational(self.value))


@dataclass(frozen=True, slots=True)
class ArrayDenotation:
    shape: tuple[int, ...]
    elements: tuple[Denotation, ...]


@dataclass(frozen=True, slots=True)
class IdentifiedSetDenotation:
    identity: SetId
    intervals: tuple[Denotation, ...]


@dataclass(frozen=True, slots=True)
class LawDenotation:
    identity: LawId
    sample: NumericType
    parameters: Denotation


@dataclass(frozen=True, slots=True)
class Denotation:
    """An exact finite mathematical value or an explicit semantic descriptor."""

    sort: str
    value: object

    def export(self) -> dict[str, object]:
        return _export_denotation(self)


def _numeric_denotation(expression: Expr) -> Denotation:
    result = denote(expression)
    require(result is not None and result.sort in ("rational", "quantity"), "NUMERIC_DENOTATION")
    return result


def _denotation_number(value: Denotation) -> Fraction:
    if value.sort == "rational":
        return value.value  # type: ignore[return-value]
    require(value.sort == "quantity" and type(value.value) is ReferenceQuantity, "NUMERIC_DENOTATION")
    return value.value.value


@dataclass(frozen=True, slots=True)
class IntervalLiteral(Expr):
    lower: Expr
    upper: Expr
    span: SourceSpan
    kind: ClassVar[str] = "interval"
    _element: NumericType = field(init=False, repr=False, compare=False)

    def __post_init__(self) -> None:
        require(isinstance(self.lower, Expr) and isinstance(self.upper, Expr), "INTERVAL_ENDPOINT")
        require(self.lower.effects.is_pure and self.upper.effects.is_pure, "EFFECTFUL_INTERVAL")
        lower_type, upper_type = self.lower.type, self.upper.type
        require(type(lower_type) in (ScalarType, QuantityType), "INTERVAL_ELEMENT_TYPE")
        if type(lower_type) is ScalarType:
            require(type(upper_type) is ScalarType, "INTERVAL_TYPE")
            element: NumericType = ScalarType()
        else:
            require(type(upper_type) is QuantityType, "INTERVAL_TYPE")
            require(lower_type.semantic_key == upper_type.semantic_key, "INTERVAL_TYPE")
            element = lower_type.with_reference_unit()
        lower = _numeric_denotation(self.lower)
        upper = _numeric_denotation(self.upper)
        require(_denotation_number(lower) <= _denotation_number(upper), "INTERVAL_ORDER")
        object.__setattr__(self, "_element", element)
        require(type(self.span) is SourceSpan, "SOURCE_SPAN")

    @property
    def type(self) -> IntervalType:
        return IntervalType(self._element)


@dataclass(frozen=True, slots=True)
class IdentifiedSetLiteral(Expr):
    """A finite union of closed intervals with a nominal set identity.

    The identity names the mathematical set; it does not establish statistical
    identification, coverage, nonemptiness beyond the listed intervals, or
    empirical validity.
    """

    identity: SetId
    intervals: tuple[IntervalLiteral, ...]
    span: SourceSpan
    kind: ClassVar[str] = "identified-set"
    _element: NumericType = field(init=False, repr=False, compare=False)

    def __post_init__(self) -> None:
        require(type(self.identity) is SetId, "SET_IDENTITY")
        intervals = tuple(self.intervals)
        require(bool(intervals), "EMPTY_IDENTIFIED_SET")
        require(all(type(interval) is IntervalLiteral for interval in intervals), "IDENTIFIED_SET_MEMBER")
        element = intervals[0].type.element
        require(all(interval.type.element == element for interval in intervals), "IDENTIFIED_SET_TYPE")
        object.__setattr__(self, "intervals", intervals)
        object.__setattr__(self, "_element", element)
        require(type(self.span) is SourceSpan, "SOURCE_SPAN")

    @property
    def type(self) -> IdentifiedSetType:
        return IdentifiedSetType(self._element, self.identity)


@dataclass(frozen=True, slots=True)
class ProbabilityLawExpr(Expr):
    identity: LawId
    sample_type: NumericType
    parameters: RecordLiteral
    span: SourceSpan
    kind: ClassVar[str] = "probability-law"

    def __post_init__(self) -> None:
        require(type(self.identity) is LawId, "LAW_IDENTITY")
        require(type(self.sample_type) in (ScalarType, QuantityType), "PROBABILITY_SAMPLE_TYPE")
        require(type(self.parameters) is RecordLiteral, "PROBABILITY_PARAMETERS")
        require(self.parameters.effects.is_pure, "PROBABILITY_PARAMETER_EFFECT")
        require(type(self.span) is SourceSpan, "SOURCE_SPAN")

    @property
    def type(self) -> ProbabilityLawType:
        return ProbabilityLawType(self.sample_type, self.identity)


@dataclass(frozen=True, slots=True)
class SampleExpr(Expr):
    law: ProbabilityLawExpr
    span: SourceSpan
    kind: ClassVar[str] = "sample"

    def __post_init__(self) -> None:
        require(type(self.law) is ProbabilityLawExpr, "PROBABILITY_LAW_REQUIRED")
        require(type(self.span) is SourceSpan, "SOURCE_SPAN")

    @property
    def type(self) -> NumericType:
        return self.law.sample_type

    @property
    def effects(self) -> EffectRow:
        return self.law.effects.union(EffectRow(frozenset({Effect.RANDOM})))


@dataclass(frozen=True, slots=True)
class OpaqueExecution(Expr):
    """An explicitly uninterpreted result with a nonempty, visible effect row."""

    operation: ExecutionId
    result_type: ScientificType
    effect_row: EffectRow
    span: SourceSpan
    kind: ClassVar[str] = "opaque-execution"

    def __post_init__(self) -> None:
        require(type(self.operation) is ExecutionId, "EXECUTION_IDENTITY")
        require(_is_type(self.result_type), "OPAQUE_RESULT_TYPE")
        require(type(self.effect_row) is EffectRow, "EFFECT_ROW")
        require(Effect.OPAQUE in self.effect_row.values, "HIDDEN_OPAQUE_EFFECT")
        require(Effect.EXTERNAL in self.effect_row.values, "HIDDEN_EXTERNAL_EFFECT")
        require(type(self.span) is SourceSpan, "SOURCE_SPAN")

    @property
    def type(self) -> ScientificType:
        return self.result_type

    @property
    def effects(self) -> EffectRow:
        return self.effect_row


@dataclass(frozen=True, slots=True)
class EmpiricalAssumption:
    """An unresolved empirical premise, never a discharged validity proof."""

    identity: AssumptionId
    statement: str
    span: SourceSpan

    def __post_init__(self) -> None:
        require(type(self.identity) is AssumptionId, "ASSUMPTION_IDENTITY")
        require(type(self.statement) is str and 0 < len(self.statement) <= 4096, "EMPIRICAL_STATEMENT")
        require(type(self.span) is SourceSpan, "SOURCE_SPAN")

    def export(self) -> dict[str, object]:
        return {
            "format": "scicert-empirical-assumption/0.1",
            "identity": self.identity.name,
            "statement": self.statement,
            "span": self.span.export(),
            "empirical_validity_established": False,
            "qualification_established": False,
        }


@dataclass(frozen=True, slots=True)
class CheckedTerm:
    expression: Expr
    type: ScientificType
    effects: EffectRow
    denotation: Denotation | None


def _comparison_value(operator: ComparisonOperator, left: Fraction, right: Fraction) -> bool:
    if operator is ComparisonOperator.EQ:
        return left == right
    if operator is ComparisonOperator.NE:
        return left != right
    if operator is ComparisonOperator.LT:
        return left < right
    if operator is ComparisonOperator.LE:
        return left <= right
    if operator is ComparisonOperator.GT:
        return left > right
    if operator is ComparisonOperator.GE:
        return left >= right
    require(False, "COMPARISON_OPERATOR")
    raise AssertionError("unreachable")


def denote(expression: Expr) -> Denotation | None:
    """Denote the pure admitted fragment; effectful terms return ``None``.

    Missingness is an explicit denotation tag.  It is not a numeric value and
    therefore cannot pass through arithmetic or interval construction.
    """
    require(isinstance(expression, Expr), "EXPRESSION_REQUIRED")
    if not expression.effects.is_pure:
        return None
    if type(expression) is ScalarLiteral:
        return Denotation("rational", expression.value)
    if type(expression) is BooleanLiteral:
        return Denotation("boolean", expression.value)
    if type(expression) is QuantityLiteral:
        unit = expression.quantity_type.unit
        reference = measures.reading({"unit": unit.wire(), "value": format_q(expression.value)})[1]
        return Denotation("quantity", ReferenceQuantity(unit.measure_type, reference))
    if type(expression) is MissingExpr:
        return Denotation("missing", expression.reason)
    if type(expression) is RecordLiteral:
        return Denotation("record", tuple((name, denote(value)) for name, value in expression.fields))
    if type(expression) is ArrayLiteral:
        return Denotation("array", ArrayDenotation(expression.array_type.shape, tuple(
            _numeric_denotation(value) for value in expression.values
        )))
    if type(expression) is BinaryExpr:
        left, right = denote(expression.left), denote(expression.right)
        require(left is not None and right is not None, "EFFECTFUL_DENOTATION")
        if left.sort == right.sort == "rational":
            x, y = left.value, right.value
            if expression.operator is BinaryOperator.ADD:
                value = x + y
            elif expression.operator is BinaryOperator.SUB:
                value = x - y
            else:
                value = x * y
            return Denotation("rational", value)
        require(type(left.value) is ReferenceQuantity and type(right.value) is ReferenceQuantity,
                "BINARY_DENOTATION")
        x, y = left.value.value, right.value.value
        if expression.operator is BinaryOperator.ADD:
            value = x + y
        elif expression.operator is BinaryOperator.SUB:
            value = x - y
        else:
            value = x * y
        result_type = expression.type
        require(type(result_type) is QuantityType, "BINARY_DENOTATION")
        return Denotation("quantity", ReferenceQuantity(result_type.unit.measure_type, value))
    if type(expression) is ComparisonExpr:
        left, right = _numeric_denotation(expression.left), _numeric_denotation(expression.right)
        if left.sort == right.sort == "quantity":
            require(type(left.value) is ReferenceQuantity and type(right.value) is ReferenceQuantity
                    and left.value.measure_type == right.value.measure_type, "COMPARISON_DENOTATION")
        return Denotation("boolean", _comparison_value(
            expression.operator, _denotation_number(left), _denotation_number(right),
        ))
    if type(expression) is ConditionalExpr:
        condition = denote(expression.condition)
        require(condition is not None and condition.sort == "boolean", "CONDITION_DENOTATION")
        return denote(expression.then_branch if condition.value else expression.else_branch)
    if type(expression) is IntervalLiteral:
        return Denotation("interval", (_numeric_denotation(expression.lower), _numeric_denotation(expression.upper)))
    if type(expression) is IdentifiedSetLiteral:
        intervals = tuple(denote(interval) for interval in expression.intervals)
        require(all(interval is not None for interval in intervals), "IDENTIFIED_SET_DENOTATION")
        return Denotation("identified-set", IdentifiedSetDenotation(expression.identity, intervals))
    if type(expression) is ProbabilityLawExpr:
        parameters = denote(expression.parameters)
        require(parameters is not None, "PROBABILITY_PARAMETER_DENOTATION")
        return Denotation("probability-law", LawDenotation(
            expression.identity, expression.sample_type, parameters,
        ))
    if type(expression) in (SampleExpr, OpaqueExecution):
        return None
    require(False, "UNSUPPORTED_EXPRESSION", type(expression).__name__)
    raise AssertionError("unreachable")


def check(expression: Expr) -> CheckedTerm:
    """Recompute the public typing/effect/denotation contract for a checked term."""
    require(isinstance(expression, Expr), "EXPRESSION_REQUIRED")
    return CheckedTerm(expression, expression.type, expression.effects, denote(expression))


def type_of(expression: Expr) -> ScientificType:
    return check(expression).type


def effects_of(expression: Expr) -> EffectRow:
    require(isinstance(expression, Expr), "EXPRESSION_REQUIRED")
    return expression.effects


def _export_type(value: ScientificType) -> dict[str, object]:
    if type(value) is ScalarType:
        return {"kind": "rational"}
    if type(value) is BoolType:
        return {"kind": "boolean"}
    if type(value) is QuantityType:
        result: dict[str, object] = {"kind": "quantity", "unit": value.unit.export()}
        for name, identity in zip(("frame", "coordinate", "time"), value.context, strict=True):
            result[name] = None if identity is None else identity.name
        return result
    if type(value) is RecordType:
        return {"kind": "record", "fields": [[name, _export_type(ty)] for name, ty in value.fields]}
    if type(value) is ArrayType:
        return {"kind": "array", "shape": list(value.shape), "element": _export_type(value.element)}
    if type(value) is IntervalType:
        return {"kind": "interval", "element": _export_type(value.element)}
    if type(value) is IdentifiedSetType:
        return {
            "kind": "identified-set", "identity": value.identity.name,
            "element": _export_type(value.element),
        }
    if type(value) is ProbabilityLawType:
        return {
            "kind": "probability-law", "identity": value.identity.name,
            "sample": _export_type(value.sample),
        }
    if type(value) is MissingType:
        return {"kind": "missing", "present": _export_type(value.present)}
    require(False, "UNSUPPORTED_TYPE")
    raise AssertionError("unreachable")


def _export_denotation(value: Denotation) -> dict[str, object]:
    sort, payload = value.sort, value.value
    if sort == "rational":
        require(type(payload) is Fraction, "DENOTATION")
        return {"kind": sort, "value": format_q(payload)}
    if sort == "boolean":
        require(type(payload) is bool, "DENOTATION")
        return {"kind": sort, "value": payload}
    if sort == "quantity":
        require(type(payload) is ReferenceQuantity, "DENOTATION")
        return {
            "kind": sort, "measure_type": payload.measure_type.export(),
            "reference_value": format_q(payload.value),
        }
    if sort == "missing":
        require(type(payload) is str, "DENOTATION")
        return {"kind": sort, "reason": payload, "present": False}
    if sort == "record":
        return {"kind": sort, "fields": [
            [name, _export_denotation(item)] for name, item in payload  # type: ignore[union-attr]
        ]}
    if sort == "array":
        require(type(payload) is ArrayDenotation, "DENOTATION")
        return {
            "kind": sort, "shape": list(payload.shape), "layout": "row-major-flat",
            "elements": [_export_denotation(item) for item in payload.elements],
        }
    if sort == "interval":
        lower, upper = payload  # type: ignore[misc]
        return {"kind": sort, "closed": True, "lower": _export_denotation(lower),
                "upper": _export_denotation(upper)}
    if sort == "identified-set":
        require(type(payload) is IdentifiedSetDenotation, "DENOTATION")
        return {
            "kind": sort, "identity": payload.identity.name, "form": "finite-union-of-closed-intervals",
            "intervals": [_export_denotation(item) for item in payload.intervals],
            "statistical_identification_established": False,
        }
    if sort == "probability-law":
        require(type(payload) is LawDenotation, "DENOTATION")
        return {
            "kind": sort, "identity": payload.identity.name,
            "sample_type": _export_type(payload.sample),
            "parameters": _export_denotation(payload.parameters),
            "probability_measure_constructed": False,
            "empirical_validity_established": False,
        }
    require(False, "UNSUPPORTED_DENOTATION", sort)
    raise AssertionError("unreachable")


def export(expression: Expr) -> dict[str, object]:
    """Export type, effects, source span, and (when available) exact denotation."""
    checked = check(expression)
    return {
        "format": EXPORT_FORMAT,
        "expression": expression.kind,
        "type": _export_type(checked.type),
        "effects": checked.effects.export(),
        "span": expression.span.export(),
        "denotation": None if checked.denotation is None else checked.denotation.export(),
        "exact_denotation_available": checked.denotation is not None,
        "execution_performed": False,
        "empirical_validity_established": False,
        "qualification_established": False,
    }


__all__ = [
    "EXPORT_FORMAT", "MAX_ARRAY_ELEMENTS", "MAX_ARRAY_EXTENT", "MAX_ARRAY_RANK",
    "AffineKind", "ArrayDenotation", "ArrayLiteral", "ArrayType", "AssumptionId",
    "BinaryExpr", "BinaryOperator", "BoolType", "BooleanLiteral", "CheckedTerm", "ComparisonExpr",
    "ComparisonOperator", "ConditionalExpr", "CoordinateId", "Denotation", "Effect",
    "EffectRow", "EmpiricalAssumption", "ExecutionId", "Expr", "FrameId", "IdentifiedSetDenotation",
    "IdentifiedSetLiteral", "IdentifiedSetType", "IntervalLiteral", "IntervalType", "LawDenotation",
    "LawId", "MeasureType", "MissingExpr", "MissingType", "NumericType", "OpaqueExecution", "PURE",
    "ProbabilityLawExpr", "ProbabilityLawType", "QuantityLiteral", "QuantityType", "RecordLiteral",
    "RecordType", "ReferenceQuantity", "SampleExpr", "ScalarLiteral", "ScalarType", "ScientificType",
    "SetId", "SourceSpan", "TimeId", "Unit", "check", "denote", "effects_of", "exact_rational",
    "export", "type_of",
]
