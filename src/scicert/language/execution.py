"""Bounded deterministic execution for the pure exact typed-IR fragment.

This module is an independent reference interpreter, not a compiler or a
qualification result.  It evaluates scalar arithmetic, difference quantities,
flat arrays, and closed intervals with exact rational arithmetic.  Every node
consumes one step, children run from left to right, and all outcomes retain the
caller-supplied source/IR/environment identities.

The interpreter deliberately does not call ``typed_ir.check`` or
``typed_ir.denote``.  Unit charts and affine result types are delegated to the
shared ``scicert.core.measures`` implementation.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import re
from typing import TypeAlias

from scicert.core import measures
from scicert.core.errors import VerificationError, require
from scicert.language import typed_ir
from scicert.numerics.rational import format_q


EXPORT_FORMAT = "scicert-language-execution/0.1"
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")


@dataclass(frozen=True, slots=True)
class ExecutionLimits:
    """Independent deterministic budgets; zero is a valid exhausted budget."""

    max_steps: int = 10_000
    max_depth: int = 128
    max_array_elements: int = typed_ir.MAX_ARRAY_ELEMENTS

    def __post_init__(self) -> None:
        for name in ("max_steps", "max_depth", "max_array_elements"):
            value = getattr(self, name)
            require(type(value) is int and value >= 0, "EXECUTION_LIMIT", name)

    def export(self) -> dict[str, int]:
        return {
            "max_steps": self.max_steps,
            "max_depth": self.max_depth,
            "max_array_elements": self.max_array_elements,
        }


DEFAULT_LIMITS = ExecutionLimits()


@dataclass(frozen=True, slots=True)
class ExecutionIdentity:
    """Explicit identity labels; IR/environment digests are not recomputed here."""

    source_sha256: str
    ir_sha256: str
    environment_sha256: str

    def __post_init__(self) -> None:
        for name in ("source_sha256", "ir_sha256", "environment_sha256"):
            value = getattr(self, name)
            require(type(value) is str and _DIGEST.fullmatch(value) is not None,
                    "EXECUTION_IDENTITY", name)

    def export(self) -> dict[str, str]:
        return {
            "source_sha256": self.source_sha256,
            "ir_sha256": self.ir_sha256,
            "environment_sha256": self.environment_sha256,
        }


@dataclass(frozen=True, slots=True)
class ScalarValue:
    value: Fraction

    def __post_init__(self) -> None:
        object.__setattr__(self, "value", typed_ir.exact_rational(self.value))

    def export(self) -> dict[str, str]:
        return {"kind": "scalar", "value": format_q(self.value)}


@dataclass(frozen=True, slots=True)
class BooleanValue:
    value: bool

    def __post_init__(self) -> None:
        require(type(self.value) is bool, "BOOLEAN_VALUE")

    def export(self) -> dict[str, object]:
        return {"kind": "boolean", "value": self.value}


@dataclass(frozen=True, slots=True)
class QuantityValue:
    """A difference-quantity reading in its reference unit chart."""

    measure_type: typed_ir.MeasureType
    reference_value: Fraction

    def __post_init__(self) -> None:
        require(type(self.measure_type) is typed_ir.MeasureType, "MEASURE_TYPE")
        require(self.measure_type.kind is typed_ir.AffineKind.DIFFERENCE,
                "UNSUPPORTED_POINT_QUANTITY")
        object.__setattr__(self, "reference_value", typed_ir.exact_rational(self.reference_value))

    def export(self) -> dict[str, object]:
        return {
            "kind": "quantity",
            "measure_type": self.measure_type.export(),
            "reference_value": format_q(self.reference_value),
        }


NumericValue: TypeAlias = ScalarValue | QuantityValue


@dataclass(frozen=True, slots=True)
class ArrayValue:
    shape: tuple[int, ...]
    elements: tuple[NumericValue, ...]

    def __post_init__(self) -> None:
        require(type(self.shape) is tuple and bool(self.shape), "ARRAY_SHAPE")
        require(all(type(extent) is int and extent > 0 for extent in self.shape), "ARRAY_SHAPE")
        count = 1
        for extent in self.shape:
            count *= extent
        require(count == len(self.elements), "ARRAY_SHAPE")
        require(all(type(value) in (ScalarValue, QuantityValue) for value in self.elements),
                "ARRAY_ELEMENT_TYPE")

    def export(self) -> dict[str, object]:
        return {
            "kind": "array",
            "shape": list(self.shape),
            "layout": "row-major-flat",
            "elements": [value.export() for value in self.elements],
        }


@dataclass(frozen=True, slots=True)
class IntervalValue:
    lower: NumericValue
    upper: NumericValue

    def __post_init__(self) -> None:
        require(type(self.lower) in (ScalarValue, QuantityValue), "INTERVAL_TYPE")
        require(type(self.lower) is type(self.upper), "INTERVAL_TYPE")
        if type(self.lower) is QuantityValue:
            require(type(self.upper) is QuantityValue
                    and self.lower.measure_type == self.upper.measure_type, "INTERVAL_TYPE")
            lower, upper = self.lower.reference_value, self.upper.reference_value
        else:
            lower, upper = self.lower.value, self.upper.value  # type: ignore[union-attr]
        require(lower <= upper, "INTERVAL_ORDER")

    def export(self) -> dict[str, object]:
        return {
            "kind": "interval",
            "closed": True,
            "lower": self.lower.export(),
            "upper": self.upper.export(),
        }


ExecutionValue: TypeAlias = ScalarValue | BooleanValue | QuantityValue | ArrayValue | IntervalValue


@dataclass(frozen=True, slots=True)
class TraceEvent:
    sequence: int
    depth: int
    expression: str
    span: typed_ir.SourceSpan
    outcome: str
    code: str | None = None
    value: ExecutionValue | None = None

    def __post_init__(self) -> None:
        require(type(self.sequence) is int and self.sequence >= 0, "TRACE_SEQUENCE")
        require(type(self.depth) is int and self.depth >= 0, "TRACE_DEPTH")
        require(type(self.expression) is str and bool(self.expression), "TRACE_EXPRESSION")
        require(type(self.span) is typed_ir.SourceSpan, "SOURCE_SPAN")
        require(self.outcome in ("success", "unsupported", "failure", "resource"), "TRACE_OUTCOME")
        require((self.outcome == "success") == (self.code is None), "TRACE_CODE")
        require((self.outcome == "success") == (self.value is not None), "TRACE_VALUE")

    def export(self) -> dict[str, object]:
        return {
            "sequence": self.sequence,
            "depth": self.depth,
            "expression": self.expression,
            "span": self.span.export(),
            "outcome": self.outcome,
            "code": self.code,
            "value": None if self.value is None else self.value.export(),
        }


@dataclass(frozen=True, slots=True)
class ExecutionResult:
    identity: ExecutionIdentity
    limits: ExecutionLimits
    status: str
    code: str | None
    value: ExecutionValue | None
    steps: int
    trace: tuple[TraceEvent, ...]

    def __post_init__(self) -> None:
        require(type(self.identity) is ExecutionIdentity, "EXECUTION_IDENTITY")
        require(type(self.limits) is ExecutionLimits, "EXECUTION_LIMIT")
        require(self.status in ("success", "unsupported", "failure", "resource"), "EXECUTION_STATUS")
        require((self.status == "success") == (self.code is None), "EXECUTION_CODE")
        require((self.status == "success") == (self.value is not None), "EXECUTION_VALUE")
        require(type(self.steps) is int and self.steps >= 0, "EXECUTION_STEPS")
        require(type(self.trace) is tuple, "EXECUTION_TRACE")

    def export(self) -> dict[str, object]:
        return {
            "format": EXPORT_FORMAT,
            "status": self.status,
            "code": self.code,
            "identity": self.identity.export(),
            "limits": self.limits.export(),
            "steps": self.steps,
            "value": None if self.value is None else self.value.export(),
            "trace": [event.export() for event in self.trace],
        }


@dataclass(frozen=True, slots=True)
class _Outcome:
    status: str
    code: str | None = None
    value: ExecutionValue | None = None


_SUCCESS = "success"


def _succeed(value: ExecutionValue) -> _Outcome:
    return _Outcome(_SUCCESS, value=value)


def _fail(status: str, code: str) -> _Outcome:
    return _Outcome(status, code=code)


class _Interpreter:
    def __init__(self, identity: ExecutionIdentity, limits: ExecutionLimits):
        self.identity = identity
        self.limits = limits
        self.steps = 0
        self.events: list[TraceEvent] = []

    def run(self, expression: typed_ir.Expr) -> ExecutionResult:
        outcome = self.evaluate(expression, 0)
        return ExecutionResult(
            self.identity, self.limits, outcome.status, outcome.code,
            outcome.value, self.steps, tuple(self.events),
        )

    def event(self, expression: typed_ir.Expr, depth: int, outcome: _Outcome) -> _Outcome:
        self.events.append(TraceEvent(
            len(self.events), depth, expression.kind, expression.span,
            outcome.status, outcome.code, outcome.value,
        ))
        return outcome

    def evaluate(self, expression: typed_ir.Expr, depth: int) -> _Outcome:
        if depth >= self.limits.max_depth:
            return self.event(expression, depth, _fail("resource", "EXECUTION_DEPTH_LIMIT"))
        if self.steps >= self.limits.max_steps:
            return self.event(expression, depth, _fail("resource", "EXECUTION_STEP_LIMIT"))
        self.steps += 1
        if expression.span.source != self.identity.source_sha256:
            return self.event(expression, depth, _fail("failure", "SOURCE_IDENTITY_MISMATCH"))
        if not expression.effects.is_pure:
            return self.event(expression, depth, _fail("unsupported", "UNSUPPORTED_EFFECTFUL_EXECUTION"))

        try:
            if type(expression) is typed_ir.ScalarLiteral:
                outcome = _succeed(ScalarValue(expression.value))
            elif type(expression) is typed_ir.BooleanLiteral:
                outcome = _succeed(BooleanValue(expression.value))
            elif type(expression) is typed_ir.QuantityLiteral:
                outcome = self.quantity(expression)
            elif type(expression) is typed_ir.ArrayLiteral:
                outcome = self.array(expression, depth)
            elif type(expression) is typed_ir.BinaryExpr:
                outcome = self.binary(expression, depth)
            elif type(expression) is typed_ir.ComparisonExpr:
                outcome = self.comparison(expression, depth)
            elif type(expression) is typed_ir.ConditionalExpr:
                outcome = self.conditional(expression, depth)
            elif type(expression) is typed_ir.IntervalLiteral:
                outcome = self.interval(expression, depth)
            else:
                outcome = _fail("unsupported", "UNSUPPORTED_EXPRESSION")
        except VerificationError as error:
            outcome = _fail("failure", error.code)
        return self.event(expression, depth, outcome)

    def quantity(self, expression: typed_ir.QuantityLiteral) -> _Outcome:
        unit = expression.quantity_type.unit
        if unit.kind is typed_ir.AffineKind.POINT:
            return _fail("unsupported", "UNSUPPORTED_POINT_QUANTITY")
        (kind, dimension, origin), reference = measures.reading({
            "unit": unit.wire(), "value": format_q(expression.value),
        })
        measure_type = typed_ir.MeasureType(typed_ir.AffineKind(kind), dimension, origin)
        return _succeed(QuantityValue(measure_type, reference))

    def array(self, expression: typed_ir.ArrayLiteral, depth: int) -> _Outcome:
        array_type = expression.array_type
        count = array_type.element_count
        if count > self.limits.max_array_elements:
            return _fail("resource", "EXECUTION_ARRAY_LIMIT")
        if len(expression.values) != count:
            return _fail("failure", "ARRAY_SHAPE")
        if (type(array_type.element) is typed_ir.QuantityType
                and array_type.element.unit.kind is typed_ir.AffineKind.POINT):
            return _fail("unsupported", "UNSUPPORTED_POINT_QUANTITY")
        elements: list[NumericValue] = []
        for child in expression.values:
            evaluated = self.evaluate(child, depth + 1)
            if evaluated.status != _SUCCESS:
                return evaluated
            value = evaluated.value
            if type(value) not in (ScalarValue, QuantityValue):
                return _fail("failure", "ARRAY_ELEMENT_TYPE")
            if child.type != array_type.element:
                return _fail("failure", "ARRAY_ELEMENT_TYPE")
            elements.append(value)
        return _succeed(ArrayValue(array_type.shape, tuple(elements)))

    def binary(self, expression: typed_ir.BinaryExpr, depth: int) -> _Outcome:
        left = self.evaluate(expression.left, depth + 1)
        if left.status != _SUCCESS:
            return left
        right = self.evaluate(expression.right, depth + 1)
        if right.status != _SUCCESS:
            return right
        x, y = left.value, right.value
        if type(x) is ScalarValue and type(y) is ScalarValue:
            return _succeed(ScalarValue(self.apply(expression.operator, x.value, y.value)))
        if type(x) is not QuantityValue or type(y) is not QuantityValue:
            return _fail("failure", "BINARY_TYPE")
        inferred = measures.infer(
            expression.operator.value, x.measure_type.wire(), y.measure_type.wire(),
        )
        result_type = typed_ir.MeasureType(
            typed_ir.AffineKind(inferred["kind"]), tuple(inferred["dimension"]), inferred.get("origin"),
        )
        value = self.apply(expression.operator, x.reference_value, y.reference_value)
        return _succeed(QuantityValue(result_type, value))

    def comparison(self, expression: typed_ir.ComparisonExpr, depth: int) -> _Outcome:
        left = self.evaluate(expression.left, depth + 1)
        if left.status != _SUCCESS:
            return left
        right = self.evaluate(expression.right, depth + 1)
        if right.status != _SUCCESS:
            return right
        x, y = left.value, right.value
        left_type, right_type = expression.left.type, expression.right.type
        if type(x) is ScalarValue and type(y) is ScalarValue:
            if type(left_type) is not typed_ir.ScalarType or type(right_type) is not typed_ir.ScalarType:
                return _fail("failure", "COMPARISON_TYPE")
            a, b = x.value, y.value
        elif type(x) is QuantityValue and type(y) is QuantityValue:
            if (type(left_type) is not typed_ir.QuantityType
                    or type(right_type) is not typed_ir.QuantityType
                    or left_type.semantic_key != right_type.semantic_key
                    or x.measure_type != y.measure_type):
                return _fail("failure", "COMPARISON_TYPE")
            a, b = x.reference_value, y.reference_value
        else:
            return _fail("failure", "COMPARISON_TYPE")
        return _succeed(BooleanValue(self.compare(expression.operator, a, b)))

    def conditional(self, expression: typed_ir.ConditionalExpr, depth: int) -> _Outcome:
        condition = self.evaluate(expression.condition, depth + 1)
        if condition.status != _SUCCESS:
            return condition
        if type(condition.value) is not BooleanValue or type(expression.condition.type) is not typed_ir.BoolType:
            return _fail("failure", "CONDITION_TYPE")
        then_type, else_type = expression.then_branch.type, expression.else_branch.type
        if type(then_type) is typed_ir.ScalarType and type(else_type) is typed_ir.ScalarType:
            expected_measure = None
        elif (type(then_type) is typed_ir.QuantityType and type(else_type) is typed_ir.QuantityType
                and then_type.semantic_key == else_type.semantic_key):
            expected_measure = then_type.unit.measure_type
        else:
            return _fail("failure", "CONDITIONAL_TYPE")
        selected = expression.then_branch if condition.value.value else expression.else_branch
        result = self.evaluate(selected, depth + 1)
        if result.status != _SUCCESS:
            return result
        if expected_measure is None:
            if type(result.value) is not ScalarValue:
                return _fail("failure", "CONDITIONAL_TYPE")
        elif type(result.value) is not QuantityValue or result.value.measure_type != expected_measure:
            return _fail("failure", "CONDITIONAL_TYPE")
        return result

    def interval(self, expression: typed_ir.IntervalLiteral, depth: int) -> _Outcome:
        lower = self.evaluate(expression.lower, depth + 1)
        if lower.status != _SUCCESS:
            return lower
        upper = self.evaluate(expression.upper, depth + 1)
        if upper.status != _SUCCESS:
            return upper
        x, y = lower.value, upper.value
        lower_type, upper_type = expression.lower.type, expression.upper.type
        if type(x) is ScalarValue and type(y) is ScalarValue:
            if type(lower_type) is not typed_ir.ScalarType or type(upper_type) is not typed_ir.ScalarType:
                return _fail("failure", "INTERVAL_TYPE")
            ordered = x.value <= y.value
        elif type(x) is QuantityValue and type(y) is QuantityValue:
            if (type(lower_type) is not typed_ir.QuantityType
                    or type(upper_type) is not typed_ir.QuantityType
                    or lower_type.semantic_key != upper_type.semantic_key
                    or x.measure_type != y.measure_type):
                return _fail("failure", "INTERVAL_TYPE")
            ordered = x.reference_value <= y.reference_value
        else:
            return _fail("failure", "INTERVAL_TYPE")
        if not ordered:
            return _fail("failure", "INTERVAL_ORDER")
        return _succeed(IntervalValue(x, y))

    @staticmethod
    def compare(operator: typed_ir.ComparisonOperator, left: Fraction, right: Fraction) -> bool:
        if operator is typed_ir.ComparisonOperator.EQ:
            return left == right
        if operator is typed_ir.ComparisonOperator.NE:
            return left != right
        if operator is typed_ir.ComparisonOperator.LT:
            return left < right
        if operator is typed_ir.ComparisonOperator.LE:
            return left <= right
        if operator is typed_ir.ComparisonOperator.GT:
            return left > right
        if operator is typed_ir.ComparisonOperator.GE:
            return left >= right
        raise VerificationError("COMPARISON_OPERATOR", str(operator))

    @staticmethod
    def apply(operator: typed_ir.BinaryOperator, left: Fraction, right: Fraction) -> Fraction:
        if operator is typed_ir.BinaryOperator.ADD:
            return left + right
        if operator is typed_ir.BinaryOperator.SUB:
            return left - right
        if operator is typed_ir.BinaryOperator.MUL:
            return left * right
        raise VerificationError("UNSUPPORTED_EXPRESSION", str(operator))


def execute(
    expression: typed_ir.Expr,
    identity: ExecutionIdentity,
    *,
    limits: ExecutionLimits | None = None,
) -> ExecutionResult:
    """Execute one closed term under explicit identities and resource bounds."""

    require(isinstance(expression, typed_ir.Expr), "EXPRESSION_REQUIRED")
    require(type(identity) is ExecutionIdentity, "EXECUTION_IDENTITY")
    budgets = DEFAULT_LIMITS if limits is None else limits
    require(type(budgets) is ExecutionLimits, "EXECUTION_LIMIT")
    return _Interpreter(identity, budgets).run(expression)


def export(result: ExecutionResult) -> dict[str, object]:
    require(type(result) is ExecutionResult, "EXECUTION_RESULT")
    return result.export()


__all__ = [
    "ArrayValue", "BooleanValue", "DEFAULT_LIMITS", "EXPORT_FORMAT", "ExecutionIdentity", "ExecutionLimits",
    "ExecutionResult", "ExecutionValue", "IntervalValue", "NumericValue", "QuantityValue",
    "ScalarValue", "TraceEvent", "execute", "export",
]
