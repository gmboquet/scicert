"""Fail-closed lowering of a bounded pure AST fragment to typed IR.

The admitted fragment contains sequential typed ``let`` declarations, exact
scalar/difference-quantity arithmetic, Boolean comparisons and numeric
conditionals, flat arrays, and closed intervals.  Previous bindings are
immutable and are substituted into later expressions;
this module does not add variables, recursion, execution, or compilation to the
typed IR.  Operations without a typed-IR node are folded only from exact,
finite denotations.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import hashlib
from typing import TypeAlias

from scicert.core import measures
from scicert.core.errors import VerificationError
from scicert.language import syntax as ast
from scicert.language import typed_ir as ir


LOWERING_FORMAT = "scicert-language-lowering/0.1"
MAX_POWER = 64
_ZERO = (0, 0, 0, 0, 0, 0, 0)


def _dimension(**axes: int) -> tuple[int, ...]:
    order = ("length", "mass", "time", "current", "temperature", "amount", "luminous")
    return tuple(axes.get(name, 0) for name in order)


# A symbol denotes an exact difference-unit chart.  Derived entries are
# definitions, not a second arithmetic implementation: products and quotients
# below still pass through the same dimensional representation as typed IR.
_UNIT_SYMBOLS: dict[str, tuple[tuple[int, ...], Fraction]] = {
    "1": (_ZERO, Fraction(1)),
    "m": (_dimension(length=1), Fraction(1)),
    "km": (_dimension(length=1), Fraction(1000)),
    "cm": (_dimension(length=1), Fraction(1, 100)),
    "mm": (_dimension(length=1), Fraction(1, 1000)),
    "kg": (_dimension(mass=1), Fraction(1)),
    "g": (_dimension(mass=1), Fraction(1, 1000)),
    "mg": (_dimension(mass=1), Fraction(1, 1_000_000)),
    "s": (_dimension(time=1), Fraction(1)),
    "ms": (_dimension(time=1), Fraction(1, 1000)),
    "min": (_dimension(time=1), Fraction(60)),
    "h": (_dimension(time=1), Fraction(3600)),
    "A": (_dimension(current=1), Fraction(1)),
    "K": (_dimension(temperature=1), Fraction(1)),
    "mol": (_dimension(amount=1), Fraction(1)),
    "cd": (_dimension(luminous=1), Fraction(1)),
    "Hz": (_dimension(time=-1), Fraction(1)),
    "N": (_dimension(length=1, mass=1, time=-2), Fraction(1)),
    "J": (_dimension(length=2, mass=1, time=-2), Fraction(1)),
    "W": (_dimension(length=2, mass=1, time=-3), Fraction(1)),
    "Pa": (_dimension(length=-1, mass=1, time=-2), Fraction(1)),
}
_POINT_UNITS = frozenset({"degc", "celsius", "degf", "fahrenheit"})
NumericType: TypeAlias = ir.ScalarType | ir.QuantityType
ValueType: TypeAlias = NumericType | ir.BoolType


class LoweringError(ValueError):
    """A source-bound diagnostic for a rejected lowering input."""

    def __init__(self, code: str, message: str, span: ast.Span, source_sha256: str):
        self.code = code
        self.message = message
        self.span = span
        self.source_sha256 = source_sha256
        super().__init__(f"{code} at {span.start.line}:{span.start.column}: {message}")

    def diagnostic(self) -> dict[str, object]:
        return {
            "code": self.code,
            "message": self.message,
            "source_sha256": self.source_sha256,
            "span": self.span.to_dict(),
        }


@dataclass(frozen=True, slots=True)
class SourceMapEntry:
    binding: str
    ast_kind: str
    ir_kind: str
    ast_span: ast.Span
    ir_span: ir.SourceSpan

    def export(self) -> dict[str, object]:
        return {
            "binding": self.binding,
            "ast_kind": self.ast_kind,
            "ir_kind": self.ir_kind,
            "ast_span": self.ast_span.to_dict(),
            "ir_span": self.ir_span.export(),
        }


@dataclass(frozen=True, slots=True)
class LoweredBinding:
    name: str
    declaration_span: ast.Span
    name_span: ast.Span
    declared_type: ir.ScientificType
    expression: ir.Expr

    def export(self) -> dict[str, object]:
        return {
            "name": self.name,
            "declaration_span": self.declaration_span.to_dict(),
            "name_span": self.name_span.to_dict(),
            "expression": ir.export(self.expression),
        }


@dataclass(frozen=True, slots=True)
class LoweredModule:
    language_version: str
    module_path: tuple[str, ...]
    module_version: str
    source: ast.SourceIdentity
    bindings: tuple[LoweredBinding, ...]
    source_map: tuple[SourceMapEntry, ...]

    def export(self) -> dict[str, object]:
        return {
            "format": LOWERING_FORMAT,
            "language_version": self.language_version,
            "module": {"path": list(self.module_path), "version": self.module_version},
            "source": {
                "text": self.source.text,
                "raw_utf8_hex": self.source.raw.hex(),
                "byte_length": self.source.byte_length,
                "sha256": self.source.sha256,
            },
            "bindings": [binding.export() for binding in self.bindings],
            "source_map": [entry.export() for entry in self.source_map],
            "binding_semantics": "sequential-immutable-substitution",
            "execution_performed": False,
            "compilation_performed": False,
            "empirical_validity_established": False,
            "qualification_established": False,
        }


class SourceAdapter:
    """Validate source identity and translate code-point spans to byte spans."""

    def __init__(self, source: ast.SourceIdentity):
        self.source = source
        digest = "sha256:" + hashlib.sha256(source.raw).hexdigest()
        self.digest = digest
        fallback = ast.Span(
            ast.Position(0, 0, 1, 1), ast.Position(0, 0, 1, 1),
        )
        try:
            encoded = source.text.encode("utf-8")
        except UnicodeEncodeError:
            raise LoweringError(
                "SOURCE_IDENTITY", "source text is not valid UTF-8", fallback, digest,
            ) from None
        if (
            type(source.raw) is not bytes
            or type(source.text) is not str
            or type(source.byte_length) is not int
            or type(source.sha256) is not str
            or encoded != source.raw
            or source.byte_length != len(source.raw)
            or source.sha256 != digest
        ):
            raise LoweringError(
                "SOURCE_IDENTITY", "source text, bytes, length, and digest must agree",
                fallback, digest,
            )
        self._bytes = [0]
        self._positions: list[tuple[int, int] | None] = [(1, 1)]
        byte_offset = 0
        line = column = 1
        text = source.text
        for index, char in enumerate(text):
            byte_offset += len(char.encode("utf-8"))
            self._bytes.append(byte_offset)
            if char == "\r" and index + 1 < len(text) and text[index + 1] == "\n":
                # No parser token boundary can occur between CR and LF.
                self._positions.append(None)
            elif char in "\r\n":
                if char == "\n" or index + 1 == len(text) or text[index + 1] != "\n":
                    line, column = line + 1, 1
                self._positions.append((line, column))
            else:
                column += 1
                self._positions.append((line, column))
        if len(self._bytes) - 1 > ir.MAX_SPAN_OFFSET:
            raise LoweringError(
                "RESOURCE_LIMIT", "source exceeds typed-IR span offsets", fallback, digest,
            )

    def span(self, span: ast.Span) -> ir.SourceSpan:
        start = self._position(span.start)
        end = self._position(span.end)
        if start[0] > end[0]:
            raise LoweringError(
                "SOURCE_SPAN", "span start must not follow its end", span, self.digest,
            )
        return ir.SourceSpan(self.digest, start[1], end[1])

    def _position(self, position: ast.Position) -> tuple[int, int]:
        if (
            type(position.offset) is not int
            or type(position.byte_offset) is not int
            or type(position.line) is not int
            or type(position.column) is not int
            or not 0 <= position.offset < len(self._bytes)
        ):
            raise LoweringError(
                "SOURCE_SPAN", "position is outside the identified source",
                ast.Span(position, position), self.digest,
            )
        expected = self._positions[position.offset]
        if (
            expected is None
            or position.byte_offset != self._bytes[position.offset]
            or (position.line, position.column) != expected
        ):
            raise LoweringError(
                "SOURCE_SPAN", "code-point, byte, line, and column offsets must agree",
                ast.Span(position, position), self.digest,
            )
        return position.offset, position.byte_offset


def parse_unit(text: str, span: ast.Span, digest: str) -> ir.QuantityType:
    """Parse the explicit bounded difference-unit grammar.

    Grammar: factor (("*" | "/") factor)*; a factor is a known symbol with an
    optional signed decimal integer exponent.  Whitespace and implicit products
    are deliberately not admitted.
    """

    if text.lower() in _POINT_UNITS:
        raise LoweringError(
            "POINT_UNIT_UNSUPPORTED", "point units and implicit temperature origins are not lowered",
            span, digest,
        )
    if not text:
        raise LoweringError("UNIT_SYNTAX", "unit must not be empty", span, digest)
    index = 0
    dimension = [0] * 7
    scale = Fraction(1)
    operation = 1

    def syntax(message: str) -> None:
        raise LoweringError("UNIT_SYNTAX", message, span, digest)

    while index < len(text):
        start = index
        if text[index] == "1":
            index += 1
        elif "A" <= text[index] <= "Z" or "a" <= text[index] <= "z":
            while index < len(text) and (
                "A" <= text[index] <= "Z" or "a" <= text[index] <= "z"
            ):
                index += 1
        else:
            syntax("expected a known unit symbol")
        symbol = text[start:index]
        if symbol not in _UNIT_SYMBOLS:
            raise LoweringError(
                "UNIT_UNKNOWN_SYMBOL", f"unknown unit symbol {symbol!r}", span, digest,
            )
        exponent = 1
        if index < len(text) and text[index] == "^":
            index += 1
            sign = 1
            if index < len(text) and text[index] in "+-":
                sign = -1 if text[index] == "-" else 1
                index += 1
            start = index
            while index < len(text) and "0" <= text[index] <= "9":
                index += 1
            if start == index:
                syntax("a unit exponent requires decimal digits")
            if index - start > 3:
                raise LoweringError(
                    "UNIT_EXPONENT_LIMIT", "unit exponent is too large", span, digest,
                )
            exponent = sign * int(text[start:index])
            if abs(exponent) > MAX_POWER:
                raise LoweringError(
                    "UNIT_EXPONENT_LIMIT", f"absolute unit exponent must be at most {MAX_POWER}",
                    span, digest,
                )
        symbol_dimension, symbol_scale = _UNIT_SYMBOLS[symbol]
        effective = exponent * operation
        for axis in range(7):
            dimension[axis] += effective * symbol_dimension[axis]
            if not -127 <= dimension[axis] <= 127:
                raise LoweringError(
                    "UNIT_DIMENSION_LIMIT", "unit dimension exceeds the shared seven-axis bound",
                    span, digest,
                )
        scale = scale * symbol_scale**exponent if operation == 1 else scale / symbol_scale**exponent
        if index == len(text):
            break
        if text[index] not in "*/":
            syntax("expected '*' or '/' between unit factors")
        operation = 1 if text[index] == "*" else -1
        index += 1
        if index == len(text):
            syntax("unit expression must not end with a product or division")
    try:
        return ir.QuantityType(ir.Unit(tuple(dimension), scale=scale))
    except VerificationError as error:
        raise LoweringError(error.code, error.message, span, digest) from None


class _Lowerer:
    def __init__(self, module: ast.Module):
        if type(module) is not ast.Module:
            raise TypeError("module must be a parsed syntax.Module")
        self.module = module
        self.adapter = SourceAdapter(module.source)
        self.digest = self.adapter.digest
        self.declarations = {
            declaration.name: index for index, declaration in enumerate(module.declarations)
        }
        self.environment: dict[str, ir.Expr] = {}
        self.current = ""
        self.source_map: list[SourceMapEntry] = []

    def fail(self, code: str, message: str, span: ast.Span) -> None:
        raise LoweringError(code, message, span, self.digest)

    def checked(self, action, span: ast.Span):
        try:
            return action()
        except VerificationError as error:
            self.fail(error.code, error.message, span)

    def run(self) -> LoweredModule:
        bindings: list[LoweredBinding] = []
        for declaration in self.module.declarations:
            if type(declaration) is ast.FunctionDeclaration:
                self.fail(
                    "UNSUPPORTED_DECLARATION", "functions and recursive bindings are not lowered",
                    declaration.span,
                )
            if type(declaration) is ast.ScientificDeclaration:
                self.fail(
                    "UNSUPPORTED_DECLARATION",
                    f"scientific declaration {declaration.kind!r} is outside this lowering slice",
                    declaration.span,
                )
            if type(declaration) is not ast.LetDeclaration:
                self.fail("UNSUPPORTED_DECLARATION", "only let declarations are lowered", declaration.span)
            if len(declaration.effects) != 1 or declaration.effects[0].name != "pure":
                self.fail(
                    "UNSUPPORTED_EFFECT", "only the explicit singleton pure effect is lowered",
                    declaration.effects[0].span if declaration.effects else declaration.span,
                )
            self.current = declaration.name
            expression = self.declaration(declaration)
            binding = LoweredBinding(
                declaration.name, declaration.span, declaration.name_span,
                expression.type, expression,
            )
            self.environment[declaration.name] = expression
            bindings.append(binding)
            self.source_map.append(SourceMapEntry(
                declaration.name, type(declaration.value).__name__, expression.kind,
                declaration.value.span, expression.span,
            ))
        return LoweredModule(
            self.module.language_version, self.module.module.path, self.module.module.version,
            self.module.source, tuple(bindings), tuple(self.source_map),
        )

    def declaration(self, declaration: ast.LetDeclaration) -> ir.Expr:
        annotation = declaration.annotation
        if type(annotation) in (ast.RealAnnotation, ast.BoolAnnotation, ast.QuantityAnnotation):
            expected = self.annotation_type(annotation)
            value = self.expression(declaration.value, expected)
            return self.coerce_value(value, expected, declaration.value.span)
        if type(annotation) is ast.ArrayAnnotation:
            if type(annotation.element) not in (ast.RealAnnotation, ast.QuantityAnnotation):
                self.fail(
                    "UNSUPPORTED_ARRAY_SHAPE", "only flat arrays of Real or Quantity are lowered",
                    annotation.span,
                )
            call = self.ungroup(declaration.value)
            if type(call) is not ast.CallExpr or call.callee.name != "array":
                self.fail("ARRAY_INTRINSIC_REQUIRED", "Array annotations require array(...)", declaration.value.span)
            if not call.arguments:
                self.fail("UNSUPPORTED_ARRAY_SHAPE", "empty arrays have no unambiguous element shape", call.span)
            if any(type(self.ungroup(value)) is ast.CallExpr and self.ungroup(value).callee.name == "array"
                   for value in call.arguments):
                self.fail("UNSUPPORTED_ARRAY_SHAPE", "nested arrays are not lowered", call.span)
            element = self.annotation_type(annotation.element)
            values = tuple(
                self.coerce_numeric(self.expression(value, element), element, value.span)
                for value in call.arguments
            )
            array_type = self.checked(lambda: ir.ArrayType(element, (len(values),)), call.span)
            return self.checked(
                lambda: ir.ArrayLiteral(array_type, values, self.adapter.span(call.span)), call.span,
            )
        if type(annotation) is ast.IntervalAnnotation:
            if type(annotation.element) not in (ast.RealAnnotation, ast.QuantityAnnotation):
                self.fail("UNSUPPORTED_ANNOTATION", "interval elements must be Real or Quantity", annotation.span)
            call = self.ungroup(declaration.value)
            if type(call) is not ast.CallExpr or call.callee.name != "interval":
                self.fail("INTERVAL_INTRINSIC_REQUIRED", "Interval annotations require interval(...)", declaration.value.span)
            if len(call.arguments) != 2:
                self.fail("INTERVAL_ARITY", "interval requires exactly two endpoints", call.span)
            element = self.annotation_type(annotation.element)
            lower, upper = tuple(
                self.coerce_numeric(self.expression(value, element), element, value.span)
                for value in call.arguments
            )
            return self.checked(
                lambda: ir.IntervalLiteral(lower, upper, self.adapter.span(call.span)), call.span,
            )
        self.fail(
            "UNSUPPORTED_ANNOTATION", "only Real, Bool, Quantity, flat Array, and Interval annotations are lowered",
            annotation.span,
        )
        raise AssertionError("unreachable")

    def annotation_type(self, annotation: ast.Annotation) -> ValueType:
        if type(annotation) is ast.RealAnnotation:
            return ir.ScalarType()
        if type(annotation) is ast.BoolAnnotation:
            return ir.BoolType()
        if type(annotation) is ast.QuantityAnnotation:
            return parse_unit(annotation.unit, annotation.unit_span, self.digest)
        self.fail("VALUE_ANNOTATION_REQUIRED", "a Real, Bool, or Quantity annotation is required", annotation.span)
        raise AssertionError("unreachable")

    @staticmethod
    def ungroup(expression: ast.Expr) -> ast.Expr:
        while type(expression) is ast.GroupExpr:
            expression = expression.expression
        return expression

    def expression(self, expression: ast.Expr, expected: ValueType | None = None) -> ir.Expr:
        if type(expression) in (ast.IntegerLiteral, ast.RationalLiteral):
            value = (
                Fraction(expression.value)
                if type(expression) is ast.IntegerLiteral
                else Fraction(expression.numerator, expression.denominator)
            )
            span = self.adapter.span(expression.span)
            if type(expected) is ir.QuantityType:
                return ir.QuantityLiteral(expected, value, span)
            return ir.ScalarLiteral(value, span)
        if type(expression) is ast.BooleanLiteral:
            return ir.BooleanLiteral(expression.value, self.adapter.span(expression.span))
        if type(expression) is ast.NameExpr:
            if expression.name in self.environment:
                return self.environment[expression.name]
            index = self.declarations.get(expression.name)
            if index is not None:
                target = self.module.declarations[index]
                if target.name == self.current:
                    self.fail("RECURSIVE_BINDING", "self-reference is not sequential immutable binding", expression.span)
                self.fail("FORWARD_REFERENCE", f"declaration {expression.name!r} is not yet bound", expression.span)
            self.fail("UNKNOWN_DECLARATION", f"unknown declaration {expression.name!r}", expression.span)
        if type(expression) is ast.GroupExpr:
            return self.expression(expression.expression, expected)
        if type(expression) is ast.UnaryExpr:
            if expression.operator not in "+-":
                self.fail("UNSUPPORTED_OPERATOR", "only unary '+' and '-' are lowered", expression.span)
            operand = self.expression(expression.operand, expected)
            denotation = self.numeric_denotation(operand, expression.span)
            value = denotation[1] if expression.operator == "+" else -denotation[1]
            return self.literal(denotation[0], value, expression.span)
        if type(expression) is ast.BinaryExpr:
            return self.binary(expression, expected)
        if type(expression) is ast.IfExpr:
            return self.conditional(expression, expected)
        if type(expression) is ast.CallExpr:
            self.fail(
                "UNSUPPORTED_CALL", f"call {expression.callee.name!r} has no lowering semantics in this context",
                expression.span,
            )
        self.fail(
            "UNSUPPORTED_EXPRESSION", f"{type(expression).__name__} is outside the pure value fragment",
            expression.span,
        )
        raise AssertionError("unreachable")

    def conditional(self, expression: ast.IfExpr, expected: ValueType | None) -> ir.Expr:
        condition = self.expression(expression.condition, ir.BoolType())
        if type(condition.type) is not ir.BoolType:
            self.fail("CONDITION_TYPE", "conditional test must be Bool", expression.condition.span)
        branch_type = expected if type(expected) in (ir.ScalarType, ir.QuantityType) else None
        then_branch = self.expression(expression.then_expression, branch_type)
        else_branch = self.expression(expression.else_expression, branch_type)
        if branch_type is None:
            if type(then_branch.type) is ir.QuantityType and type(else_branch.type) is ir.ScalarType:
                else_branch = self.expression(expression.else_expression, then_branch.type)
            elif type(else_branch.type) is ir.QuantityType and type(then_branch.type) is ir.ScalarType:
                then_branch = self.expression(expression.then_expression, else_branch.type)
        return self.checked(lambda: ir.ConditionalExpr(
            condition, then_branch, else_branch, self.adapter.span(expression.span),
        ), expression.span)

    def binary(self, expression: ast.BinaryExpr, expected: ValueType | None) -> ir.Expr:
        operator = expression.operator
        comparisons = {
            "==": ir.ComparisonOperator.EQ, "!=": ir.ComparisonOperator.NE,
            "<": ir.ComparisonOperator.LT, "<=": ir.ComparisonOperator.LE,
            ">": ir.ComparisonOperator.GT, ">=": ir.ComparisonOperator.GE,
        }
        if operator in comparisons:
            left = self.expression(expression.left)
            right = self.expression(expression.right)
            if type(left.type) is ir.QuantityType and type(right.type) is ir.ScalarType:
                right = self.expression(expression.right, left.type)
            elif type(right.type) is ir.QuantityType and type(left.type) is ir.ScalarType:
                left = self.expression(expression.left, right.type)
            return self.checked(lambda: ir.ComparisonExpr(
                comparisons[operator], left, right, self.adapter.span(expression.span),
            ), expression.span)
        if operator not in {"+", "-", "*", "/", "^"}:
            self.fail("UNSUPPORTED_OPERATOR", f"operator {operator!r} is not lowered", expression.span)
        expected = expected if type(expected) in (ir.ScalarType, ir.QuantityType) else None
        if operator == "^":
            base = self.expression(expression.left)
            exponent = self.integer_exponent(expression.right)
            return self.power(base, exponent, expression.span)
        if operator in {"+", "-"}:
            left = self.expression(expression.left, expected)
            right = self.expression(expression.right, expected)
            if expected is None:
                if type(left.type) is ir.QuantityType and type(right.type) is ir.ScalarType:
                    right = self.expression(expression.right, left.type)
                elif type(right.type) is ir.QuantityType and type(left.type) is ir.ScalarType:
                    left = self.expression(expression.left, right.type)
            if type(left.type) is type(right.type) and type(left.type) in (ir.ScalarType, ir.QuantityType):
                return self.checked(lambda: ir.BinaryExpr(
                    ir.BinaryOperator.ADD if operator == "+" else ir.BinaryOperator.SUB,
                    left, right, self.adapter.span(expression.span),
                ), expression.span)
            self.fail("BINARY_TYPE", "addition and subtraction require two scalars or compatible quantities", expression.span)
        left = self.expression(expression.left)
        right = self.expression(expression.right)
        if operator == "*" and type(left.type) is type(right.type):
            return self.checked(lambda: ir.BinaryExpr(
                ir.BinaryOperator.MUL, left, right, self.adapter.span(expression.span),
            ), expression.span)
        # Mixed products and every division lack a corresponding typed-IR node.
        # Fold from exact reference denotations instead of inventing a node.
        left_denotation = self.numeric_denotation(left, expression.left.span)
        right_denotation = self.numeric_denotation(right, expression.right.span)
        if operator == "/" and right_denotation[1] == 0:
            self.fail("DIVISION_BY_ZERO", "exact denominator is zero", expression.right.span)
        if operator == "*":
            result_type = self.infer_measure("mul", left_denotation[0], right_denotation[0], expression.span)
            value = left_denotation[1] * right_denotation[1]
        else:
            result_type = self.infer_measure("div", left_denotation[0], right_denotation[0], expression.span)
            value = left_denotation[1] / right_denotation[1]
        return self.literal(result_type, value, expression.span)

    def integer_exponent(self, expression: ast.Expr) -> int:
        expression = self.ungroup(expression)
        sign = 1
        while type(expression) is ast.UnaryExpr and expression.operator in "+-":
            if expression.operator == "-":
                sign = -sign
            expression = self.ungroup(expression.operand)
        if type(expression) is not ast.IntegerLiteral:
            self.fail("INVALID_POWER_EXPONENT", "power requires a syntactic exact integer exponent", expression.span)
        exponent = sign * expression.value
        if abs(exponent) > MAX_POWER:
            self.fail("POWER_LIMIT", f"absolute power must be at most {MAX_POWER}", expression.span)
        return exponent

    def power(self, base: ir.Expr, exponent: int, span: ast.Span) -> ir.Expr:
        denotation = self.numeric_denotation(base, span)
        if exponent < 0 and denotation[1] == 0:
            self.fail("DIVISION_BY_ZERO", "zero cannot be raised to a negative power", span)
        if exponent == 0:
            return ir.ScalarLiteral(Fraction(1), self.adapter.span(span))
        if denotation[0] is None:
            return ir.ScalarLiteral(denotation[1]**exponent, self.adapter.span(span))
        dimension = tuple(component * exponent for component in denotation[0].dimension)
        measure = self.checked(
            lambda: ir.MeasureType(ir.AffineKind.DIFFERENCE, dimension), span,
        )
        return self.literal(measure, denotation[1]**exponent, span)

    def numeric_denotation(self, expression: ir.Expr, span: ast.Span) -> tuple[ir.MeasureType | None, Fraction]:
        checked = self.checked(lambda: ir.check(expression), span)
        if not checked.effects.is_pure or checked.denotation is None:
            self.fail("EFFECTFUL_EXPRESSION", "only pure exact denotations are folded", span)
        denotation = checked.denotation
        if denotation.sort == "rational":
            return None, denotation.value
        if denotation.sort == "quantity" and type(denotation.value) is ir.ReferenceQuantity:
            return denotation.value.measure_type, denotation.value.value
        self.fail("NUMERIC_EXPRESSION_REQUIRED", "arithmetic requires scalar or quantity values", span)
        raise AssertionError("unreachable")

    def infer_measure(
        self, operation: str, left: ir.MeasureType | None, right: ir.MeasureType | None,
        span: ast.Span,
    ) -> ir.MeasureType | None:
        if left is None and right is None:
            return None
        left_wire = left.wire() if left is not None else ir.MeasureType(ir.AffineKind.DIFFERENCE, _ZERO).wire()
        right_wire = right.wire() if right is not None else ir.MeasureType(ir.AffineKind.DIFFERENCE, _ZERO).wire()
        result = self.checked(lambda: measures.infer(operation, left_wire, right_wire), span)
        return self.checked(lambda: ir.MeasureType(
            ir.AffineKind(result["kind"]), tuple(result["dimension"]), result.get("origin"),
        ), span)

    def literal(
        self, measure: ir.MeasureType | None, reference_value: Fraction, span: ast.Span,
    ) -> ir.Expr:
        source_span = self.adapter.span(span)
        if measure is None:
            return ir.ScalarLiteral(reference_value, source_span)
        quantity_type = ir.QuantityType(ir.Unit.reference(measure))
        return ir.QuantityLiteral(quantity_type, reference_value, source_span)

    def coerce_value(self, value: ir.Expr, expected: ValueType, span: ast.Span) -> ir.Expr:
        if type(expected) is ir.BoolType:
            if type(value.type) is not ir.BoolType:
                self.fail("TYPE_MISMATCH", "declared Bool does not match non-Boolean expression", span)
            return value
        return self.coerce_numeric(value, expected, span)

    def coerce_numeric(self, value: ir.Expr, expected: NumericType, span: ast.Span) -> ir.Expr:
        if type(expected) is ir.ScalarType:
            if type(value.type) is not ir.ScalarType:
                self.fail("TYPE_MISMATCH", "declared Real does not match non-Real expression", span)
            return value
        if type(value.type) is not ir.QuantityType:
            self.fail("TYPE_MISMATCH", "declared Quantity does not match non-quantity expression", span)
        if value.type.semantic_key != expected.semantic_key:
            self.fail(
                "TYPE_MISMATCH", "quantity dimension or nominal context does not match its annotation", span,
            )
        measure, reference = self.numeric_denotation(value, span)
        if measure is None:
            self.fail("TYPE_MISMATCH", "quantity expression has no reference denotation", span)
        reading = reference / expected.unit.scale
        return ir.QuantityLiteral(expected, reading, self.adapter.span(span))


def lower_module(module: ast.Module) -> LoweredModule:
    """Lower one parsed module, rejecting everything outside the bounded fragment."""

    return _Lowerer(module).run()


__all__ = [
    "LOWERING_FORMAT", "MAX_POWER", "LoweredBinding", "LoweredModule", "LoweringError",
    "SourceAdapter", "SourceMapEntry", "ValueType", "lower_module", "parse_unit",
]
