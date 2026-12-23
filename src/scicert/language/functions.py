"""Typed, effect-checked functions with unevaluated call and iteration descriptors.

This layer adds nonrecursive functions to the Real/Bool/difference-Quantity
source fragment without adding variables or execution to ``typed_ir``.  Function
bodies are checked symbolically over lexical parameters and local lets.  A
module-level call or fixed-count iteration is a checked descriptor whose closed
arguments or initial value are lowered by :mod:`scicert.language.lowering`; it
has no value denotation and is never executed during lowering.  Consequently,
descriptor results cannot feed later closed arithmetic in this bounded slice.

Unit charts and arithmetic dimensions come from the existing lowering parser
and ``scicert.core.measures``.  No second unit calculus, interpreter, compiler,
or compilation claim is introduced here.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, ClassVar, TypeAlias

from scicert.core.errors import VerificationError
from scicert.language import syntax as ast
from scicert.language import typed_ir as ir
from scicert.language.lowering import (
    LOWERING_FORMAT,
    LoweredBinding,
    LoweringError,
    ValueType,
    SourceAdapter,
    SourceMapEntry,
    _Lowerer,
)


FUNCTIONS_FORMAT = "scicert-language-functions/0.1"


def _type_export(value: ValueType) -> dict[str, object]:
    if type(value) is ir.ScalarType:
        return {"kind": "rational"}
    if type(value) is ir.BoolType:
        return {"kind": "boolean"}
    result: dict[str, object] = {"kind": "quantity", "unit": value.unit.export()}
    for name, identity in zip(("frame", "coordinate", "time"), value.context, strict=True):
        result[name] = None if identity is None else identity.name
    return result


@dataclass(frozen=True, slots=True)
class FunctionSignature:
    parameters: tuple[ValueType, ...]
    result: ValueType

    def export(self) -> dict[str, object]:
        return {
            "parameters": [_type_export(value) for value in self.parameters],
            "result": _type_export(self.result),
        }


@dataclass(frozen=True, slots=True)
class CheckedParameter:
    name: str
    name_span: ast.Span
    declaration_span: ast.Span
    type: ValueType

    def export(self) -> dict[str, object]:
        return {
            "name": self.name,
            "type": _type_export(self.type),
            "name_span": self.name_span.to_dict(),
            "declaration_span": self.declaration_span.to_dict(),
        }


@dataclass(frozen=True, slots=True)
class CheckedLocal:
    name: str
    name_span: ast.Span
    declaration_span: ast.Span
    type: ValueType
    ast_kind: str

    def export(self) -> dict[str, object]:
        return {
            "name": self.name,
            "type": _type_export(self.type),
            "ast_kind": self.ast_kind,
            "name_span": self.name_span.to_dict(),
            "declaration_span": self.declaration_span.to_dict(),
        }


@dataclass(frozen=True, slots=True)
class CheckedFunction:
    name: str
    name_span: ast.Span
    declaration_span: ast.Span
    parameters: tuple[CheckedParameter, ...]
    locals: tuple[CheckedLocal, ...]
    body: ast.FunctionBody
    result_ast: ast.Expr
    result_type: ValueType
    signature: FunctionSignature
    source_map: tuple[SourceMapEntry, ...]

    def export(self) -> dict[str, object]:
        return {
            "name": self.name,
            "signature": self.signature.export(),
            "parameters": [parameter.export() for parameter in self.parameters],
            "locals": [local.export() for local in self.locals],
            "result": {
                "ast_kind": type(self.result_ast).__name__,
                "type": _type_export(self.result_type),
                "span": self.result_ast.span.to_dict(),
            },
            "effects": [],
            "source_map": [entry.export() for entry in self.source_map],
            "execution_performed": False,
            "compilation_performed": False,
        }


@dataclass(frozen=True, slots=True)
class CheckedCall:
    """A typed pure call descriptor, not an IR value or an execution result."""

    function: str
    arguments: tuple[ir.Expr, ...]
    parameter_types: tuple[ValueType, ...]
    result_type: ValueType
    ast_span: ast.Span
    span: ir.SourceSpan
    kind: ClassVar[str] = "checked-call"

    @property
    def effects(self) -> ir.EffectRow:
        return ir.PURE

    def export(self) -> dict[str, object]:
        return {
            "expression": self.kind,
            "function": self.function,
            "arguments": [ir.export(value) for value in self.arguments],
            "parameter_types": [_type_export(value) for value in self.parameter_types],
            "type": _type_export(self.result_type),
            "effects": [],
            "ast_span": self.ast_span.to_dict(),
            "span": self.span.export(),
            "denotation": None,
            "exact_denotation_available": False,
            "execution_performed": False,
            "compilation_performed": False,
            "empirical_validity_established": False,
            "qualification_established": False,
        }


@dataclass(frozen=True, slots=True)
class FunctionCallBinding:
    name: str
    declaration_span: ast.Span
    name_span: ast.Span
    declared_type: ValueType
    call: CheckedCall

    def export(self) -> dict[str, object]:
        return {
            "name": self.name,
            "declaration_span": self.declaration_span.to_dict(),
            "name_span": self.name_span.to_dict(),
            "expression": self.call.export(),
        }


@dataclass(frozen=True, slots=True)
class CheckedIteration:
    """A checked fixed-count iteration descriptor, not an IR expression."""

    function: str
    count: int
    initial: ir.Expr
    value_type: ValueType
    function_span: ast.Span
    count_span: ast.Span | None
    initial_span: ast.Span
    ast_span: ast.Span
    span: ir.SourceSpan
    descriptor_origin: str = "programmatic-checked-iteration"
    kind: ClassVar[str] = "checked-iteration"

    def export(self) -> dict[str, object]:
        return {
            "expression": self.kind,
            "descriptor_origin": self.descriptor_origin,
            "function": self.function,
            "count": self.count,
            "initial": ir.export(self.initial),
            "type": _type_export(self.value_type),
            "function_span": self.function_span.to_dict(),
            "count_span": None if self.count_span is None else self.count_span.to_dict(),
            "initial_span": self.initial_span.to_dict(),
            "ast_span": self.ast_span.to_dict(),
            "span": self.span.export(),
            "denotation": None,
            "exact_denotation_available": False,
            "execution_performed": False,
            "compilation_performed": False,
            "verified_compilation_established": False,
            "general_semantic_preservation_established": False,
        }


@dataclass(frozen=True, slots=True)
class IterationBinding:
    name: str
    declaration_span: ast.Span
    name_span: ast.Span
    declared_type: ValueType
    iteration: CheckedIteration

    def export(self) -> dict[str, object]:
        return {
            "name": self.name,
            "declaration_span": self.declaration_span.to_dict(),
            "name_span": self.name_span.to_dict(),
            "expression": self.iteration.export(),
        }


ModuleBinding: TypeAlias = LoweredBinding | FunctionCallBinding | IterationBinding


@dataclass(frozen=True, slots=True)
class CheckedFunctionModule:
    language_version: str
    module_path: tuple[str, ...]
    module_version: str
    source: ast.SourceIdentity
    ast_module: ast.Module
    functions: tuple[CheckedFunction, ...]
    bindings: tuple[ModuleBinding, ...]
    source_map: tuple[SourceMapEntry, ...]

    def export(self) -> dict[str, object]:
        return {
            "format": FUNCTIONS_FORMAT,
            "lowering_format": LOWERING_FORMAT,
            "language_version": self.language_version,
            "module": {"path": list(self.module_path), "version": self.module_version},
            "source": {
                "text": self.source.text,
                "raw_utf8_hex": self.source.raw.hex(),
                "byte_length": self.source.byte_length,
                "sha256": self.source.sha256,
            },
            "functions": [function.export() for function in self.functions],
            "bindings": [binding.export() for binding in self.bindings],
            "source_map": [entry.export() for entry in self.source_map],
            "call_semantics": "typed-unevaluated-descriptor",
            "binding_semantics": "sequential-immutable-substitution-for-closed-values",
            "execution_performed": False,
            "compilation_performed": False,
            "empirical_validity_established": False,
            "qualification_established": False,
        }


def _is_pure(effects: tuple[ast.Effect, ...]) -> bool:
    return len(effects) == 1 and effects[0].name == "pure"


def _walk(expression: ast.Expr):
    """Yield an expression and its direct AST descendants without interpreting it."""

    yield expression
    if type(expression) is ast.GroupExpr:
        children = (expression.expression,)
    elif type(expression) is ast.UnaryExpr:
        children = (expression.operand,)
    elif type(expression) is ast.BinaryExpr:
        children = (expression.left, expression.right)
    elif type(expression) in (ast.CallExpr, ast.QualifiedCallExpr):
        children = expression.arguments
    elif type(expression) is ast.IterateExpr:
        children = (expression.function, expression.initial)
    elif type(expression) is ast.IfExpr:
        children = (expression.condition, expression.then_expression, expression.else_expression)
    else:
        children = ()
    for child in children:
        yield from _walk(child)


def _contains_call(expression: ast.Expr) -> bool:
    return any(
        type(node) in (ast.CallExpr, ast.QualifiedCallExpr, ast.IterateExpr)
        for node in _walk(expression)
    )


def _references_any(expression: ast.Expr, names: frozenset[str]) -> ast.NameExpr | None:
    return next(
        (node for node in _walk(expression) if type(node) is ast.NameExpr and node.name in names),
        None,
    )


QualifiedFunctionResolver: TypeAlias = Callable[[ast.QualifiedReference], CheckedFunction]


class _BodyChecker:
    """Symbolically check one function body without constructing fake values."""

    def __init__(
        self,
        owner: _Lowerer,
        declaration: ast.FunctionDeclaration,
        functions: dict[str, CheckedFunction],
        declarations: dict[str, int],
        source_map: list[SourceMapEntry],
        qualified_functions: QualifiedFunctionResolver | None,
    ):
        self.owner = owner
        self.declaration = declaration
        self.functions = functions
        self.declarations = declarations
        self.source_map = source_map
        self.qualified_functions = qualified_functions
        self.environment: dict[str, ValueType] = {}
        self.current_local = ""

    def fail(self, code: str, message: str, span: ast.Span) -> None:
        self.owner.fail(code, message, span)

    def map(self, kind: str, ir_kind: str, span: ast.Span) -> None:
        self.source_map.append(SourceMapEntry(
            f"{self.declaration.name}.{kind}", type(self.declaration).__name__, ir_kind,
            span, self.owner.adapter.span(span),
        ))

    def map_node(self, kind: str, node: ast.Expr, ir_kind: str) -> None:
        self.source_map.append(SourceMapEntry(
            f"{self.declaration.name}.{kind}", type(node).__name__, ir_kind,
            node.span, self.owner.adapter.span(node.span),
        ))

    def expression(self, expression: ast.Expr, expected: ValueType | None = None) -> ValueType:
        if type(expression) in (ast.IntegerLiteral, ast.RationalLiteral):
            numeric = expected if type(expected) in (ir.ScalarType, ir.QuantityType) else None
            return numeric if numeric is not None else ir.ScalarType()
        if type(expression) is ast.BooleanLiteral:
            return ir.BoolType()
        if type(expression) is ast.NameExpr:
            if expression.name in self.environment:
                return self.environment[expression.name]
            if expression.name == self.current_local:
                self.fail("RECURSIVE_BINDING", "a local let cannot reference itself", expression.span)
            if expression.name in self.functions:
                self.fail("FUNCTION_VALUE_UNSUPPORTED", "functions must be called with explicit arguments", expression.span)
            if expression.name in self.declarations:
                self.fail(
                    "GLOBAL_CAPTURE_UNSUPPORTED",
                    "function bodies may reference only lexical parameters, local lets, and earlier function calls",
                    expression.span,
                )
            self.fail("UNKNOWN_LOCAL", f"unknown lexical name {expression.name!r}", expression.span)
        if type(expression) is ast.GroupExpr:
            return self.expression(expression.expression, expected)
        if type(expression) is ast.UnaryExpr:
            if expression.operator not in "+-":
                self.fail("UNSUPPORTED_OPERATOR", "only unary '+' and '-' are lowered", expression.span)
            numeric = expected if type(expected) in (ir.ScalarType, ir.QuantityType) else None
            result = self.expression(expression.operand, numeric)
            if type(result) not in (ir.ScalarType, ir.QuantityType):
                self.fail("NUMERIC_EXPRESSION_REQUIRED", "unary arithmetic requires numeric operands", expression.span)
            return result
        if type(expression) is ast.BinaryExpr:
            return self.binary(expression, expected)
        if type(expression) is ast.IfExpr:
            return self.conditional(expression, expected)
        if type(expression) is ast.CallExpr:
            result = self.call(expression)
            self.map_node("call", expression, "checked-call")
            return result
        if type(expression) is ast.QualifiedCallExpr:
            result = self.qualified_call(expression)
            self.map_node("qualified_call", expression, "checked-qualified-call")
            return result
        if type(expression) is ast.IterateExpr:
            if expression.function.name == self.declaration.name:
                self.fail(
                    "RECURSIVE_FUNCTION", "direct recursion through iteration is not admitted",
                    expression.function.span,
                )
            self.fail(
                "UNSUPPORTED_EXPRESSION", "iteration is admitted only as a whole module-level value",
                expression.span,
            )
        self.fail(
            "UNSUPPORTED_EXPRESSION", f"{type(expression).__name__} is outside the pure function fragment",
            expression.span,
        )
        raise AssertionError("unreachable")

    def conditional(self, expression: ast.IfExpr, expected: ValueType | None) -> ValueType:
        condition = self.expression(expression.condition, ir.BoolType())
        if type(condition) is not ir.BoolType:
            self.fail("CONDITION_TYPE", "conditional test must be Bool", expression.condition.span)
        branch_type = expected if type(expected) in (ir.ScalarType, ir.QuantityType) else None
        then_type = self.expression(expression.then_expression, branch_type)
        else_type = self.expression(expression.else_expression, branch_type)
        if branch_type is None:
            if type(then_type) is ir.QuantityType and type(else_type) is ir.ScalarType:
                else_type = self.expression(expression.else_expression, then_type)
            elif type(else_type) is ir.QuantityType and type(then_type) is ir.ScalarType:
                then_type = self.expression(expression.then_expression, else_type)
        self.require_compatible(then_type, else_type, expression.span)
        if type(then_type) not in (ir.ScalarType, ir.QuantityType):
            self.fail("CONDITIONAL_TYPE", "conditional branches must be numeric", expression.span)
        return then_type

    def call(self, expression: ast.CallExpr) -> ValueType:
        name = expression.callee.name
        if name == self.declaration.name:
            self.fail("RECURSIVE_FUNCTION", "direct recursion is not admitted", expression.callee.span)
        function = self.functions.get(name)
        if function is None:
            if name in self.declarations:
                self.fail("FORWARD_REFERENCE", f"function {name!r} is not yet defined", expression.callee.span)
            self.fail("UNSUPPORTED_CALL", f"call {name!r} is not an earlier checked function", expression.callee.span)
        signature = function.signature
        if len(expression.arguments) != len(signature.parameters):
            self.fail(
                "FUNCTION_ARITY",
                f"{name!r} expects {len(signature.parameters)} arguments, got {len(expression.arguments)}",
                expression.span,
            )
        for argument, parameter in zip(expression.arguments, signature.parameters, strict=True):
            actual = self.expression(argument, parameter)
            self.require_compatible(actual, parameter, argument.span)
        return signature.result

    def qualified_call(self, expression: ast.QualifiedCallExpr) -> ValueType:
        reference = expression.callee
        if self.qualified_functions is None:
            self.fail(
                "QUALIFIED_RESOLUTION_REQUIRED",
                "qualified source calls require an exact resolved-module environment",
                reference.span,
            )
        function = self.qualified_functions(reference)
        if type(function) is not CheckedFunction:
            self.fail("QUALIFIED_FUNCTION_REQUIRED", "resolver did not return a checked function", reference.span)
        signature = function.signature
        if len(expression.arguments) != len(signature.parameters):
            self.fail(
                "FUNCTION_ARITY",
                f"{reference.qualified_name!r} expects {len(signature.parameters)} arguments, "
                f"got {len(expression.arguments)}",
                expression.span,
            )
        for argument, parameter in zip(expression.arguments, signature.parameters, strict=True):
            actual = self.expression(argument, parameter)
            self.require_compatible(actual, parameter, argument.span)
        return signature.result

    def binary(self, expression: ast.BinaryExpr, expected: ValueType | None) -> ValueType:
        operator = expression.operator
        if operator in {"==", "!=", "<", "<=", ">", ">="}:
            left = self.expression(expression.left)
            right = self.expression(expression.right)
            if type(left) is ir.QuantityType and type(right) is ir.ScalarType:
                right = self.expression(expression.right, left)
            elif type(right) is ir.QuantityType and type(left) is ir.ScalarType:
                left = self.expression(expression.left, right)
            self.require_compatible(left, right, expression.span)
            if type(left) not in (ir.ScalarType, ir.QuantityType):
                self.fail("COMPARISON_TYPE", "comparisons require numeric operands", expression.span)
            return ir.BoolType()
        if operator not in {"+", "-", "*", "/", "^"}:
            self.fail("UNSUPPORTED_OPERATOR", f"operator {operator!r} is not lowered", expression.span)
        expected = expected if type(expected) in (ir.ScalarType, ir.QuantityType) else None
        if operator == "^":
            base = self.expression(expression.left)
            exponent = self.owner.integer_exponent(expression.right)
            if type(base) not in (ir.ScalarType, ir.QuantityType):
                self.fail("NUMERIC_EXPRESSION_REQUIRED", "power requires a numeric base", expression.left.span)
            if exponent == 0 or type(base) is ir.ScalarType:
                return ir.ScalarType()
            dimension = tuple(component * exponent for component in base.unit.dimension)
            measure = self.checked(
                lambda: ir.MeasureType(ir.AffineKind.DIFFERENCE, dimension), expression.span,
            )
            return ir.QuantityType(ir.Unit.reference(measure))
        if operator in {"+", "-"}:
            left = self.expression(expression.left, expected)
            right = self.expression(expression.right, expected)
            if expected is None:
                if type(left) is ir.QuantityType and type(right) is ir.ScalarType:
                    right = self.expression(expression.right, left)
                elif type(right) is ir.QuantityType and type(left) is ir.ScalarType:
                    left = self.expression(expression.left, right)
            if type(left) is ir.ScalarType and type(right) is ir.ScalarType:
                return ir.ScalarType()
            if type(left) is ir.QuantityType and type(right) is ir.QuantityType:
                self.require_compatible(left, right, expression.span)
                measure = self.owner.infer_measure(
                    "add" if operator == "+" else "sub",
                    left.unit.measure_type, right.unit.measure_type, expression.span,
                )
                return self.from_measure(measure)
            self.fail("BINARY_TYPE", "addition and subtraction require two scalars or compatible quantities", expression.span)
        left = self.expression(expression.left)
        right = self.expression(expression.right)
        if type(left) not in (ir.ScalarType, ir.QuantityType) or type(right) not in (ir.ScalarType, ir.QuantityType):
            self.fail("BINARY_TYPE", "multiplication and division require numeric operands", expression.span)
        left_measure = None if type(left) is ir.ScalarType else left.unit.measure_type
        right_measure = None if type(right) is ir.ScalarType else right.unit.measure_type
        measure = self.owner.infer_measure(
            "mul" if operator == "*" else "div", left_measure, right_measure, expression.span,
        )
        return self.from_measure(measure)

    def checked(self, action, span: ast.Span):
        try:
            return action()
        except VerificationError as error:
            self.fail(error.code, error.message, span)

    @staticmethod
    def from_measure(measure: ir.MeasureType | None) -> ValueType:
        if measure is None:
            return ir.ScalarType()
        return ir.QuantityType(ir.Unit.reference(measure))

    def require_compatible(self, actual: ValueType, expected: ValueType, span: ast.Span) -> None:
        if type(actual) is not type(expected):
            self.fail("TYPE_MISMATCH", "scalar and quantity types are not interchangeable", span)
        if type(actual) is ir.QuantityType and actual.semantic_key != expected.semantic_key:
            self.fail(
                "UNIT_MISMATCH", "quantity dimension or nominal context does not match the required unit", span,
            )

    def run(self) -> CheckedFunction:
        declaration = self.declaration
        if not _is_pure(declaration.effects):
            self.fail(
                "UNSUPPORTED_EFFECT", "functions require the explicit singleton pure effect",
                declaration.effects[0].span if declaration.effects else declaration.span,
            )
        if type(declaration.return_annotation) not in (ast.RealAnnotation, ast.BoolAnnotation, ast.QuantityAnnotation):
            self.fail("UNSUPPORTED_ANNOTATION", "function results must be Real, Bool, or difference Quantity", declaration.return_annotation.span)
        start = len(self.source_map)
        self.map("declaration", "checked-function", declaration.span)
        parameters: list[CheckedParameter] = []
        for parameter in declaration.parameters:
            if type(parameter.annotation) not in (ast.RealAnnotation, ast.BoolAnnotation, ast.QuantityAnnotation):
                self.fail("UNSUPPORTED_ANNOTATION", "function parameters must be Real, Bool, or difference Quantity", parameter.annotation.span)
            parameter_type = self.owner.annotation_type(parameter.annotation)
            self.environment[parameter.name] = parameter_type
            parameters.append(CheckedParameter(
                parameter.name, parameter.name_span, parameter.span, parameter_type,
            ))
            self.map_node(f"parameter.{parameter.name}", ast.NameExpr(parameter.name, parameter.name_span), "parameter")
        locals: list[CheckedLocal] = []
        for local in declaration.body.statements:
            if not _is_pure(local.effects):
                self.fail(
                    "UNSUPPORTED_EFFECT", "local lets require the explicit singleton pure effect",
                    local.effects[0].span if local.effects else local.span,
                )
            if type(local.annotation) not in (ast.RealAnnotation, ast.BoolAnnotation, ast.QuantityAnnotation):
                self.fail("UNSUPPORTED_ANNOTATION", "local lets must be Real, Bool, or difference Quantity", local.annotation.span)
            expected = self.owner.annotation_type(local.annotation)
            self.current_local = local.name
            actual = self.expression(local.value, expected)
            self.require_compatible(actual, expected, local.value.span)
            self.current_local = ""
            self.environment[local.name] = expected
            locals.append(CheckedLocal(
                local.name, local.name_span, local.span, expected, type(local.value).__name__,
            ))
            self.map_node(f"local.{local.name}", local.value, "local-let")
        expected_result = self.owner.annotation_type(declaration.return_annotation)
        actual_result = self.expression(declaration.body.result, expected_result)
        self.require_compatible(actual_result, expected_result, declaration.body.result.span)
        self.map_node("return", declaration.body.result, "return")
        signature = FunctionSignature(
            tuple(parameter.type for parameter in parameters), expected_result,
        )
        return CheckedFunction(
            declaration.name, declaration.name_span, declaration.span,
            tuple(parameters), tuple(locals), declaration.body, declaration.body.result,
            expected_result, signature, tuple(self.source_map[start:]),
        )


def _lower_iteration(
    owner: _Lowerer,
    declaration: ast.LetDeclaration,
    expression: ast.IterateExpr,
    functions: dict[str, CheckedFunction],
) -> CheckedIteration:
    """Check one source iterate descriptor without executing it."""

    name = expression.function.name
    function = functions.get(name)
    if function is None:
        target = owner.declarations.get(name)
        if target is not None and type(owner.module.declarations[target]) is ast.FunctionDeclaration:
            owner.fail(
                "FORWARD_REFERENCE", f"function {name!r} is not yet defined",
                expression.function.span,
            )
        owner.fail(
            "ITERATION_FUNCTION", "iteration requires an earlier checked function",
            expression.function.span,
        )
    signature = function.signature
    if len(signature.parameters) != 1:
        owner.fail(
            "ITERATION_SIGNATURE", "iteration functions must take exactly one argument",
            expression.function.span,
        )
    parameter = signature.parameters[0]
    result = signature.result
    compatible = type(parameter) is type(result)
    if compatible and type(parameter) is ir.QuantityType:
        compatible = parameter.semantic_key == result.semantic_key
    if not compatible:
        owner.fail(
            "ITERATION_SIGNATURE", "iteration function argument and result types must agree",
            expression.function.span,
        )
    initial = owner.environment.get(expression.initial.name)
    if initial is None:
        target = owner.declarations.get(expression.initial.name)
        if target is not None and type(owner.module.declarations[target]) is ast.LetDeclaration:
            owner.fail(
                "FORWARD_REFERENCE",
                f"initial declaration {expression.initial.name!r} is not yet bound",
                expression.initial.span,
            )
        owner.fail(
            "ITERATION_INITIAL", "iteration initial value must be an earlier closed let",
            expression.initial.span,
        )
    if (
        type(initial.type) is ir.QuantityType and type(parameter) is ir.QuantityType
        and initial.type.semantic_key != parameter.semantic_key
    ):
        owner.fail(
            "UNIT_MISMATCH", "initial value unit does not match the iteration function",
            expression.initial.span,
        )
    initial = owner.coerce_value(initial, parameter, expression.initial.span)
    if type(declaration.annotation) not in (
        ast.RealAnnotation, ast.BoolAnnotation, ast.QuantityAnnotation,
    ):
        owner.fail(
            "UNSUPPORTED_ANNOTATION",
            "iteration results must be Real, Bool, or difference Quantity",
            declaration.annotation.span,
        )
    expected = owner.annotation_type(declaration.annotation)
    if type(result) is not type(expected):
        owner.fail(
            "TYPE_MISMATCH", "iteration result does not match its scalar/quantity annotation",
            declaration.value.span,
        )
    if type(result) is ir.QuantityType and result.semantic_key != expected.semantic_key:
        owner.fail(
            "UNIT_MISMATCH", "iteration result unit does not match its annotation",
            declaration.value.span,
        )
    return CheckedIteration(
        function.name, expression.count.value, initial, expected,
        expression.function.span, expression.count.span, expression.initial.span,
        expression.span, owner.adapter.span(expression.span), "source-iterate",
    )


def lower_functions(
    module: ast.Module, *,
    qualified_functions: QualifiedFunctionResolver | None = None,
) -> CheckedFunctionModule:
    """Check pure functions, typed calls, and bounded iteration descriptors.

    Qualified source calls are checked only through an exact resolver supplied by
    the resolved-module layer.  Only a whole module-level Real/Bool/Quantity
    ``let`` value may be an unevaluated local call or iteration descriptor.
    Lowering never executes any descriptor or qualified source call.
    """

    owner = _Lowerer(module)
    functions: dict[str, CheckedFunction] = {}
    function_order: list[CheckedFunction] = []
    bindings: list[ModuleBinding] = []
    unevaluated: set[str] = set()
    for declaration in module.declarations:
        owner.current = declaration.name
        if type(declaration) is ast.FunctionDeclaration:
            checked = _BodyChecker(
                owner, declaration, functions, owner.declarations, owner.source_map,
                qualified_functions,
            ).run()
            functions[declaration.name] = checked
            function_order.append(checked)
            continue
        if type(declaration) is ast.ScientificDeclaration:
            owner.fail(
                "UNSUPPORTED_DECLARATION",
                f"scientific declaration {declaration.kind!r} is outside this function slice",
                declaration.span,
            )
        if type(declaration) is not ast.LetDeclaration:
            owner.fail("UNSUPPORTED_DECLARATION", "only functions and let declarations are admitted", declaration.span)
        if not _is_pure(declaration.effects):
            owner.fail(
                "UNSUPPORTED_EFFECT", "only the explicit singleton pure effect is admitted",
                declaration.effects[0].span if declaration.effects else declaration.span,
            )
        reference = _references_any(declaration.value, frozenset(unevaluated))
        if reference is not None:
            owner.fail(
                "UNEVALUATED_CALL_REFERENCE",
                "an unevaluated call result cannot be used as a closed value",
                reference.span,
            )
        value = owner.ungroup(declaration.value)
        is_call_syntax = type(value) is ast.CallExpr
        is_direct_call = is_call_syntax and value.callee.name in functions
        is_closed_intrinsic = is_call_syntax and (
            (value.callee.name == "array" and type(declaration.annotation) is ast.ArrayAnnotation)
            or (value.callee.name == "interval" and type(declaration.annotation) is ast.IntervalAnnotation)
        )
        if is_call_syntax and not is_direct_call and not is_closed_intrinsic:
            target = owner.declarations.get(value.callee.name)
            if target is not None and type(module.declarations[target]) is ast.FunctionDeclaration:
                owner.fail(
                    "FORWARD_REFERENCE", f"function {value.callee.name!r} is not yet defined",
                    value.callee.span,
                )
            owner.fail(
                "UNSUPPORTED_CALL", f"call {value.callee.name!r} is not an earlier checked function",
                value.callee.span,
            )
        is_iteration = type(value) is ast.IterateExpr
        if (
            _contains_call(declaration.value)
            and not is_direct_call and not is_closed_intrinsic and not is_iteration
        ):
            owner.fail(
                "CALL_COMPOSITION_UNSUPPORTED",
                "module-level calls must be the entire value of a numeric let with closed arguments",
                declaration.value.span,
            )
        if is_iteration:
            iteration = _lower_iteration(owner, declaration, value, functions)
            bindings.append(IterationBinding(
                declaration.name, declaration.span, declaration.name_span,
                iteration.value_type, iteration,
            ))
            unevaluated.add(declaration.name)
            owner.source_map.append(SourceMapEntry(
                declaration.name, type(declaration.value).__name__, iteration.kind,
                declaration.value.span, iteration.span,
            ))
            continue
        if not is_direct_call:
            expression = owner.declaration(declaration)
            binding = LoweredBinding(
                declaration.name, declaration.span, declaration.name_span,
                expression.type, expression,
            )
            owner.environment[declaration.name] = expression
            bindings.append(binding)
            owner.source_map.append(SourceMapEntry(
                declaration.name, type(declaration.value).__name__, expression.kind,
                declaration.value.span, expression.span,
            ))
            continue
        if type(declaration.annotation) not in (ast.RealAnnotation, ast.BoolAnnotation, ast.QuantityAnnotation):
            owner.fail("UNSUPPORTED_ANNOTATION", "function call results must be Real, Bool, or difference Quantity", declaration.annotation.span)
        function = functions[value.callee.name]
        signature = function.signature
        if len(value.arguments) != len(signature.parameters):
            owner.fail(
                "FUNCTION_ARITY",
                f"{value.callee.name!r} expects {len(signature.parameters)} arguments, got {len(value.arguments)}",
                value.span,
            )
        arguments: list[ir.Expr] = []
        for argument, parameter in zip(value.arguments, signature.parameters, strict=True):
            if _contains_call(argument):
                owner.fail("CALL_COMPOSITION_UNSUPPORTED", "module-level call arguments must be closed", argument.span)
            lowered = owner.expression(argument, parameter)
            if (
                type(lowered.type) is ir.QuantityType and type(parameter) is ir.QuantityType
                and lowered.type.semantic_key != parameter.semantic_key
            ):
                owner.fail("UNIT_MISMATCH", "argument unit does not match its parameter", argument.span)
            arguments.append(owner.coerce_value(lowered, parameter, argument.span))
        expected = owner.annotation_type(declaration.annotation)
        result = signature.result
        if type(result) is not type(expected):
            owner.fail("TYPE_MISMATCH", "call result does not match its scalar/quantity annotation", declaration.value.span)
        if type(result) is ir.QuantityType and result.semantic_key != expected.semantic_key:
            owner.fail("UNIT_MISMATCH", "call result unit does not match its annotation", declaration.value.span)
        call = CheckedCall(
            function.name, tuple(arguments), signature.parameters, expected,
            value.span, owner.adapter.span(value.span),
        )
        bindings.append(FunctionCallBinding(
            declaration.name, declaration.span, declaration.name_span, expected, call,
        ))
        unevaluated.add(declaration.name)
        owner.source_map.append(SourceMapEntry(
            declaration.name, type(declaration.value).__name__, call.kind,
            declaration.value.span, call.span,
        ))
    return CheckedFunctionModule(
        module.language_version, module.module.path, module.module.version, module.source, module,
        tuple(function_order), tuple(bindings), tuple(owner.source_map),
    )


__all__ = [
    "FUNCTIONS_FORMAT", "CheckedCall", "CheckedFunction", "CheckedFunctionModule",
    "CheckedIteration", "CheckedLocal", "CheckedParameter", "FunctionCallBinding",
    "FunctionSignature", "IterationBinding", "LoweringError", "QualifiedFunctionResolver",
    "SourceAdapter", "SourceMapEntry", "lower_functions",
]
