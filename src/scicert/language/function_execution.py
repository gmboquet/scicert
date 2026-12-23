"""Execute checked pure calls by bounded inlining into existing typed-IR nodes.

The adapter substitutes exact closed arguments and lexical locals, inlines
earlier function calls, and delegates the resulting closed term to the public
:func:`scicert.language.execution.execute` interpreter.  It introduces no IR
node, evaluator, compiler, or general semantic-preservation claim.  Division,
powers, and mixed arithmetic retain the existing lowering behavior; the
interpreter itself remains independent of ``typed_ir.denote``.

Inlining and interpretation have separate deterministic budgets.  Failures
before IR construction have no fabricated IR digest.  Successful construction
binds recomputed source, canonical checked-module, and canonical IR identities.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
from typing import TypeAlias

from scicert.core.errors import VerificationError, require
from scicert.language import execution
from scicert.language import syntax as ast
from scicert.language import typed_ir as ir
from scicert.language.functions import (
    CheckedCall,
    CheckedFunction,
    CheckedFunctionModule,
    FunctionCallBinding,
    LoweringError,
    ValueType,
    SourceAdapter,
    SourceMapEntry,
)
from scicert.language.lowering import _Lowerer


EXPORT_FORMAT = "scicert-language-function-execution/0.1"


def _digest(data: bytes) -> str:
    return "sha256:" + hashlib.sha256(data).hexdigest()


def _canonical_digest(value: object) -> str:
    encoded = json.dumps(
        value, sort_keys=True, separators=(",", ":"), ensure_ascii=False,
    ).encode("utf-8")
    return _digest(encoded)


@dataclass(frozen=True, slots=True)
class InliningLimits:
    """Independent bounds applied before the public interpreter is invoked."""

    max_steps: int = 2_000
    max_depth: int = 64
    max_inlined_nodes: int = 10_000

    def __post_init__(self) -> None:
        for name in ("max_steps", "max_depth", "max_inlined_nodes"):
            value = getattr(self, name)
            require(type(value) is int and value >= 0, "INLINING_LIMIT", name)

    def export(self) -> dict[str, int]:
        return {
            "max_steps": self.max_steps,
            "max_depth": self.max_depth,
            "max_inlined_nodes": self.max_inlined_nodes,
        }


DEFAULT_INLINING_LIMITS = InliningLimits()


@dataclass(frozen=True, slots=True)
class FunctionExecutionIdentity:
    source_sha256: str
    ir_sha256: str | None
    environment_sha256: str

    def export(self) -> dict[str, object]:
        return {
            "source_sha256": self.source_sha256,
            "ir_sha256": self.ir_sha256,
            "environment_sha256": self.environment_sha256,
            "ir_identity_available": self.ir_sha256 is not None,
            "environment_identity_basis": "canonical-checked-function-module-export",
            "ir_identity_basis": "canonical-existing-typed-ir-export",
        }


@dataclass(frozen=True, slots=True)
class FunctionExecutionResult:
    function: str
    status: str
    code: str | None
    identity: FunctionExecutionIdentity
    inlining_limits: InliningLimits
    execution_limits: execution.ExecutionLimits
    inlining_steps: int
    source_map: tuple[SourceMapEntry, ...]
    inlined_expression: ir.Expr | None
    interpreter_result: execution.ExecutionResult | None

    def __post_init__(self) -> None:
        require(self.status in ("success", "unsupported", "failure", "resource"), "EXECUTION_STATUS")
        require((self.status == "success") == (self.code is None), "EXECUTION_CODE")
        require(type(self.inlining_steps) is int and self.inlining_steps >= 0, "EXECUTION_STEPS")
        if self.interpreter_result is not None:
            require(self.status == self.interpreter_result.status, "EXECUTION_STATUS")
            require(self.code == self.interpreter_result.code, "EXECUTION_CODE")

    @property
    def value(self) -> execution.ScalarValue | execution.BooleanValue | execution.QuantityValue | None:
        if self.interpreter_result is None:
            return None
        value = self.interpreter_result.value
        admitted = (execution.ScalarValue, execution.BooleanValue, execution.QuantityValue)
        return value if type(value) in admitted else None

    def export(self) -> dict[str, object]:
        return {
            "format": EXPORT_FORMAT,
            "function": self.function,
            "status": self.status,
            "code": self.code,
            "identity": self.identity.export(),
            "inlining": {
                "limits": self.inlining_limits.export(),
                "steps": self.inlining_steps,
                "strategy": "checked-substitution-into-existing-typed-ir",
                "source_map": [entry.export() for entry in self.source_map],
                "ir_expression": None if self.inlined_expression is None else self.inlined_expression.kind,
            },
            "execution_limits": self.execution_limits.export(),
            "value": None if self.value is None else self.value.export(),
            "interpreter_invoked": self.interpreter_result is not None,
            "interpreter_result": (
                None if self.interpreter_result is None else self.interpreter_result.export()
            ),
            "execution_performed": self.status == "success",
            "compilation_performed": False,
            "verified_compilation_established": False,
            "general_semantic_preservation_established": False,
            "empirical_validity_established": False,
            "qualification_established": False,
        }


class _InlineFailure(Exception):
    def __init__(self, status: str, code: str):
        self.status = status
        self.code = code
        super().__init__(code)


class _Inliner:
    def __init__(
        self,
        module: CheckedFunctionModule,
        functions: dict[str, CheckedFunction],
        limits: InliningLimits,
        qualified_calls=None,
    ):
        self.module = module
        self.functions = functions
        self.limits = limits
        self.qualified_calls = qualified_calls
        self.owner = _Lowerer(module.ast_module)
        self.steps = 0
        self.serial = 0
        self.active: list[str] = []
        self.source_map: list[SourceMapEntry] = []
        self.positions = {name: index for index, name in enumerate(functions)}

    def fail(self, status: str, code: str) -> None:
        raise _InlineFailure(status, code)

    def tick(self, depth: int) -> None:
        if depth >= self.limits.max_depth:
            self.fail("resource", "INLINING_DEPTH_LIMIT")
        if self.steps >= self.limits.max_steps:
            self.fail("resource", "INLINING_STEP_LIMIT")
        self.steps += 1

    def check_nodes(self, expression: ir.Expr) -> None:
        count = 0
        pending = [expression]
        while pending:
            node = pending.pop()
            count += 1
            if count > self.limits.max_inlined_nodes:
                self.fail("resource", "INLINING_NODE_LIMIT")
            if type(node) in (ir.BinaryExpr, ir.ComparisonExpr):
                pending.extend((node.left, node.right))
            elif type(node) is ir.ConditionalExpr:
                pending.extend((node.condition, node.then_branch, node.else_branch))
            elif type(node) is ir.ArrayLiteral:
                pending.extend(node.values)
            elif type(node) is ir.IntervalLiteral:
                pending.extend((node.lower, node.upper))

    def expression(
        self, expression: ast.Expr, expected: ValueType | None, depth: int,
    ) -> ir.Expr:
        rewritten = self.rewrite(expression, depth)
        value = self.owner.expression(rewritten, expected)
        if expected is not None:
            value = self.owner.coerce_value(value, expected, expression.span)
        self.check_nodes(value)
        return value

    def rewrite(self, expression: ast.Expr, depth: int) -> ast.Expr:
        self.tick(depth)
        if type(expression) in (
            ast.IntegerLiteral, ast.RationalLiteral, ast.StringLiteral, ast.BooleanLiteral, ast.NameExpr,
        ):
            return expression
        if type(expression) is ast.GroupExpr:
            return ast.GroupExpr(self.rewrite(expression.expression, depth + 1), expression.span)
        if type(expression) is ast.UnaryExpr:
            return ast.UnaryExpr(
                expression.operator, self.rewrite(expression.operand, depth + 1), expression.span,
            )
        if type(expression) is ast.BinaryExpr:
            return ast.BinaryExpr(
                expression.operator,
                self.rewrite(expression.left, depth + 1),
                self.rewrite(expression.right, depth + 1),
                expression.span,
            )
        if type(expression) is ast.IfExpr:
            # Function arguments are closed, so every condition is exact after
            # substitution.  Select before rewriting branches: unselected calls
            # are neither inlined nor charged execution steps.
            condition_ast = self.rewrite(expression.condition, depth + 1)
            condition = self.owner.expression(condition_ast, ir.BoolType())
            condition = self.owner.coerce_value(condition, ir.BoolType(), expression.condition.span)
            denotation = self.owner.checked(lambda: ir.denote(condition), expression.condition.span)
            if denotation is None or denotation.sort != "boolean" or type(denotation.value) is not bool:
                self.fail("failure", "CONDITION_DENOTATION")
            selected = expression.then_expression if denotation.value else expression.else_expression
            return self.rewrite(selected, depth + 1)
        if type(expression) is ast.QualifiedCallExpr:
            if self.qualified_calls is None:
                self.fail("unsupported", "QUALIFIED_RESOLUTION_REQUIRED")
            value = self.qualified_calls(expression, self, depth + 1)
            if not isinstance(value, ir.Expr):
                self.fail("failure", "QUALIFIED_CALL_IR_REQUIRED")
            self.check_nodes(value)
            current = self.active[-1] if self.active else "module"
            self.source_map.append(SourceMapEntry(
                f"{current}.qualified.{expression.callee.qualified_name}",
                "QualifiedCallExpr", value.kind, expression.span, value.span,
            ))
            self.serial += 1
            synthetic = f"@inlined-qualified-call:{self.serial}"
            self.owner.environment[synthetic] = value
            return ast.NameExpr(synthetic, expression.span)
        if type(expression) is not ast.CallExpr:
            return expression
        function = self.functions.get(expression.callee.name)
        if function is None:
            self.fail("unsupported", "UNSUPPORTED_CALL")
        if function.name in self.active:
            self.fail("failure", "RECURSIVE_FUNCTION")
        current = self.active[-1] if self.active else None
        if current is not None and self.positions[function.name] > self.positions[current]:
            self.fail("failure", "FORWARD_REFERENCE")
        if len(expression.arguments) != len(function.signature.parameters):
            self.fail("failure", "FUNCTION_ARITY")
        arguments = tuple(
            self.expression(argument, parameter, depth + 1)
            for argument, parameter in zip(
                expression.arguments, function.signature.parameters, strict=True,
            )
        )
        value = self.call(function, arguments, expression, depth + 1)
        # A synthetic lexical name lets the committed lowerer handle the rest
        # of the expression without adding an IR call or variable node.
        self.serial += 1
        synthetic = f"@inlined-call:{self.serial}"
        self.owner.environment[synthetic] = value
        return ast.NameExpr(synthetic, expression.span)

    def call(
        self,
        function: CheckedFunction,
        arguments: tuple[ir.Expr, ...],
        call: ast.CallExpr,
        depth: int,
    ) -> ir.Expr:
        self.tick(depth)
        if function.name in self.active:
            self.fail("failure", "RECURSIVE_FUNCTION")
        saved = self.owner.environment
        self.owner.environment = dict(saved)
        self.active.append(function.name)
        try:
            for parameter, argument in zip(function.parameters, arguments, strict=True):
                converted = self.owner.coerce_value(argument, parameter.type, call.span)
                self.owner.environment[parameter.name] = converted
                self.source_map.append(SourceMapEntry(
                    f"{function.name}.parameter.{parameter.name}", "Parameter", converted.kind,
                    parameter.declaration_span, converted.span,
                ))
            for local in function.body.statements:
                expected = self.owner.annotation_type(local.annotation)
                value = self.expression(local.value, expected, depth + 1)
                self.owner.environment[local.name] = value
                self.source_map.append(SourceMapEntry(
                    f"{function.name}.local.{local.name}", type(local.value).__name__, value.kind,
                    local.value.span, value.span,
                ))
            result = self.expression(function.body.result, function.result_type, depth + 1)
            self.source_map.append(SourceMapEntry(
                f"{function.name}.return", type(function.body.result).__name__, result.kind,
                function.body.result.span, result.span,
            ))
            return result
        finally:
            self.active.pop()
            self.owner.environment = saved

    def run(self, call: CheckedCall) -> ir.Expr:
        function = self.functions.get(call.function)
        if function is None:
            self.fail("unsupported", "UNKNOWN_FUNCTION")
        if len(call.arguments) != len(function.parameters):
            self.fail("failure", "FUNCTION_ARITY")
        # Arguments already are exact IR; only this synthetic AST node supplies
        # the original call-site span to final conversion and source mapping.
        synthetic = ast.CallExpr(ast.NameExpr(function.name, call.ast_span), (), call.ast_span)
        saved = self.owner.environment
        self.owner.environment = dict(saved)
        try:
            value = self.call(function, call.arguments, synthetic, 0)
            value = self.owner.coerce_value(value, call.result_type, call.ast_span)
            # Scalar/Boolean coercion preserves its input node, while quantity
            # coercion constructs a new one.  Rebind every admitted value root
            # without changing its existing IR operation or children.
            call_span = self.owner.adapter.span(call.ast_span)
            if type(value) is ir.ScalarLiteral:
                value = ir.ScalarLiteral(value.value, call_span)
            elif type(value) is ir.BooleanLiteral:
                value = ir.BooleanLiteral(value.value, call_span)
            elif type(value) is ir.QuantityLiteral:
                value = ir.QuantityLiteral(value.quantity_type, value.value, call_span)
            elif type(value) is ir.BinaryExpr:
                value = ir.BinaryExpr(value.operator, value.left, value.right, call_span)
            elif type(value) is ir.ComparisonExpr:
                value = ir.ComparisonExpr(value.operator, value.left, value.right, call_span)
            elif type(value) is ir.ConditionalExpr:
                value = ir.ConditionalExpr(
                    value.condition, value.then_branch, value.else_branch, call_span,
                )
            else:
                self.fail("unsupported", "NON_VALUE_FUNCTION_RESULT")
            self.check_nodes(value)
            self.source_map.append(SourceMapEntry(
                function.name, "CallExpr", value.kind, call.ast_span, value.span,
            ))
            return value
        finally:
            self.owner.environment = saved


def _environment_digest(module: CheckedFunctionModule) -> str:
    return _canonical_digest(module.export())


def _early_result(
    module: CheckedFunctionModule,
    function: str,
    status: str,
    code: str,
    inlining_limits: InliningLimits,
    execution_limits: execution.ExecutionLimits,
    steps: int = 0,
    source_map: tuple[SourceMapEntry, ...] = (),
) -> FunctionExecutionResult:
    return FunctionExecutionResult(
        function, status, code,
        FunctionExecutionIdentity(module.source.sha256, None, _environment_digest(module)),
        inlining_limits, execution_limits, steps, source_map, None, None,
    )


def execute_call(
    module: CheckedFunctionModule,
    call: CheckedCall,
    *,
    limits: execution.ExecutionLimits | None = None,
    inlining_limits: InliningLimits | None = None,
    qualified_calls=None,
    execution_limits_provider=None,
) -> FunctionExecutionResult:
    """Inline and execute one checked call, returning every failure explicitly.

    ``qualified_calls`` is the resolved-module layer's bounded adapter.  It does
    not replace local inlining or interpretation; without it, qualified source
    calls fail closed instead of acquiring an independent evaluator.
    """

    if type(module) is not CheckedFunctionModule or type(call) is not CheckedCall:
        raise TypeError("module and call must come from lower_functions")
    execution_budget = execution.DEFAULT_LIMITS if limits is None else limits
    inlining_budget = DEFAULT_INLINING_LIMITS if inlining_limits is None else inlining_limits
    if type(execution_budget) is not execution.ExecutionLimits:
        raise TypeError("limits must be execution.ExecutionLimits")
    if type(inlining_budget) is not InliningLimits:
        raise TypeError("inlining_limits must be InliningLimits")
    if qualified_calls is not None and not callable(qualified_calls):
        raise TypeError("qualified_calls must be callable")
    if execution_limits_provider is not None and not callable(execution_limits_provider):
        raise TypeError("execution_limits_provider must be callable")
    inliner: _Inliner | None = None
    try:
        SourceAdapter(module.source)
        functions = {function.name: function for function in module.functions}
        inliner = _Inliner(module, functions, inlining_budget, qualified_calls)
        expression = inliner.run(call)
    except _InlineFailure as error:
        steps = 0 if inliner is None else inliner.steps
        source_map = () if inliner is None else tuple(inliner.source_map)
        return _early_result(
            module, call.function, error.status, error.code,
            inlining_budget, execution_budget, steps, source_map,
        )
    except LoweringError as error:
        status = (
            "unsupported"
            if error.code.startswith("UNSUPPORTED") or error.code.endswith("UNSUPPORTED")
            else "failure"
        )
        steps = 0 if inliner is None else inliner.steps
        source_map = () if inliner is None else tuple(inliner.source_map)
        return _early_result(
            module, call.function, status, error.code,
            inlining_budget, execution_budget, steps, source_map,
        )
    except VerificationError as error:
        return _early_result(
            module, call.function, "failure", error.code,
            inlining_budget, execution_budget,
        )
    except RecursionError:
        steps = 0 if inliner is None else inliner.steps
        source_map = () if inliner is None else tuple(inliner.source_map)
        return _early_result(
            module, call.function, "resource", "INLINING_DEPTH_LIMIT",
            inlining_budget, execution_budget, steps, source_map,
        )
    try:
        ir_digest = _canonical_digest(ir.export(expression))
        identity = execution.ExecutionIdentity(
            module.source.sha256, ir_digest, _environment_digest(module),
        )
        if execution_limits_provider is not None:
            execution_budget = execution_limits_provider()
            if type(execution_budget) is not execution.ExecutionLimits:
                raise TypeError("execution_limits_provider must return ExecutionLimits")
        interpreted = execution.execute(expression, identity, limits=execution_budget)
    except VerificationError as error:
        return _early_result(
            module, call.function, "failure", error.code,
            inlining_budget, execution_budget, inliner.steps, tuple(inliner.source_map),
        )
    except RecursionError:
        return _early_result(
            module, call.function, "resource", "IR_IDENTITY_DEPTH_LIMIT",
            inlining_budget, execution_budget, inliner.steps, tuple(inliner.source_map),
        )
    result_identity = FunctionExecutionIdentity(
        identity.source_sha256, identity.ir_sha256, identity.environment_sha256,
    )
    return FunctionExecutionResult(
        call.function, interpreted.status, interpreted.code, result_identity,
        inlining_budget, execution_budget, inliner.steps, tuple(inliner.source_map),
        expression, interpreted,
    )


def execute_binding(
    module: CheckedFunctionModule,
    name: str,
    *,
    limits: execution.ExecutionLimits | None = None,
    inlining_limits: InliningLimits | None = None,
) -> FunctionExecutionResult:
    """Execute a named module-level call binding; closed values are not calls."""

    execution_budget = execution.DEFAULT_LIMITS if limits is None else limits
    inlining_budget = DEFAULT_INLINING_LIMITS if inlining_limits is None else inlining_limits
    for binding in module.bindings:
        if binding.name == name:
            if type(binding) is not FunctionCallBinding:
                return _early_result(
                    module, name, "unsupported", "FUNCTION_CALL_REQUIRED",
                    inlining_budget, execution_budget,
                )
            return execute_call(
                module, binding.call, limits=execution_budget, inlining_limits=inlining_budget,
            )
    return _early_result(
        module, name, "failure", "FUNCTION_BINDING_NOT_FOUND",
        inlining_budget, execution_budget,
    )


__all__ = [
    "DEFAULT_INLINING_LIMITS", "EXPORT_FORMAT", "FunctionExecutionIdentity",
    "FunctionExecutionResult", "InliningLimits", "execute_binding", "execute_call",
]
