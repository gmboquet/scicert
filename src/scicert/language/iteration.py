"""Bounded fixed-count iteration over existing checked pure functions.

A source-backed or programmatic checked descriptor names a parsed lexical
function and closed initial ``let``; it is not a new typed-IR node.  The exact
initial IR is interpreted directly.  Each positive iteration delegates to :func:`execute_call`,
then uses the resulting exact IR as the next argument.  Iteration count,
inlining, and interpreter budgets are independent; the latter two apply
separately to every delegated call.

The initial step and every attempted iteration retain their own source/IR/
environment identities, source maps, interpreter outcome, and trace.  A failed
step is retained and stops the finite driver.  There is no whole-iteration IR
identity, hidden mutation, recursion, compiler, or semantic-preservation claim.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json

from scicert.core.errors import VerificationError, require
from scicert.language import execution
from scicert.language import syntax as ast
from scicert.language import typed_ir as ir
from scicert.language.function_execution import (
    DEFAULT_INLINING_LIMITS,
    FunctionExecutionIdentity,
    FunctionExecutionResult,
    InliningLimits,
    execute_call,
)
from scicert.language.functions import (
    CheckedCall,
    CheckedFunctionModule,
    CheckedIteration,
    LoweredBinding,
)
from scicert.language.lowering import _Lowerer


EXPORT_FORMAT = "scicert-language-iteration/0.1"


def _canonical_digest(value: object) -> str:
    encoded = json.dumps(
        value, sort_keys=True, separators=(",", ":"), ensure_ascii=False,
    ).encode("utf-8")
    return "sha256:" + hashlib.sha256(encoded).hexdigest()


def _environment_digest(module: CheckedFunctionModule) -> str:
    return _canonical_digest(module.export())


@dataclass(frozen=True, slots=True)
class IterationLimits:
    """A deterministic count bound, independent of per-call execution budgets."""

    max_iterations: int = 128

    def __post_init__(self) -> None:
        require(
            type(self.max_iterations) is int and self.max_iterations >= 0,
            "ITERATION_LIMIT", "max_iterations",
        )

    def export(self) -> dict[str, int]:
        return {"max_iterations": self.max_iterations}


DEFAULT_ITERATION_LIMITS = IterationLimits()


@dataclass(frozen=True, slots=True)
class IterationStep:
    """The initial value (index zero) or one attempted function iteration."""

    iteration: int
    function: str
    status: str
    code: str | None
    identity: FunctionExecutionIdentity
    inlining_steps: int
    source_map: tuple
    inlined_expression: ir.Expr | None
    interpreter_result: execution.ExecutionResult | None

    def __post_init__(self) -> None:
        require(type(self.iteration) is int and self.iteration >= 0, "ITERATION_INDEX")
        require(self.status in ("success", "unsupported", "failure", "resource"), "ITERATION_STATUS")
        require((self.status == "success") == (self.code is None), "ITERATION_CODE")
        require(type(self.inlining_steps) is int and self.inlining_steps >= 0, "INLINING_STEPS")
        if self.status == "success":
            require(self.interpreter_result is not None, "ITERATION_INTERPRETER_REQUIRED")
        if self.interpreter_result is not None:
            require(self.status == self.interpreter_result.status, "ITERATION_STATUS")
            require(self.code == self.interpreter_result.code, "ITERATION_CODE")
            require(self.identity.source_sha256 == self.interpreter_result.identity.source_sha256,
                    "SOURCE_IDENTITY")
            require(self.identity.ir_sha256 == self.interpreter_result.identity.ir_sha256,
                    "IR_IDENTITY")
            require(self.identity.environment_sha256 == self.interpreter_result.identity.environment_sha256,
                    "ENVIRONMENT_IDENTITY")

    @property
    def value(self) -> execution.ScalarValue | execution.BooleanValue | execution.QuantityValue | None:
        if self.interpreter_result is None:
            return None
        value = self.interpreter_result.value
        admitted = (execution.ScalarValue, execution.BooleanValue, execution.QuantityValue)
        return value if type(value) in admitted else None

    @property
    def trace(self) -> tuple[execution.TraceEvent, ...]:
        return () if self.interpreter_result is None else self.interpreter_result.trace

    def export(self) -> dict[str, object]:
        return {
            "iteration": self.iteration,
            "phase": "initial" if self.iteration == 0 else "iterate",
            "function": self.function,
            "status": self.status,
            "code": self.code,
            "identity": self.identity.export(),
            "inlining_steps": self.inlining_steps,
            "source_map": [entry.export() for entry in self.source_map],
            "ir_expression": None if self.inlined_expression is None else self.inlined_expression.kind,
            "interpreter_invoked": self.interpreter_result is not None,
            "interpreter_result": (
                None if self.interpreter_result is None else self.interpreter_result.export()
            ),
            "trace": [event.export() for event in self.trace],
            "value": None if self.value is None else self.value.export(),
        }


@dataclass(frozen=True, slots=True)
class IterationResult:
    function: str
    count: int
    status: str
    code: str | None
    identity: FunctionExecutionIdentity
    limits: IterationLimits
    inlining_limits: InliningLimits
    execution_limits: execution.ExecutionLimits
    steps: tuple[IterationStep, ...]

    def __post_init__(self) -> None:
        require(type(self.count) is int and self.count >= 0, "ITERATION_COUNT")
        require(self.status in ("success", "unsupported", "failure", "resource"), "ITERATION_STATUS")
        require((self.status == "success") == (self.code is None), "ITERATION_CODE")
        require(type(self.steps) is tuple, "ITERATION_STEPS")
        if self.status == "success":
            require(len(self.steps) == self.count + 1, "ITERATION_TRACE_INCOMPLETE")
            require(all(step.status == "success" for step in self.steps), "ITERATION_TRACE_INCOMPLETE")
        elif self.steps and self.code != "ITERATION_IR_REQUIRED":
            require(self.steps[-1].status == self.status, "ITERATION_OUTCOME")
            require(self.steps[-1].code == self.code, "ITERATION_OUTCOME")

    @property
    def value(self) -> execution.ScalarValue | execution.BooleanValue | execution.QuantityValue | None:
        return self.steps[-1].value if self.status == "success" and self.steps else None

    @property
    def attempted_iterations(self) -> int:
        return max(0, len(self.steps) - 1)

    @property
    def completed_iterations(self) -> int:
        return sum(step.status == "success" for step in self.steps[1:])

    def export(self) -> dict[str, object]:
        return {
            "format": EXPORT_FORMAT,
            "function": self.function,
            "status": self.status,
            "code": self.code,
            "identity": self.identity.export(),
            "iteration": {
                "requested_count": self.count,
                "attempted_iterations": self.attempted_iterations,
                "completed_iterations": self.completed_iterations,
                "limits": self.limits.export(),
            },
            "inlining_limits": self.inlining_limits.export(),
            "execution_limits": self.execution_limits.export(),
            "steps": [step.export() for step in self.steps],
            "value": None if self.value is None else self.value.export(),
            "interpreter_invoked": any(step.interpreter_result is not None for step in self.steps),
            "execution_performed": self.status == "success",
            "whole_iteration_ir_identity_available": False,
            "compilation_performed": False,
            "verified_compilation_established": False,
            "general_semantic_preservation_established": False,
            "empirical_validity_established": False,
            "qualification_established": False,
        }


def _identity(module: CheckedFunctionModule) -> FunctionExecutionIdentity:
    return FunctionExecutionIdentity(module.source.sha256, None, _environment_digest(module))


def _driver_result(
    module: CheckedFunctionModule,
    function: str,
    count: int,
    status: str,
    code: str | None,
    limits: IterationLimits,
    inlining_limits: InliningLimits,
    execution_limits: execution.ExecutionLimits,
    steps: tuple[IterationStep, ...] = (),
) -> IterationResult:
    return IterationResult(
        function, count, status, code, _identity(module), limits,
        inlining_limits, execution_limits, steps,
    )


def _result(
    module: CheckedFunctionModule,
    iteration: CheckedIteration,
    status: str,
    code: str | None,
    limits: IterationLimits,
    inlining_limits: InliningLimits,
    execution_limits: execution.ExecutionLimits,
    steps: tuple[IterationStep, ...] = (),
) -> IterationResult:
    return _driver_result(
        module, iteration.function, iteration.count, status, code, limits,
        inlining_limits, execution_limits, steps,
    )


def _call_step(index: int, result: FunctionExecutionResult) -> IterationStep:
    return IterationStep(
        index, result.function, result.status, result.code, result.identity,
        result.inlining_steps, result.source_map, result.inlined_expression,
        result.interpreter_result,
    )


def _initial_step(
    module: CheckedFunctionModule,
    iteration: CheckedIteration,
    limits: execution.ExecutionLimits,
) -> IterationStep:
    ir_digest = _canonical_digest(ir.export(iteration.initial))
    interpreter_identity = execution.ExecutionIdentity(
        module.source.sha256, ir_digest, _environment_digest(module),
    )
    interpreted = execution.execute(iteration.initial, interpreter_identity, limits=limits)
    identity = FunctionExecutionIdentity(
        interpreter_identity.source_sha256, interpreter_identity.ir_sha256,
        interpreter_identity.environment_sha256,
    )
    return IterationStep(
        0, iteration.function, interpreted.status, interpreted.code, identity,
        0, (), iteration.initial, interpreted,
    )


def execute_iteration(
    module: CheckedFunctionModule,
    iteration: CheckedIteration,
    *,
    limits: execution.ExecutionLimits | None = None,
    inlining_limits: InliningLimits | None = None,
    iteration_limits: IterationLimits | None = None,
) -> IterationResult:
    """Run a finite checked iteration, retaining the initial and every attempt."""

    if type(module) is not CheckedFunctionModule or type(iteration) is not CheckedIteration:
        raise TypeError("module and iteration must come from lower_functions")
    execution_budget = execution.DEFAULT_LIMITS if limits is None else limits
    inlining_budget = DEFAULT_INLINING_LIMITS if inlining_limits is None else inlining_limits
    iteration_budget = DEFAULT_ITERATION_LIMITS if iteration_limits is None else iteration_limits
    if type(execution_budget) is not execution.ExecutionLimits:
        raise TypeError("limits must be execution.ExecutionLimits")
    if type(inlining_budget) is not InliningLimits:
        raise TypeError("inlining_limits must be function_execution.InliningLimits")
    if type(iteration_budget) is not IterationLimits:
        raise TypeError("iteration_limits must be IterationLimits")
    functions = {function.name: function for function in module.functions}
    function = functions.get(iteration.function)
    if function is None:
        return _result(
            module, iteration, "unsupported", "UNKNOWN_FUNCTION", iteration_budget,
            inlining_budget, execution_budget,
        )
    signature = function.signature
    if len(signature.parameters) != 1:
        return _result(
            module, iteration, "failure", "ITERATION_SIGNATURE", iteration_budget,
            inlining_budget, execution_budget,
        )
    parameter = signature.parameters[0]
    result_type = signature.result
    compatible = type(parameter) is type(result_type) and type(result_type) is type(iteration.value_type)
    if compatible and type(parameter) is ir.QuantityType:
        compatible = (
            parameter.semantic_key == result_type.semantic_key
            and result_type.semantic_key == iteration.value_type.semantic_key
        )
    if not compatible:
        return _result(
            module, iteration, "failure", "ITERATION_SIGNATURE", iteration_budget,
            inlining_budget, execution_budget,
        )
    if type(iteration.initial.type) is not type(parameter):
        return _result(
            module, iteration, "failure", "TYPE_MISMATCH", iteration_budget,
            inlining_budget, execution_budget,
        )
    if (
        type(parameter) is ir.QuantityType
        and iteration.initial.type.semantic_key != parameter.semantic_key
    ):
        return _result(
            module, iteration, "failure", "UNIT_MISMATCH", iteration_budget,
            inlining_budget, execution_budget,
        )
    if iteration.count > iteration_budget.max_iterations:
        return _result(
            module, iteration, "resource", "ITERATION_LIMIT", iteration_budget,
            inlining_budget, execution_budget,
        )
    try:
        initial = _initial_step(module, iteration, execution_budget)
    except VerificationError as error:
        return _result(
            module, iteration, "failure", error.code, iteration_budget,
            inlining_budget, execution_budget,
        )
    except RecursionError:
        return _result(
            module, iteration, "resource", "IR_IDENTITY_DEPTH_LIMIT", iteration_budget,
            inlining_budget, execution_budget,
        )
    steps = [initial]
    if initial.status != "success":
        return _result(
            module, iteration, initial.status, initial.code, iteration_budget,
            inlining_budget, execution_budget, tuple(steps),
        )
    current = iteration.initial
    for index in range(1, iteration.count + 1):
        call = CheckedCall(
            iteration.function, (current,), signature.parameters, signature.result,
            iteration.ast_span, iteration.span,
        )
        interpreted = execute_call(
            module, call, limits=execution_budget, inlining_limits=inlining_budget,
        )
        step = _call_step(index, interpreted)
        steps.append(step)
        if step.status != "success":
            return _result(
                module, iteration, step.status, step.code, iteration_budget,
                inlining_budget, execution_budget, tuple(steps),
            )
        if interpreted.inlined_expression is None:
            return _result(
                module, iteration, "failure", "ITERATION_IR_REQUIRED", iteration_budget,
                inlining_budget, execution_budget, tuple(steps),
            )
        current = interpreted.inlined_expression
    return _result(
        module, iteration, "success", None, iteration_budget,
        inlining_budget, execution_budget, tuple(steps),
    )


def checked_iteration(
    module: CheckedFunctionModule,
    function_name: str,
    count: int,
    initial_name: str,
) -> CheckedIteration:
    """Build a programmatic descriptor over a parsed function and closed ``let``.

    Source ``iterate`` declarations instead receive their exact count and name
    spans from :func:`lower_functions`; both forms use :func:`execute_iteration`.
    """

    if type(module) is not CheckedFunctionModule:
        raise TypeError("module must come from lower_functions")
    owner = _Lowerer(module.ast_module)
    if type(function_name) is not str:
        owner.fail("ITERATION_FUNCTION", "iteration requires a lexical function name", module.ast_module.span)
    function = next((entry for entry in module.functions if entry.name == function_name), None)
    if function is None:
        owner.fail("ITERATION_FUNCTION", "unknown iteration function", module.ast_module.span)
    signature = function.signature
    if len(signature.parameters) != 1:
        owner.fail(
            "ITERATION_SIGNATURE", "iteration functions must take exactly one argument",
            function.name_span,
        )
    parameter = signature.parameters[0]
    result = signature.result
    compatible = type(parameter) is type(result)
    if compatible and type(parameter) is ir.QuantityType:
        compatible = parameter.semantic_key == result.semantic_key
    if not compatible:
        owner.fail(
            "ITERATION_SIGNATURE", "iteration function argument and result types must agree",
            function.name_span,
        )
    if type(count) is not int:
        owner.fail("ITERATION_COUNT_TYPE", "iteration count must be an exact integer", function.name_span)
    if count < 0:
        owner.fail("ITERATION_COUNT", "iteration count must be nonnegative", function.name_span)
    if type(initial_name) is not str:
        owner.fail("ITERATION_INITIAL", "iteration requires a closed initial binding", function.name_span)
    binding = next((entry for entry in module.bindings if entry.name == initial_name), None)
    declaration = next((
        entry for entry in module.ast_module.declarations
        if type(entry) is ast.LetDeclaration and entry.name == initial_name
    ), None)
    if type(binding) is not LoweredBinding or declaration is None:
        owner.fail(
            "ITERATION_INITIAL", "iteration initial value must be an earlier closed let",
            function.name_span,
        )
    initial = binding.expression
    if (
        type(initial.type) is ir.QuantityType and type(parameter) is ir.QuantityType
        and initial.type.semantic_key != parameter.semantic_key
    ):
        owner.fail(
            "UNIT_MISMATCH", "initial value unit does not match the iteration function",
            declaration.value.span,
        )
    initial = owner.coerce_value(initial, parameter, declaration.value.span)
    return CheckedIteration(
        function.name, count, initial, result, function.name_span, None,
        declaration.value.span, declaration.value.span, owner.adapter.span(declaration.value.span),
    )


__all__ = [
    "DEFAULT_ITERATION_LIMITS", "EXPORT_FORMAT", "IterationLimits", "IterationResult",
    "IterationStep", "checked_iteration", "execute_iteration",
]
