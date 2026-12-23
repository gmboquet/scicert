"""Bounded fixed-count iteration over resolved source-qualified functions.

A programmatic :class:`QualifiedIteration` pins one resolved function, an exact
nonnegative count, and a closed initial typed-IR value.  The function must have
one type-preserving parameter.  Every attempt delegates to
:func:`execute_source`, so imported calls in its body retain their resolved
identities and dependency-first execution.  The exact resulting IR becomes the
next attempt's argument; no IR loop node, mutation, recursion, or evaluator is
introduced.

The count budget is independent of aggregate call/inlining/interpreter budgets.
The initial step and every attempted iteration retain complete delegated
results, source maps, traces, values or terminal outcomes, and exact identities.
This is deterministic bounded interpretation, not compilation, general semantic
preservation, stochastic semantics, empirical qualification, or full W40.
"""
from __future__ import annotations

from dataclasses import dataclass, replace
import hashlib
import json
from typing import ClassVar

from scicert.core.errors import require
from scicert.language import execution
from scicert.language import typed_ir as ir
from scicert.language.function_execution import DEFAULT_INLINING_LIMITS, InliningLimits
from scicert.language.functions import CheckedFunctionModule
from scicert.language.iteration import DEFAULT_ITERATION_LIMITS, IterationLimits
from scicert.language.module_execution import (
    DEFAULT_MODULE_EXECUTION_LIMITS,
    ModuleExecutionLimits,
    ModuleExecutionResult,
    ModuleExecutionStep,
    QualifiedCall,
    QualifiedFunction,
    _Environment,
    execute_source,
)
from scicert.language.modules import ModuleArtifact, ModuleResolution


EXPORT_FORMAT = "scicert-language-module-iteration/0.1"
QUALIFIED_ITERATION_FORMAT = "scicert-language-qualified-iteration/0.1"


def _canonical_digest(value: object) -> str:
    encoded = json.dumps(
        value, sort_keys=True, separators=(",", ":"), ensure_ascii=False,
    ).encode("utf-8")
    return "sha256:" + hashlib.sha256(encoded).hexdigest()


def _ir_digest(expression: ir.Expr | None) -> str | None:
    return None if expression is None else _canonical_digest(ir.export(expression))


@dataclass(frozen=True, slots=True)
class QualifiedIteration:
    """A finite descriptor over one exact resolved function and closed value."""

    function: QualifiedFunction
    count: int
    initial: ir.Expr
    descriptor_origin: ClassVar[str] = "programmatic-qualified-iteration"

    def __post_init__(self) -> None:
        require(type(self.function) is QualifiedFunction, "QUALIFIED_FUNCTION_REQUIRED")
        require(type(self.count) is int and self.count >= 0, "ITERATION_COUNT")
        require(isinstance(self.initial, ir.Expr), "ITERATION_INITIAL")

    def export(self) -> dict[str, object]:
        return {
            "format": QUALIFIED_ITERATION_FORMAT,
            "descriptor_origin": self.descriptor_origin,
            "function": self.function.export(),
            "count": self.count,
            "initial": ir.export(self.initial),
        }


@dataclass(frozen=True, slots=True)
class ModuleIterationIdentity:
    resolution_sha256: str
    descriptor_sha256: str
    environment_sha256: str
    ir_sha256: str | None
    root_source_sha256: str
    modules: tuple[ModuleArtifact, ...]
    checked_modules: tuple[CheckedFunctionModule, ...]

    def export(self) -> dict[str, object]:
        checked_by_identity = {
            artifact.identity: _canonical_digest(checked.export())
            for artifact, checked in zip(self.modules, self.checked_modules, strict=True)
        }
        return {
            "resolution_sha256": self.resolution_sha256,
            "descriptor_sha256": self.descriptor_sha256,
            "environment_sha256": self.environment_sha256,
            "ir_sha256": self.ir_sha256,
            "root_source_sha256": self.root_source_sha256,
            "whole_composition_ir_identity_available": False,
            "final_attempt_ir_identity_available": self.ir_sha256 is not None,
            "environment_identity_basis": "resolution-and-independent-checked-module-exports",
            "modules": [
                {**module.export(), "module_sha256": module.identity}
                for module in self.modules
            ],
            "checked_module_sha256": checked_by_identity,
        }


@dataclass(frozen=True, slots=True)
class ModuleIterationStepIdentity:
    source_sha256: str
    ir_sha256: str | None
    environment_sha256: str
    resolution_sha256: str
    iteration_descriptor_sha256: str
    call_descriptor_sha256: str | None

    def export(self) -> dict[str, object]:
        return {
            "source_sha256": self.source_sha256,
            "ir_sha256": self.ir_sha256,
            "environment_sha256": self.environment_sha256,
            "resolution_sha256": self.resolution_sha256,
            "iteration_descriptor_sha256": self.iteration_descriptor_sha256,
            "call_descriptor_sha256": self.call_descriptor_sha256,
            "ir_identity_basis": "canonical-existing-typed-ir-export",
        }


@dataclass(frozen=True, slots=True)
class ModuleIterationTraceEvent:
    sequence: int
    iteration: int
    call_index: int | None
    call_depth: int
    function: QualifiedFunction
    step_sequence: int
    event: execution.TraceEvent

    def export(self) -> dict[str, object]:
        document = self.event.export()
        return {
            "sequence": self.sequence,
            "iteration": self.iteration,
            "call_index": self.call_index,
            "call_depth": self.call_depth,
            "function": self.function.qualified_name,
            "module_source_sha256": self.function.source_sha256,
            "step_sequence": self.step_sequence,
            "depth": document["depth"],
            "expression": document["expression"],
            "span": document["span"],
            "outcome": document["outcome"],
            "code": document["code"],
            "value": document["value"],
        }


@dataclass(frozen=True, slots=True)
class ModuleIterationStep:
    """The interpreted initial value or one delegated iteration attempt."""

    iteration: int
    function: QualifiedFunction
    status: str
    code: str | None
    identity: ModuleIterationStepIdentity
    inlined_expression: ir.Expr | None
    interpreter_result: execution.ExecutionResult | None
    execution_result: ModuleExecutionResult | None

    def __post_init__(self) -> None:
        require(type(self.iteration) is int and self.iteration >= 0, "ITERATION_INDEX")
        require(self.status in ("success", "unsupported", "failure", "resource"),
                "MODULE_ITERATION_STATUS")
        require((self.status == "success") == (self.code is None),
                "MODULE_ITERATION_CODE")
        require((self.iteration == 0) == (self.execution_result is None),
                "MODULE_ITERATION_STEP_KIND")
        if self.status == "success":
            require(self.inlined_expression is not None, "MODULE_ITERATION_IR_REQUIRED")
            require(self.interpreter_result is not None,
                    "MODULE_ITERATION_INTERPRETER_REQUIRED")
        if self.execution_result is not None:
            require(self.status == self.execution_result.status, "MODULE_ITERATION_STATUS")
            require(self.code == self.execution_result.code, "MODULE_ITERATION_CODE")

    @property
    def value(self):
        if self.interpreter_result is None:
            return None
        value = self.interpreter_result.value
        admitted = (execution.ScalarValue, execution.BooleanValue, execution.QuantityValue)
        return value if type(value) in admitted else None

    @property
    def inlining_steps(self) -> int:
        return 0 if self.execution_result is None else self.execution_result.inlining_steps

    @property
    def execution_steps(self) -> int:
        if self.execution_result is not None:
            return self.execution_result.execution_steps
        return 0 if self.interpreter_result is None else self.interpreter_result.steps

    @property
    def trace(self) -> tuple[ModuleIterationTraceEvent, ...]:
        events: list[ModuleIterationTraceEvent] = []
        if self.execution_result is None:
            interpreted = () if self.interpreter_result is None else self.interpreter_result.trace
            for event in interpreted:
                events.append(ModuleIterationTraceEvent(
                    len(events), self.iteration, None, 0, self.function,
                    event.sequence, event,
                ))
        else:
            for event in self.execution_result.trace:
                events.append(ModuleIterationTraceEvent(
                    len(events), self.iteration, event.call_index, event.call_depth,
                    event.function, event.step_sequence, event.event,
                ))
        return tuple(events)

    def export(self) -> dict[str, object]:
        return {
            "iteration": self.iteration,
            "phase": "initial" if self.iteration == 0 else "iterate",
            "function": self.function.export(),
            "status": self.status,
            "code": self.code,
            "identity": self.identity.export(),
            "inlining_steps": self.inlining_steps,
            "execution_steps": self.execution_steps,
            "ir_expression": (
                None if self.inlined_expression is None else self.inlined_expression.kind
            ),
            "interpreter_result": (
                None if self.interpreter_result is None else self.interpreter_result.export()
            ),
            "delegated_execution": (
                None if self.execution_result is None else self.execution_result.export()
            ),
            "trace": [event.export() for event in self.trace],
            "value": None if self.value is None else self.value.export(),
        }


@dataclass(frozen=True, slots=True)
class ModuleIterationResult:
    iteration: QualifiedIteration
    status: str
    code: str | None
    identity: ModuleIterationIdentity
    limits: ModuleExecutionLimits
    iteration_limits: IterationLimits
    inlining_limits: InliningLimits
    execution_limits: execution.ExecutionLimits
    steps: tuple[ModuleIterationStep, ...]

    def __post_init__(self) -> None:
        require(self.status in ("success", "unsupported", "failure", "resource"),
                "MODULE_ITERATION_STATUS")
        require((self.status == "success") == (self.code is None),
                "MODULE_ITERATION_CODE")
        require(type(self.steps) is tuple, "MODULE_ITERATION_STEPS")
        if self.status == "success":
            require(len(self.steps) == self.iteration.count + 1,
                    "MODULE_ITERATION_TRACE_INCOMPLETE")
            require(all(step.status == "success" for step in self.steps),
                    "MODULE_ITERATION_TRACE_INCOMPLETE")
        elif not self.steps:
            require(
                self.status == "resource" and self.code == "ITERATION_LIMIT"
                and self.iteration.count > self.iteration_limits.max_iterations,
                "MODULE_ITERATION_OUTCOME",
            )
        else:
            require(self.steps[-1].status == self.status, "MODULE_ITERATION_OUTCOME")
            require(self.steps[-1].code == self.code, "MODULE_ITERATION_OUTCOME")

    @property
    def value(self):
        return self.steps[-1].value if self.status == "success" and self.steps else None

    @property
    def attempted_iterations(self) -> int:
        return max(0, len(self.steps) - 1)

    @property
    def completed_iterations(self) -> int:
        return sum(step.status == "success" for step in self.steps[1:])

    @property
    def call_steps(self) -> tuple[ModuleExecutionStep, ...]:
        return tuple(
            call
            for step in self.steps
            if step.execution_result is not None
            for call in step.execution_result.steps
        )

    @property
    def inlining_steps(self) -> int:
        return sum(step.inlining_steps for step in self.steps)

    @property
    def execution_steps(self) -> int:
        return sum(step.execution_steps for step in self.steps)

    @property
    def trace(self) -> tuple[ModuleIterationTraceEvent, ...]:
        events: list[ModuleIterationTraceEvent] = []
        for step in self.steps:
            for event in step.trace:
                events.append(replace(event, sequence=len(events)))
        return tuple(events)

    def export(self) -> dict[str, object]:
        return {
            "format": EXPORT_FORMAT,
            "iteration_descriptor": self.iteration.export(),
            "status": self.status,
            "code": self.code,
            "identity": self.identity.export(),
            "limits": {
                "iteration": self.iteration_limits.export(),
                "module_execution": self.limits.export(),
                "inlining": self.inlining_limits.export(),
                "execution": self.execution_limits.export(),
            },
            "requested_count": self.iteration.count,
            "attempted_iterations": self.attempted_iterations,
            "completed_iterations": self.completed_iterations,
            "inlining_steps": self.inlining_steps,
            "execution_steps": self.execution_steps,
            "retained_delegated_calls": len(self.call_steps),
            "steps": [step.export() for step in self.steps],
            "trace": [event.export() for event in self.trace],
            "value": None if self.value is None else self.value.export(),
            "execution_performed": self.status == "success",
            "whole_iteration_ir_identity_available": False,
            "general_loop_admitted": False,
            "compilation_performed": False,
            "verified_compilation_established": False,
            "general_semantic_preservation_established": False,
            "stochastic_semantics_established": False,
            "empirical_validity_established": False,
            "qualification_established": False,
            "full_w40_established": False,
        }


def _result(
    descriptor: QualifiedIteration,
    status: str,
    code: str | None,
    identity: ModuleIterationIdentity,
    limits: ModuleExecutionLimits,
    iteration_limits: IterationLimits,
    inlining_limits: InliningLimits,
    execution_limits: execution.ExecutionLimits,
    steps: tuple[ModuleIterationStep, ...] = (),
) -> ModuleIterationResult:
    return ModuleIterationResult(
        descriptor, status, code, identity, limits, iteration_limits,
        inlining_limits, execution_limits, steps,
    )


def execute_module_iteration(
    resolution: ModuleResolution,
    checked_modules: tuple[CheckedFunctionModule, ...],
    descriptor: QualifiedIteration,
    *,
    limits: ModuleExecutionLimits | None = None,
    iteration_limits: IterationLimits | None = None,
    inlining_limits: InliningLimits | None = None,
    execution_limits: execution.ExecutionLimits | None = None,
) -> ModuleIterationResult:
    """Execute one finite qualified iteration and retain its exact prefix."""

    aggregate = DEFAULT_MODULE_EXECUTION_LIMITS if limits is None else limits
    count_limits = DEFAULT_ITERATION_LIMITS if iteration_limits is None else iteration_limits
    inlining = DEFAULT_INLINING_LIMITS if inlining_limits is None else inlining_limits
    interpreter = execution.DEFAULT_LIMITS if execution_limits is None else execution_limits
    require(type(descriptor) is QualifiedIteration, "QUALIFIED_ITERATION_REQUIRED")
    require(type(aggregate) is ModuleExecutionLimits, "MODULE_EXECUTION_LIMIT")
    require(type(count_limits) is IterationLimits, "ITERATION_LIMIT")
    require(type(inlining) is InliningLimits, "INLINING_LIMIT")
    require(type(interpreter) is execution.ExecutionLimits, "EXECUTION_LIMIT")

    environment = _Environment(resolution, checked_modules)
    root_artifact, _, function = environment.reference(descriptor.function)
    require(len(function.parameters) == 1, "ITERATION_SIGNATURE")
    parameter = function.parameters[0].type
    result_type = function.result_type
    environment.compatible(parameter, result_type, "ITERATION_SIGNATURE")
    # Binding performs the exact closed-value, source, arity, type, unit, and
    # root checks using the same adapter as ordinary qualified execution.
    environment.bind(QualifiedCall(descriptor.function, (descriptor.initial,)), 1, root=True)

    descriptor_sha256 = _canonical_digest(descriptor.export())

    def identity(ir_sha256: str | None) -> ModuleIterationIdentity:
        return ModuleIterationIdentity(
            resolution.identity, descriptor_sha256, environment.environment_sha256,
            ir_sha256, root_artifact.source_sha256, environment.artifacts,
            tuple(environment.checked[artifact.identity] for artifact in environment.artifacts),
        )

    if descriptor.count > count_limits.max_iterations:
        return _result(
            descriptor, "resource", "ITERATION_LIMIT", identity(None), aggregate,
            count_limits, inlining, interpreter,
        )

    initial_interpreter_limits = execution.ExecutionLimits(
        max_steps=min(interpreter.max_steps, aggregate.max_total_execution_steps),
        max_depth=interpreter.max_depth,
        max_array_elements=interpreter.max_array_elements,
    )
    initial_ir_sha256 = _ir_digest(descriptor.initial)
    assert initial_ir_sha256 is not None
    initial_identity = execution.ExecutionIdentity(
        root_artifact.source_sha256, initial_ir_sha256, environment.environment_sha256,
    )
    initial_interpreted = execution.execute(
        descriptor.initial, initial_identity, limits=initial_interpreter_limits,
    )
    initial_step_identity = ModuleIterationStepIdentity(
        root_artifact.source_sha256, initial_ir_sha256, environment.environment_sha256,
        resolution.identity, descriptor_sha256, None,
    )
    initial = ModuleIterationStep(
        0, descriptor.function, initial_interpreted.status, initial_interpreted.code,
        initial_step_identity, descriptor.initial, initial_interpreted, None,
    )
    steps = [initial]
    if initial.status != "success":
        return _result(
            descriptor, initial.status, initial.code, identity(initial_ir_sha256), aggregate,
            count_limits, inlining, interpreter, tuple(steps),
        )

    current = descriptor.initial
    total_calls = 0
    total_inlining = 0
    total_execution = initial.execution_steps
    final_ir_sha256 = initial_ir_sha256
    for index in range(1, descriptor.count + 1):
        remaining = ModuleExecutionLimits(
            max_calls=aggregate.max_calls - total_calls,
            max_depth=aggregate.max_depth,
            max_total_inlining_steps=aggregate.max_total_inlining_steps - total_inlining,
            max_total_execution_steps=aggregate.max_total_execution_steps - total_execution,
        )
        call = QualifiedCall(descriptor.function, (current,))
        delegated = execute_source(
            resolution, checked_modules, call, limits=remaining,
            inlining_limits=inlining, execution_limits=interpreter,
        )
        expression = delegated.inlined_expression
        final_ir_sha256 = delegated.identity.ir_sha256
        step_identity = ModuleIterationStepIdentity(
            root_artifact.source_sha256, final_ir_sha256, environment.environment_sha256,
            resolution.identity, descriptor_sha256, delegated.identity.descriptor_sha256,
        )
        step = ModuleIterationStep(
            index, descriptor.function, delegated.status, delegated.code, step_identity,
            expression, delegated.interpreter_result, delegated,
        )
        steps.append(step)
        total_calls += len(delegated.steps)
        total_inlining += delegated.inlining_steps
        total_execution += delegated.execution_steps
        if step.status != "success":
            return _result(
                descriptor, step.status, step.code, identity(final_ir_sha256), aggregate,
                count_limits, inlining, interpreter, tuple(steps),
            )
        if expression is None:
            # The delegated successful-result contract makes this unreachable;
            # retain a fail-closed driver guard rather than inventing an IR value.
            return _result(
                descriptor, "failure", "MODULE_ITERATION_IR_REQUIRED", identity(None),
                aggregate, count_limits, inlining, interpreter, tuple(steps),
            )
        current = expression
    return _result(
        descriptor, "success", None, identity(final_ir_sha256), aggregate,
        count_limits, inlining, interpreter, tuple(steps),
    )


__all__ = [
    "EXPORT_FORMAT", "QUALIFIED_ITERATION_FORMAT", "ModuleIterationIdentity",
    "ModuleIterationResult", "ModuleIterationStep", "ModuleIterationStepIdentity",
    "ModuleIterationTraceEvent", "QualifiedIteration", "execute_module_iteration",
]
