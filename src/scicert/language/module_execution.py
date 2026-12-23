"""Bounded execution of explicit qualified compositions across resolved modules.

A programmatic :class:`QualifiedCall` pins the exact module, source, interface,
effects, and semantic version of every function.  Source functions may instead
use ``path version \"x.y.z\"::function(argument)`` after an exact source import.
Neither form admits imported names into the unqualified lexical environment.
Resolved source calls are checked against dependency signatures, then executed
dependency-first by the existing inliner and :func:`execute_call` adapter.

Every nested or root call produces exact IR for its caller and is interpreted by
the existing public interpreter.  The wrapper adds module/descriptor identities,
source maps, traces, and aggregate budgets; it is not a second evaluator,
compiler, or semantic-preservation proof.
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
from scicert.language.function_execution import (
    DEFAULT_INLINING_LIMITS,
    FunctionExecutionResult,
    InliningLimits,
    _InlineFailure,
    execute_call,
)
from scicert.language.functions import (
    CheckedCall,
    CheckedFunction,
    CheckedFunctionModule,
    LoweringError,
    ValueType,
    _type_export,
    lower_functions,
)
from scicert.language.lowering import _Lowerer
from scicert.language.modules import ModuleArtifact, ModuleResolution


EXPORT_FORMAT = "scicert-language-module-execution/0.1"
QUALIFIED_FORMAT = "scicert-language-qualified-call/0.1"


def _canonical_digest(value: object) -> str:
    encoded = json.dumps(
        value, sort_keys=True, separators=(",", ":"), ensure_ascii=False,
    ).encode("utf-8")
    return "sha256:" + hashlib.sha256(encoded).hexdigest()


@dataclass(frozen=True, slots=True)
class QualifiedFunction:
    """An unambiguous function name with all resolved artifact identity pins."""

    path: tuple[str, ...]
    version: str
    function: str
    module_sha256: str
    source_sha256: str
    interface_sha256: str
    effect_sha256: str
    semantic_version: str

    def __post_init__(self) -> None:
        require(
            type(self.path) is tuple and bool(self.path)
            and all(type(part) is str and bool(part) for part in self.path),
            "QUALIFIED_MODULE_PATH",
        )
        require(type(self.version) is str and bool(self.version), "QUALIFIED_MODULE_VERSION")
        require(type(self.function) is str and bool(self.function), "QUALIFIED_FUNCTION_NAME")
        for name in (
            "module_sha256", "source_sha256", "interface_sha256", "effect_sha256",
            "semantic_version",
        ):
            require(type(getattr(self, name)) is str and bool(getattr(self, name)),
                    "QUALIFIED_FUNCTION_IDENTITY", name)

    @classmethod
    def for_module(cls, module: ModuleArtifact, function: str) -> QualifiedFunction:
        require(type(module) is ModuleArtifact, "MODULE_ARTIFACT_REQUIRED")
        return cls(
            module.path, module.version, function, module.identity, module.source_sha256,
            module.interface.sha256, module.effect_sha256, module.semantic_version,
        )

    @property
    def qualified_name(self) -> str:
        return f"{'.'.join(self.path)}@{self.version}:{self.function}"

    def export(self) -> dict[str, object]:
        return {
            "path": list(self.path), "version": self.version, "function": self.function,
            "qualified_name": self.qualified_name,
            "module_sha256": self.module_sha256, "source_sha256": self.source_sha256,
            "interface_sha256": self.interface_sha256, "effect_sha256": self.effect_sha256,
            "semantic_version": self.semantic_version,
        }


@dataclass(frozen=True, slots=True)
class QualifiedCall:
    """A finite closed call tree; nested calls supply exact IR arguments.

    ``result_type=None`` retains the function's result chart.  A compatible
    explicit result type requests the same exact conversion as ``CheckedCall``.
    """

    function: QualifiedFunction
    arguments: tuple[QualifiedArgument, ...] = ()
    result_type: ValueType | None = None
    descriptor_origin: str = "programmatic-qualified-composition"

    def __post_init__(self) -> None:
        require(type(self.function) is QualifiedFunction, "QUALIFIED_FUNCTION_REQUIRED")
        require(self.descriptor_origin in {
            "programmatic-qualified-composition", "source-qualified-composition",
        }, "QUALIFIED_DESCRIPTOR_ORIGIN")
        require(type(self.arguments) is tuple, "QUALIFIED_ARGUMENTS")
        for argument in self.arguments:
            require(
                type(argument) is QualifiedCall or isinstance(argument, ir.Expr),
                "QUALIFIED_ARGUMENT",
            )
        require(
            self.result_type is None
            or type(self.result_type) in (ir.ScalarType, ir.BoolType, ir.QuantityType),
            "QUALIFIED_RESULT_TYPE",
        )

    def export(self) -> dict[str, object]:
        return {
            "format": QUALIFIED_FORMAT,
            "descriptor_origin": self.descriptor_origin,
            "source_call_syntax": self.descriptor_origin == "source-qualified-composition",
            "function": self.function.export(),
            "arguments": [
                argument.export() if type(argument) is QualifiedCall else ir.export(argument)
                for argument in self.arguments
            ],
            "result_type": None if self.result_type is None else _type_export(self.result_type),
        }


QualifiedArgument: TypeAlias = ir.Expr | QualifiedCall


@dataclass(frozen=True, slots=True)
class ModuleExecutionLimits:
    """Aggregate bounds independent of each delegated call's own budgets."""

    max_calls: int = 32
    max_depth: int = 16
    max_total_inlining_steps: int = 20_000
    max_total_execution_steps: int = 20_000

    def __post_init__(self) -> None:
        for name in self.__slots__:
            value = getattr(self, name)
            require(type(value) is int and value >= 0, "MODULE_EXECUTION_LIMIT", name)
        require(self.max_calls <= 1_024, "MODULE_EXECUTION_LIMIT", "max_calls")
        require(self.max_depth <= 128, "MODULE_EXECUTION_LIMIT", "max_depth")

    def export(self) -> dict[str, int]:
        return {name: getattr(self, name) for name in self.__slots__}


DEFAULT_MODULE_EXECUTION_LIMITS = ModuleExecutionLimits()


@dataclass(frozen=True, slots=True)
class ModuleExecutionIdentity:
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
            "whole_composition_ir_identity_available": self.ir_sha256 is not None,
            "environment_identity_basis": "resolution-and-independent-checked-module-exports",
            "modules": [
                {**module.export(), "module_sha256": module.identity}
                for module in self.modules
            ],
            "checked_module_sha256": checked_by_identity,
        }


@dataclass(frozen=True, slots=True)
class ModuleExecutionStep:
    """One delegated call, ordered after all of its nested argument calls."""

    index: int
    depth: int
    function: QualifiedFunction
    result: FunctionExecutionResult

    @property
    def interpreter_result(self) -> execution.ExecutionResult | None:
        return self.result.interpreter_result

    def export(self) -> dict[str, object]:
        return {
            "index": self.index, "depth": self.depth, "function": self.function.export(),
            "result": self.result.export(),
        }


@dataclass(frozen=True, slots=True)
class ModuleTraceEvent:
    sequence: int
    call_index: int
    call_depth: int
    function: QualifiedFunction
    step_sequence: int
    event: execution.TraceEvent

    def export(self) -> dict[str, object]:
        document = self.event.export()
        return {
            "sequence": self.sequence,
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
class ModuleExecutionResult:
    call: QualifiedCall
    status: str
    code: str | None
    identity: ModuleExecutionIdentity
    limits: ModuleExecutionLimits
    inlining_limits: InliningLimits
    execution_limits: execution.ExecutionLimits
    steps: tuple[ModuleExecutionStep, ...]
    inlined_expression: ir.Expr | None
    interpreter_result: execution.ExecutionResult | None

    def __post_init__(self) -> None:
        require(self.status in ("success", "unsupported", "failure", "resource"),
                "MODULE_EXECUTION_STATUS")
        require((self.status == "success") == (self.code is None), "MODULE_EXECUTION_CODE")
        require(type(self.steps) is tuple, "MODULE_EXECUTION_STEPS")
        if self.status == "success":
            require(self.inlined_expression is not None, "MODULE_EXECUTION_IR_REQUIRED")
            require(self.interpreter_result is not None, "MODULE_EXECUTION_INTERPRETER_REQUIRED")

    @property
    def value(self):
        if self.interpreter_result is None:
            return None
        value = self.interpreter_result.value
        admitted = (execution.ScalarValue, execution.BooleanValue, execution.QuantityValue)
        return value if type(value) in admitted else None

    @property
    def inlining_steps(self) -> int:
        return sum(step.result.inlining_steps for step in self.steps)

    @property
    def execution_steps(self) -> int:
        return sum(
            0 if step.interpreter_result is None else step.interpreter_result.steps
            for step in self.steps
        )

    @property
    def trace(self) -> tuple[ModuleTraceEvent, ...]:
        events: list[ModuleTraceEvent] = []
        for step in self.steps:
            interpreter = step.interpreter_result
            if interpreter is None:
                continue
            for event in interpreter.trace:
                events.append(ModuleTraceEvent(
                    len(events), step.index, step.depth, step.function,
                    event.sequence, event,
                ))
        return tuple(events)

    def export(self) -> dict[str, object]:
        return {
            "format": EXPORT_FORMAT,
            "descriptor_origin": self.call.descriptor_origin,
            "source_call_syntax": self.call.descriptor_origin == "source-qualified-composition",
            "call": self.call.export(),
            "status": self.status,
            "code": self.code,
            "identity": self.identity.export(),
            "limits": self.limits.export(),
            "inlining_limits": self.inlining_limits.export(),
            "execution_limits": self.execution_limits.export(),
            "inlining_steps": self.inlining_steps,
            "execution_steps": self.execution_steps,
            "steps": [step.export() for step in self.steps],
            "trace": [event.export() for event in self.trace],
            "ir_expression": (
                None if self.inlined_expression is None else self.inlined_expression.kind
            ),
            "value": None if self.value is None else self.value.export(),
            "execution_performed": self.status == "success",
            "compilation_performed": False,
            "verified_compilation_established": False,
            "general_semantic_preservation_established": False,
            "empirical_validity_established": False,
            "qualification_established": False,
            "full_w40_established": False,
        }


@dataclass(frozen=True, slots=True)
class _BoundCall:
    reference: QualifiedFunction
    artifact: ModuleArtifact
    module: CheckedFunctionModule
    function: CheckedFunction
    arguments: tuple[ir.Expr | _BoundCall, ...]
    call: CheckedCall
    depth: int


class _StopExecution(Exception):
    def __init__(self, status: str, code: str):
        self.status = status
        self.code = code
        super().__init__(code)


def _source_artifact(
    caller: ModuleArtifact,
    reference: ast.QualifiedReference,
    modules: dict[tuple[tuple[str, ...], str], ModuleArtifact],
) -> ModuleArtifact:
    """Rebind a source reference to its exact import and resolved artifact."""

    imports = [item for item in caller.module.imports if item.path == reference.path]
    require(bool(imports), "UNPINNED_QUALIFIED_CALL", reference.qualified_name)
    exact_imports = [item for item in imports if item.version == reference.version]
    require(bool(exact_imports), "IMPORT_VERSION_MISMATCH", reference.qualified_name)
    require(len(exact_imports) == 1, "AMBIGUOUS_IMPORT", reference.qualified_name)
    dependencies = [
        item for item in caller.dependencies if item.key == (reference.path, reference.version)
    ]
    require(len(dependencies) == 1, "MODULE_DEPENDENCY_REQUIRED", reference.qualified_name)
    dependency = dependencies[0]
    artifact = modules.get(dependency.key)
    require(artifact is not None, "DANGLING_DEPENDENCY", reference.qualified_name)
    require(artifact.identity == dependency.module_sha256, "DEPENDENCY_MODULE_IDENTITY")
    require(artifact.source_sha256 == dependency.source_sha256, "DEPENDENCY_SOURCE_IDENTITY")
    require(artifact.interface.sha256 == dependency.interface_sha256, "DEPENDENCY_INTERFACE_IDENTITY")
    require(artifact.effect_sha256 == dependency.effect_sha256, "DEPENDENCY_EFFECT_IDENTITY")
    require(artifact.semantic_version == dependency.semantic_version, "SEMANTIC_VERSION_MISMATCH")
    return artifact


def _resolved_function(
    artifact: ModuleArtifact, checked: CheckedFunctionModule, name: str,
) -> CheckedFunction:
    functions = [function for function in checked.functions if function.name == name]
    if not functions:
        if any(entry.name == name for entry in artifact.interface.entries):
            raise VerificationError("QUALIFIED_FUNCTION_REQUIRED", name)
        raise VerificationError("UNKNOWN_FUNCTION", name)
    require(len(functions) == 1, "AMBIGUOUS_FUNCTION", name)
    entry = next(
        entry for entry in artifact.interface.entries
        if entry.name == name and entry.kind == "function"
    )
    require(entry.effects == ("pure",), "EFFECT_NOT_ADMITTED", name)
    return functions[0]


def lower_resolved_functions(
    resolution: ModuleResolution,
) -> tuple[CheckedFunctionModule, ...]:
    """Independently lower a dependency-first closure with exact source pins."""

    require(type(resolution) is ModuleResolution, "MODULE_RESOLUTION_REQUIRED")
    modules = {artifact.key: artifact for artifact in resolution.modules}
    lowered: dict[str, CheckedFunctionModule] = {}
    for artifact in resolution.modules:
        def qualified(reference: ast.QualifiedReference, caller=artifact):
            callee = _source_artifact(caller, reference, modules)
            checked = lowered.get(callee.identity)
            require(checked is not None, "MODULE_DEPENDENCY_REQUIRED", reference.qualified_name)
            return _resolved_function(callee, checked, reference.function.name)

        try:
            checked = lower_functions(artifact.module, qualified_functions=qualified)
        except LoweringError as error:
            raise VerificationError(
                error.code, f"{'.'.join(artifact.path)}: {error.message}",
            ) from error
        require(set(artifact.effects) <= {"pure"}, "EFFECT_NOT_ADMITTED")
        lowered[artifact.identity] = checked
    return tuple(lowered[artifact.identity] for artifact in resolution.modules)


class _Environment:
    def __init__(
        self,
        resolution: ModuleResolution,
        checked_modules: tuple[CheckedFunctionModule, ...],
    ):
        require(type(resolution) is ModuleResolution, "MODULE_RESOLUTION_REQUIRED")
        require(type(checked_modules) is tuple, "CHECKED_MODULES_REQUIRED")
        require(
            len(checked_modules) == len(resolution.modules),
            "CHECKED_MODULE_COUNT",
        )
        by_key: dict[tuple[tuple[str, ...], str], CheckedFunctionModule] = {}
        for checked in checked_modules:
            require(type(checked) is CheckedFunctionModule, "CHECKED_MODULE_REQUIRED")
            key = checked.module_path, checked.module_version
            require(key not in by_key, "DUPLICATE_CHECKED_MODULE")
            by_key[key] = checked
        self.resolution = resolution
        self.artifacts = resolution.modules
        self.checked: dict[str, CheckedFunctionModule] = {}
        recomputed = lower_resolved_functions(resolution)
        recomputed_by_key = {
            (checked.module_path, checked.module_version): checked for checked in recomputed
        }
        for artifact in self.artifacts:
            checked = by_key.get(artifact.key)
            require(checked is not None, "CHECKED_MODULE_MISSING", ".".join(artifact.path))
            require(checked.ast_module == artifact.module, "CHECKED_MODULE_SOURCE_BINDING")
            require(checked.source == artifact.module.source, "CHECKED_MODULE_SOURCE_BINDING")
            require(recomputed_by_key[artifact.key] == checked, "CHECKED_MODULE_INTERFACE_BINDING")
            require(set(artifact.effects) <= {"pure"}, "EFFECT_NOT_ADMITTED")
            self.checked[artifact.identity] = checked
        self.by_key = {artifact.key: artifact for artifact in self.artifacts}
        self.by_identity = {artifact.identity: artifact for artifact in self.artifacts}
        self.root_identities = frozenset(
            edge.resolved_module for edge in resolution.edges if edge.importer is None
        )
        self.source_identities = frozenset(artifact.source_sha256 for artifact in self.artifacts)
        self.environment_document = {
            "resolution": resolution.export(),
            "checked_modules": [self.checked[artifact.identity].export() for artifact in self.artifacts],
        }
        self.environment_sha256 = _canonical_digest(self.environment_document)

    def reference(self, reference: QualifiedFunction) -> tuple[ModuleArtifact, CheckedFunctionModule, CheckedFunction]:
        artifact = self.by_key.get((reference.path, reference.version))
        if artifact is None:
            if any(path == reference.path for path, _ in self.by_key):
                raise VerificationError("MODULE_VERSION_MISMATCH", reference.qualified_name)
            raise VerificationError("UNKNOWN_MODULE", reference.qualified_name)
        require(artifact.identity == reference.module_sha256, "DEPENDENCY_MODULE_IDENTITY")
        require(artifact.source_sha256 == reference.source_sha256, "DEPENDENCY_SOURCE_IDENTITY")
        require(artifact.interface.sha256 == reference.interface_sha256,
                "DEPENDENCY_INTERFACE_IDENTITY")
        require(artifact.effect_sha256 == reference.effect_sha256, "DEPENDENCY_EFFECT_IDENTITY")
        require(artifact.semantic_version == reference.semantic_version, "SEMANTIC_VERSION_MISMATCH")
        checked = self.checked[artifact.identity]
        function = _resolved_function(artifact, checked, reference.function)
        return artifact, checked, function

    def source_function(
        self, caller: ModuleArtifact, expression: ast.QualifiedCallExpr,
    ) -> tuple[QualifiedFunction, CheckedFunction]:
        require(type(expression) is ast.QualifiedCallExpr, "QUALIFIED_CALL_REQUIRED")
        artifact = _source_artifact(caller, expression.callee, self.by_key)
        reference = QualifiedFunction.for_module(artifact, expression.callee.function.name)
        _, _, function = self.reference(reference)
        self.require_dependency(caller, artifact)
        return reference, function

    @staticmethod
    def require_dependency(caller: ModuleArtifact, callee: ModuleArtifact) -> None:
        if caller.identity == callee.identity:
            return
        require(
            any(dependency.module_sha256 == callee.identity for dependency in caller.dependencies),
            "MODULE_DEPENDENCY_REQUIRED",
            f"{'.'.join(caller.path)} does not directly import {'.'.join(callee.path)}",
        )

    @staticmethod
    def compatible(actual: ValueType, expected: ValueType, code: str = "TYPE_MISMATCH") -> None:
        require(type(actual) is type(expected), code)
        if type(actual) is ir.QuantityType:
            require(actual.semantic_key == expected.semantic_key, "UNIT_MISMATCH")

    def bind(
        self,
        descriptor: QualifiedCall,
        depth: int,
        caller: ModuleArtifact | None = None,
        root: bool = False,
    ) -> _BoundCall:
        artifact, checked, function = self.reference(descriptor.function)
        if root:
            require(artifact.identity in self.root_identities, "MODULE_ROOT_REQUIRED")
        elif caller is not None:
            self.require_dependency(caller, artifact)
        owner = _Lowerer(checked.ast_module)
        expected = function.result_type if descriptor.result_type is None else descriptor.result_type
        self.compatible(function.result_type, expected)
        require(len(descriptor.arguments) == len(function.parameters), "FUNCTION_ARITY")
        bound_arguments: list[ir.Expr | _BoundCall] = []
        for argument, parameter in zip(descriptor.arguments, function.parameters, strict=True):
            if type(argument) is QualifiedCall:
                bound = self.bind(argument, depth + 1, artifact)
                self.compatible(bound.call.result_type, parameter.type)
                bound_arguments.append(bound)
                continue
            self._check_closed_argument(argument)
            self.compatible(argument.type, parameter.type)
            # The delegated inliner performs exact parameter conversion using
            # the qualified descriptor's function-name span, not an IR span.
            bound_arguments.append(argument)
        call_span = function.name_span
        call = CheckedCall(
            function.name, (), function.signature.parameters, expected,
            call_span, owner.adapter.span(call_span),
        )
        return _BoundCall(
            descriptor.function, artifact, checked, function,
            tuple(bound_arguments), call, depth,
        )

    def _check_closed_argument(self, argument: ir.Expr) -> None:
        pending = [argument]
        while pending:
            value = pending.pop()
            require(value.span.source in self.source_identities, "ARGUMENT_SOURCE_IDENTITY")
            if type(value) in (ir.BinaryExpr, ir.ComparisonExpr):
                pending.extend((value.left, value.right))
            elif type(value) is ir.ConditionalExpr:
                pending.extend((value.condition, value.then_branch, value.else_branch))
            elif type(value) is ir.ArrayLiteral:
                pending.extend(value.values)
            elif type(value) is ir.IntervalLiteral:
                pending.extend((value.lower, value.upper))
        checked = ir.check(argument)
        require(checked.effects.is_pure, "EFFECT_NOT_ADMITTED")
        require(checked.denotation is not None, "CLOSED_ARGUMENT_REQUIRED")


class _Executor:
    def __init__(
        self,
        environment: _Environment,
        descriptor: QualifiedCall,
        limits: ModuleExecutionLimits,
        inlining_limits: InliningLimits,
        execution_limits: execution.ExecutionLimits,
        source_calls: bool,
    ):
        self.environment = environment
        self.descriptor = descriptor
        self.limits = limits
        self.inlining_limits = inlining_limits
        self.execution_limits = execution_limits
        self.source_calls = source_calls
        self.steps: list[ModuleExecutionStep] = []
        self.total_inlining = 0
        self.total_execution = 0
        self.active_calls = 0

    def execute(self, bound: _BoundCall) -> ir.Expr:
        if self.active_calls + len(self.steps) >= self.limits.max_calls:
            raise _StopExecution("resource", "MODULE_CALL_LIMIT")
        if bound.depth > self.limits.max_depth:
            raise _StopExecution("resource", "MODULE_CALL_DEPTH_LIMIT")
        self.active_calls += 1
        try:
            arguments: list[ir.Expr] = []
            for argument in bound.arguments:
                arguments.append(self.execute(argument) if type(argument) is _BoundCall else argument)
            if self.total_inlining >= self.limits.max_total_inlining_steps:
                raise _StopExecution("resource", "MODULE_INLINING_STEP_LIMIT")
            if self.total_execution >= self.limits.max_total_execution_steps:
                raise _StopExecution("resource", "MODULE_EXECUTION_STEP_LIMIT")
            inlining = InliningLimits(
                max_steps=min(
                    self.inlining_limits.max_steps,
                    self.limits.max_total_inlining_steps - self.total_inlining,
                ),
                max_depth=self.inlining_limits.max_depth,
                max_inlined_nodes=self.inlining_limits.max_inlined_nodes,
            )
            interpreter_limits = execution.ExecutionLimits(
                max_steps=min(
                    self.execution_limits.max_steps,
                    self.limits.max_total_execution_steps - self.total_execution,
                ),
                max_depth=self.execution_limits.max_depth,
                max_array_elements=self.execution_limits.max_array_elements,
            )
            call = CheckedCall(
                bound.call.function, tuple(arguments), bound.call.parameter_types,
                bound.call.result_type, bound.call.ast_span, bound.call.span,
            )
            charged = 0
            qualified_calls = None
            if self.source_calls:
                def qualified_calls(expression, inliner, depth):
                    nonlocal charged
                    delta = inliner.steps - charged
                    self.total_inlining += delta
                    charged = inliner.steps
                    try:
                        reference, function = self.environment.source_function(
                            bound.artifact, expression,
                        )
                        require(
                            len(expression.arguments) == len(function.parameters),
                            "FUNCTION_ARITY", reference.qualified_name,
                        )
                        source_arguments = tuple(
                            inliner.expression(argument, parameter.type, depth + 1)
                            for argument, parameter in zip(
                                expression.arguments, function.parameters, strict=True,
                            )
                        )
                        descriptor = QualifiedCall(reference, source_arguments)
                        nested = self.environment.bind(
                            descriptor, bound.depth + 1, caller=bound.artifact,
                        )
                        return self.execute(nested)
                    except _StopExecution as error:
                        raise _InlineFailure(error.status, error.code) from error
                    finally:
                        delta = inliner.steps - charged
                        self.total_inlining += delta
                        charged = inliner.steps
                        remaining = max(
                            0, self.limits.max_total_inlining_steps - self.total_inlining,
                        )
                        inliner.limits = InliningLimits(
                            max_steps=min(
                                inliner.limits.max_steps, inliner.steps + remaining,
                            ),
                            max_depth=inliner.limits.max_depth,
                            max_inlined_nodes=inliner.limits.max_inlined_nodes,
                        )

            def current_execution_limits():
                return execution.ExecutionLimits(
                    max_steps=min(
                        interpreter_limits.max_steps,
                        max(
                            0,
                            self.limits.max_total_execution_steps - self.total_execution,
                        ),
                    ),
                    max_depth=interpreter_limits.max_depth,
                    max_array_elements=interpreter_limits.max_array_elements,
                )

            result = execute_call(
                bound.module, call, limits=interpreter_limits, inlining_limits=inlining,
                qualified_calls=qualified_calls,
                execution_limits_provider=current_execution_limits,
            )
            step = ModuleExecutionStep(len(self.steps), bound.depth, bound.reference, result)
            self.steps.append(step)
            self.total_inlining += result.inlining_steps - charged
            if self.total_inlining > self.limits.max_total_inlining_steps:
                raise _StopExecution("resource", "MODULE_INLINING_STEP_LIMIT")
            if result.interpreter_result is not None:
                self.total_execution += result.interpreter_result.steps
            if result.status != "success":
                raise _StopExecution(result.status, result.code or "MODULE_EXECUTION_FAILURE")
            if result.inlined_expression is None:
                raise _StopExecution("failure", "MODULE_IR_REQUIRED")
            return result.inlined_expression
        finally:
            self.active_calls -= 1


def _shape_exceeded(
    descriptor: QualifiedCall,
    limits: ModuleExecutionLimits,
) -> str | None:
    count = 0
    pending = [(descriptor, 1)]
    while pending:
        current, depth = pending.pop()
        count += 1
        if count > limits.max_calls:
            return "MODULE_CALL_LIMIT"
        if depth > limits.max_depth:
            return "MODULE_CALL_DEPTH_LIMIT"
        pending.extend(
            (argument, depth + 1) for argument in current.arguments
            if type(argument) is QualifiedCall
        )
    return None


def _execute(
    resolution: ModuleResolution,
    checked_modules: tuple[CheckedFunctionModule, ...],
    descriptor: QualifiedCall,
    limits: ModuleExecutionLimits | None,
    inlining_limits: InliningLimits | None,
    execution_limits: execution.ExecutionLimits | None,
    source_calls: bool,
) -> ModuleExecutionResult:
    aggregate = DEFAULT_MODULE_EXECUTION_LIMITS if limits is None else limits
    inlining = DEFAULT_INLINING_LIMITS if inlining_limits is None else inlining_limits
    interpreter = execution.DEFAULT_LIMITS if execution_limits is None else execution_limits
    require(type(aggregate) is ModuleExecutionLimits, "MODULE_EXECUTION_LIMIT")
    require(type(inlining) is InliningLimits, "INLINING_LIMIT")
    require(type(interpreter) is execution.ExecutionLimits, "EXECUTION_LIMIT")
    require(type(descriptor) is QualifiedCall, "QUALIFIED_CALL_REQUIRED")
    environment = _Environment(resolution, checked_modules)
    root_artifact, _, _ = environment.reference(descriptor.function)
    descriptor_sha256 = _canonical_digest(descriptor.export())

    def identity(ir_sha256: str | None) -> ModuleExecutionIdentity:
        return ModuleExecutionIdentity(
            resolution.identity, descriptor_sha256, environment.environment_sha256,
            ir_sha256, root_artifact.source_sha256, environment.artifacts,
            tuple(environment.checked[artifact.identity] for artifact in environment.artifacts),
        )

    shape_code = _shape_exceeded(descriptor, aggregate)
    if shape_code is not None:
        return ModuleExecutionResult(
            descriptor, "resource", shape_code, identity(None), aggregate, inlining,
            interpreter, (), None, None,
        )
    bound = environment.bind(descriptor, 1, root=True)
    executor = _Executor(
        environment, descriptor, aggregate, inlining, interpreter, source_calls,
    )
    expression: ir.Expr | None = None
    try:
        expression = executor.execute(bound)
    except _StopExecution as error:
        root_attempted = bool(executor.steps) and executor.steps[-1].depth == 1
        final = executor.steps[-1].result if root_attempted else None
        final_ir = final.inlined_expression if final is not None else None
        return ModuleExecutionResult(
            descriptor, error.status, error.code,
            identity(None if final_ir is None else final.identity.ir_sha256),
            aggregate, inlining, interpreter, tuple(executor.steps), final_ir,
            None if final is None else final.interpreter_result,
        )
    except RecursionError:
        root_attempted = bool(executor.steps) and executor.steps[-1].depth == 1
        final = executor.steps[-1].result if root_attempted else None
        return ModuleExecutionResult(
            descriptor, "resource", "MODULE_CALL_DEPTH_LIMIT", identity(None),
            aggregate, inlining, interpreter, tuple(executor.steps), None,
            None if final is None else final.interpreter_result,
        )
    final = executor.steps[-1].result
    interpreted = final.interpreter_result
    return ModuleExecutionResult(
        descriptor, final.status, final.code, identity(final.identity.ir_sha256),
        aggregate, inlining, interpreter, tuple(executor.steps), expression, interpreted,
    )


def execute_qualified(
    resolution: ModuleResolution,
    checked_modules: tuple[CheckedFunctionModule, ...],
    descriptor: QualifiedCall,
    *,
    limits: ModuleExecutionLimits | None = None,
    inlining_limits: InliningLimits | None = None,
    execution_limits: execution.ExecutionLimits | None = None,
) -> ModuleExecutionResult:
    """Bind and execute one finite programmatic tree with its completed prefix."""

    require(type(descriptor) is QualifiedCall, "QUALIFIED_CALL_REQUIRED")
    require(
        descriptor.descriptor_origin == "programmatic-qualified-composition",
        "QUALIFIED_DESCRIPTOR_ORIGIN",
    )
    return _execute(
        resolution, checked_modules, descriptor, limits, inlining_limits, execution_limits, False,
    )


def execute_source(
    resolution: ModuleResolution,
    checked_modules: tuple[CheckedFunctionModule, ...],
    descriptor: QualifiedCall,
    *,
    limits: ModuleExecutionLimits | None = None,
    inlining_limits: InliningLimits | None = None,
    execution_limits: execution.ExecutionLimits | None = None,
) -> ModuleExecutionResult:
    """Execute a root source function and its explicit qualified imported calls.

    Root arguments remain closed exact IR.  Imported source calls occur inside
    checked function bodies, not as general module-level expression evaluation.
    """

    require(type(descriptor) is QualifiedCall, "QUALIFIED_CALL_REQUIRED")
    require(
        descriptor.descriptor_origin == "programmatic-qualified-composition",
        "QUALIFIED_DESCRIPTOR_ORIGIN",
    )
    require(
        all(type(argument) is not QualifiedCall for argument in descriptor.arguments),
        "SOURCE_ROOT_ARGUMENT",
    )
    sourced = QualifiedCall(
        descriptor.function, descriptor.arguments, descriptor.result_type,
        "source-qualified-composition",
    )
    return _execute(
        resolution, checked_modules, sourced, limits, inlining_limits, execution_limits, True,
    )


__all__ = [
    "DEFAULT_MODULE_EXECUTION_LIMITS", "EXPORT_FORMAT", "ModuleExecutionIdentity",
    "ModuleExecutionLimits", "ModuleExecutionResult", "ModuleExecutionStep",
    "ModuleTraceEvent", "QUALIFIED_FORMAT", "QualifiedArgument", "QualifiedCall",
    "QualifiedFunction", "execute_qualified", "execute_source", "lower_resolved_functions",
]
