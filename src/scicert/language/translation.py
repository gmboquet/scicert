"""Revalidate bounded closed-call, iteration, and qualified-module evidence.

The original closed-call slice remains import-free and retains exact Real/Bool/
difference-Quantity values, pure calls, arithmetic, conditionals, and direct
source ``iterate`` bindings.  A separate module-evidence contract admits only a
finite pure acyclic source closure and its source-qualified or programmatic
qualified execution.  Every retained attempt is rebound with its complete IR,
source maps, traces, values or terminal outcomes, identities, and budgets.

This is translation validation for supplied evidence, not verified compilation,
a general evaluator theorem, semantic preservation for arbitrary programs,
empirical validation, stochastic semantics, or production qualification.
"""
from __future__ import annotations

from dataclasses import dataclass, fields, is_dataclass
from enum import Enum
from fractions import Fraction
import hashlib
import json
from typing import ClassVar, TypeAlias

from scicert.core.errors import VerificationError, require
from scicert.language import execution
from scicert.language import syntax as ast
from scicert.language import typed_ir as ir
from scicert.language.function_execution import (
    DEFAULT_INLINING_LIMITS,
    FunctionExecutionResult,
    InliningLimits,
    execute_binding,
)
from scicert.language.functions import (
    CheckedFunctionModule,
    FunctionCallBinding,
    IterationBinding,
    LoweringError,
    lower_functions,
)
from scicert.language.iteration import (
    DEFAULT_ITERATION_LIMITS,
    IterationLimits,
    IterationResult,
    execute_iteration,
)
from scicert.language.module_execution import (
    DEFAULT_MODULE_EXECUTION_LIMITS,
    ModuleExecutionLimits,
    ModuleExecutionResult,
    QualifiedCall,
    execute_qualified,
    execute_source,
    lower_resolved_functions,
)
from scicert.language.module_iteration import (
    ModuleIterationResult,
    QualifiedIteration,
    execute_module_iteration,
)
from scicert.language.modules import (
    DependencyDeclaration,
    ModuleArtifact,
    ModuleResolution,
    describe_module,
    resolve_modules,
)


TRANSLATION_FORMAT = "scicert-language-translation-evidence/0.2"
RECEIPT_FORMAT = "scicert-language-translation-receipt/0.2"
TranslationExecutionResult: TypeAlias = FunctionExecutionResult | IterationResult


def _digest_bytes(data: bytes) -> str:
    return "sha256:" + hashlib.sha256(data).hexdigest()


def _canonical_digest(value: object) -> str:
    encoded = json.dumps(
        value, sort_keys=True, separators=(",", ":"), ensure_ascii=False,
    ).encode("utf-8")
    return _digest_bytes(encoded)


def _canonical_artifact(value: object) -> object:
    """Canonicalize complete immutable artifacts without unstable ``repr``.

    Unlike the public IR export, this retains every child expression.  Unknown
    objects are rejected instead of acquiring an accidental process-dependent
    identity.  Dataclass type names and every declared field are significant.
    """

    if value is None:
        return {"tag": "none"}
    if type(value) is bool:
        return {"tag": "boolean", "value": value}
    if type(value) is int:
        return {"tag": "integer", "value": str(value)}
    if type(value) is str:
        return {"tag": "string", "value": value}
    if type(value) is bytes:
        return {"tag": "bytes", "utf8_hex": value.hex()}
    if type(value) is Fraction:
        return {
            "tag": "rational", "numerator": str(value.numerator),
            "denominator": str(value.denominator),
        }
    if isinstance(value, Enum):
        return {
            "tag": "enum", "type": f"{type(value).__module__}.{type(value).__qualname__}",
            "value": _canonical_artifact(value.value),
        }
    if type(value) is tuple:
        return {"tag": "tuple", "items": [_canonical_artifact(item) for item in value]}
    if type(value) is frozenset:
        items = [_canonical_artifact(item) for item in value]
        items.sort(key=lambda item: json.dumps(
            item, sort_keys=True, separators=(",", ":"), ensure_ascii=False,
        ))
        return {"tag": "frozenset", "items": items}
    if is_dataclass(value) and not isinstance(value, type):
        return {
            "tag": "dataclass",
            "type": f"{type(value).__module__}.{type(value).__qualname__}",
            "fields": {
                field.name: _canonical_artifact(getattr(value, field.name))
                for field in fields(value)
            },
        }
    raise VerificationError(
        "TRANSLATION_CANONICALIZATION",
        f"unsupported artifact value of type {type(value).__module__}.{type(value).__qualname__}",
    )


def _artifact_digest(value: object) -> str:
    return _canonical_digest(_canonical_artifact(value))


def _limits_export(
    limits: execution.ExecutionLimits, inlining_limits: InliningLimits,
    iteration_limits: IterationLimits | None = None,
) -> dict[str, object]:
    return {
        "execution": limits.export(),
        "inlining": inlining_limits.export(),
        "iteration": None if iteration_limits is None else iteration_limits.export(),
    }


@dataclass(frozen=True, slots=True)
class TranslationStageIdentities:
    """Digests and identities independently derived at each translation stage."""

    source_sha256: str
    language_version: str
    module_path: tuple[str, ...]
    module_version: str
    source_identity_sha256: str
    ast_sha256: str
    environment_sha256: str
    checked_source_map_sha256: str
    execution_plan_sha256: str
    inlined_ir_sha256: str
    inlining_source_map_sha256: str
    execution_result_sha256: str
    claim_root_sha256: str
    iteration_descriptor_sha256: str | None = None
    iteration_steps_sha256: str | None = None
    iteration_ir_sha256: str | None = None
    iteration_source_maps_sha256: str | None = None
    iteration_traces_sha256: str | None = None
    iteration_values_sha256: str | None = None

    identity_basis: ClassVar[str] = "canonical-complete-artifacts-and-original-source-bytes"

    def _base_export(self) -> dict[str, object]:
        return {
            "source_sha256": self.source_sha256,
            "language_version": self.language_version,
            "module_path": list(self.module_path),
            "module_version": self.module_version,
            "source_identity_sha256": self.source_identity_sha256,
            "ast_sha256": self.ast_sha256,
            "environment_sha256": self.environment_sha256,
            "checked_source_map_sha256": self.checked_source_map_sha256,
            "execution_plan_sha256": self.execution_plan_sha256,
            "inlined_ir_sha256": self.inlined_ir_sha256,
            "inlining_source_map_sha256": self.inlining_source_map_sha256,
            "execution_result_sha256": self.execution_result_sha256,
            "iteration_descriptor_sha256": self.iteration_descriptor_sha256,
            "iteration_steps_sha256": self.iteration_steps_sha256,
            "iteration_ir_sha256": self.iteration_ir_sha256,
            "iteration_source_maps_sha256": self.iteration_source_maps_sha256,
            "iteration_traces_sha256": self.iteration_traces_sha256,
            "iteration_values_sha256": self.iteration_values_sha256,
        }

    def export(self) -> dict[str, object]:
        result = self._base_export()
        result.update({
            "claim_root_sha256": self.claim_root_sha256,
            "identity_basis": self.identity_basis,
            "environment_digest_encoding": "canonical-checked-function-module-export-json",
            "inlined_ir_digest_encoding": "canonical-complete-dataclass-tree-json",
            "iteration_identity_encoding": "descriptor-and-every-complete-attempt",
        })
        return result


def _claim_root(
    base: dict[str, object], binding_name: str,
    limits: execution.ExecutionLimits, inlining_limits: InliningLimits,
    iteration_limits: IterationLimits | None, outcome_status: str,
) -> str:
    iteration = iteration_limits is not None
    return _canonical_digest({
        "format": TRANSLATION_FORMAT,
        "binding_name": binding_name,
        "stages": base,
        "limits": _limits_export(limits, inlining_limits, iteration_limits),
        "scope": {
            "single_module": True,
            "imports_admitted": False,
            "successful_closed_pure_function_call": not iteration,
            "iteration_outcome_status": outcome_status if iteration else None,
            "successful_source_fixed_count_iteration": iteration and outcome_status == "success",
            "failed_source_fixed_count_iteration": iteration and outcome_status == "failure",
            "resource_source_fixed_count_iteration": iteration and outcome_status == "resource",
            "programmatic_iteration_descriptors_admitted": False,
            "general_loop_translation_admitted": False,
            "value_sorts": ["scalar", "boolean", "difference-quantity"],
        },
    })


def _checked_binding(
    module: CheckedFunctionModule, name: str,
) -> FunctionCallBinding | IterationBinding:
    matches = [binding for binding in module.bindings if binding.name == name]
    require(
        len(matches) == 1 and type(matches[0]) in (FunctionCallBinding, IterationBinding),
        "UNSUPPORTED_TRANSLATION_BINDING",
        "translation validation requires one named pure call or source iteration binding",
    )
    return matches[0]


def _checked_call(module: CheckedFunctionModule, name: str) -> FunctionCallBinding:
    binding = _checked_binding(module, name)
    require(type(binding) is FunctionCallBinding, "UNSUPPORTED_TRANSLATION_BINDING")
    return binding


def _checked_iteration(module: CheckedFunctionModule, name: str) -> IterationBinding:
    binding = _checked_binding(module, name)
    require(type(binding) is IterationBinding, "UNSUPPORTED_TRANSLATION_BINDING")
    require(
        binding.iteration.descriptor_origin == "source-iterate",
        "UNSUPPORTED_TRANSLATION_ITERATION_ORIGIN",
        "only direct source-level iteration descriptors are admitted",
    )
    return binding


def _denotation_agrees(expression: ir.Expr, result: execution.ExecutionResult) -> bool:
    """Compare the independent execution value with the exact IR denotation."""

    if result.status != "success" or result.value is None:
        return False
    denotation = ir.denote(expression)
    if denotation is None:
        return False
    value = result.value
    if denotation.sort == "rational":
        return type(value) is execution.ScalarValue and denotation.value == value.value
    if denotation.sort == "boolean":
        return type(value) is execution.BooleanValue and denotation.value == value.value
    if denotation.sort == "quantity" and type(denotation.value) is ir.ReferenceQuantity:
        reference = denotation.value
        return (
            type(value) is execution.QuantityValue
            and reference.measure_type == value.measure_type
            and reference.value == value.reference_value
        )
    return False


def _require_iteration_outcome(
    result: IterationResult, descriptor: object,
) -> None:
    """Require exactly the public driver's successful or terminal history."""

    require(
        result.status in ("success", "failure", "resource")
        and result.function == descriptor.function and result.count == descriptor.count,
        "TRANSLATION_ITERATION_OUTCOME_MISMATCH",
    )
    steps = result.steps
    if result.status == "success":
        require(
            len(steps) == descriptor.count + 1
            and result.attempted_iterations == descriptor.count
            and result.completed_iterations == descriptor.count,
            "TRANSLATION_ITERATION_STEPS_MISMATCH",
            "successful iteration requires the initial and every requested attempt",
        )
    else:
        require(result.value is None, "TRANSLATION_ITERATION_OUTCOME_MISMATCH")
        if not steps:
            require(
                result.status == "resource" and result.code == "ITERATION_LIMIT"
                and descriptor.count > result.limits.max_iterations
                and result.attempted_iterations == result.completed_iterations == 0,
                "TRANSLATION_ITERATION_OUTCOME_MISMATCH",
                "only count-budget rejection may have no attempted terminal step",
            )
            return
        require(
            len(steps) <= descriptor.count + 1
            and result.attempted_iterations == len(steps) - 1
            and result.completed_iterations == len(steps) - 2
            and steps[-1].status == result.status and steps[-1].code == result.code,
            "TRANSLATION_ITERATION_OUTCOME_MISMATCH",
            "terminal failure/resource must be the final retained attempt",
        )
    for index, step in enumerate(steps):
        require(
            step.iteration == index and step.function == descriptor.function,
            "TRANSLATION_ITERATION_STEPS_MISMATCH",
        )
        successful_step = result.status == "success" or index < len(steps) - 1
        if successful_step:
            require(
                step.status == "success" and step.inlined_expression is not None
                and step.interpreter_result is not None and step.value is not None
                and bool(step.trace) and step.trace[-1].outcome == "success",
                "TRANSLATION_ITERATION_STEPS_MISMATCH",
                "each pre-terminal attempt requires IR, interpreter, value, and trace",
            )
            require(
                _denotation_agrees(step.inlined_expression, step.interpreter_result),
                "TRANSLATION_DENOTATION_MISMATCH",
                f"iteration attempt {step.iteration} disagrees with its typed-IR denotation",
            )
            continue
        require(
            step.value is None and step.code is not None,
            "TRANSLATION_ITERATION_OUTCOME_MISMATCH",
        )
        if step.interpreter_result is None:
            require(
                not step.trace,
                "TRANSLATION_ITERATION_TRACE_MISMATCH",
                "an early terminal outcome must retain an explicitly empty trace",
            )
        else:
            require(
                step.inlined_expression is not None and bool(step.trace)
                and step.interpreter_result.status == step.status
                and step.interpreter_result.code == step.code
                and step.trace[-1].outcome == step.status
                and step.trace[-1].code == step.code,
                "TRANSLATION_ITERATION_TRACE_MISMATCH",
                "an interpreter terminal outcome requires its complete terminal trace",
            )


def _iteration_parts(result: IterationResult) -> dict[str, object]:
    return {
        "ir": tuple(step.inlined_expression for step in result.steps),
        "source_maps": tuple(step.source_map for step in result.steps),
        "traces": tuple(step.trace for step in result.steps),
        "values": tuple(
            step.value if step.status == "success" else (step.status, step.code)
            for step in result.steps
        ),
    }


def _iteration_digests(result: IterationResult) -> dict[str, str]:
    parts = _iteration_parts(result)
    return {
        "steps": _artifact_digest(result.steps),
        "ir": _artifact_digest(parts["ir"]),
        "source_maps": _artifact_digest(parts["source_maps"]),
        "traces": _artifact_digest(parts["traces"]),
        "values": _artifact_digest(parts["values"]),
    }


@dataclass(frozen=True, slots=True)
class TranslationEvidence:
    """Complete artifacts whose acceptance still requires full recomputation."""

    source_bytes: bytes
    binding_name: str
    limits: execution.ExecutionLimits
    inlining_limits: InliningLimits
    ast_module: ast.Module
    checked_module: CheckedFunctionModule
    execution_result: TranslationExecutionResult
    identities: TranslationStageIdentities
    iteration_limits: IterationLimits | None = None

    def export(self) -> dict[str, object]:
        result = self.execution_result
        document = {
            "format": TRANSLATION_FORMAT,
            "binding_name": self.binding_name,
            "source": {
                "raw_utf8_hex": self.source_bytes.hex(),
                "byte_length": len(self.source_bytes),
                "sha256": _digest_bytes(self.source_bytes),
            },
            "limits": _limits_export(self.limits, self.inlining_limits, self.iteration_limits),
            "ast": _canonical_artifact(self.ast_module),
            "checked_environment": self.checked_module.export(),
            "checked_source_map": [entry.export() for entry in self.checked_module.source_map],
            "execution_result": result.export(),
            "identities": self.identities.export(),
            "validation_receipt": False,
            "compilation_performed": False,
            "verified_compilation_established": False,
            "general_semantic_preservation_established": False,
            "empirical_validity_established": False,
            "qualification_established": False,
        }
        if type(result) is FunctionExecutionResult:
            expression = result.inlined_expression
            require(expression is not None, "TRANSLATION_INLINED_IR_MISMATCH")
            call = _checked_call(self.checked_module, self.binding_name)
            document.update({
                "binding_kind": "pure-function-call",
                "execution_plan": call.call.export(),
                "inlined_ir": _canonical_artifact(expression),
                "inlining_source_map": [entry.export() for entry in result.source_map],
            })
            return document
        require(type(result) is IterationResult, "TRANSLATION_EXECUTION_RESULT_MISMATCH")
        binding = _checked_iteration(self.checked_module, self.binding_name)
        parts = _iteration_parts(result)
        document.update({
            "binding_kind": "source-fixed-count-iteration",
            "execution_plan": binding.export(),
            "iteration_descriptor": _canonical_artifact(binding.iteration),
            "iteration_steps": [_canonical_artifact(step) for step in result.steps],
            "iteration_ir": [_canonical_artifact(value) for value in parts["ir"]],
            "iteration_source_maps": _canonical_artifact(parts["source_maps"]),
            "iteration_traces": _canonical_artifact(parts["traces"]),
            "iteration_values_or_outcomes": _canonical_artifact(parts["values"]),
            "iteration_terminal_outcome": {
                "status": result.status,
                "code": result.code,
                "attempted_iterations": result.attempted_iterations,
                "completed_iterations": result.completed_iterations,
                "attempts_retained": len(result.steps),
            },
        })
        return document


@dataclass(frozen=True, slots=True)
class TranslationValidationReceipt:
    """A fresh receipt emitted only after complete independent revalidation."""

    binding_name: str
    claim_root_sha256: str
    source_sha256: str
    environment_sha256: str
    inlined_ir_sha256: str
    execution_result_sha256: str
    iteration_count: int | None = None
    iteration_steps_sha256: str | None = None
    iteration_status: str | None = None
    iteration_code: str | None = None
    attempted_iterations: int | None = None
    completed_iterations: int | None = None

    def export(self) -> dict[str, object]:
        iteration = self.iteration_count is not None
        terminal = iteration and self.iteration_status != "success"
        return {
            "format": RECEIPT_FORMAT,
            "binding_name": self.binding_name,
            "binding_kind": "source-fixed-count-iteration" if iteration else "pure-function-call",
            "claim_root_sha256": self.claim_root_sha256,
            "source_sha256": self.source_sha256,
            "environment_sha256": self.environment_sha256,
            "inlined_ir_sha256": self.inlined_ir_sha256,
            "execution_result_sha256": self.execution_result_sha256,
            "iteration_count": self.iteration_count,
            "iteration_steps_sha256": self.iteration_steps_sha256,
            "iteration_terminal_status": self.iteration_status,
            "iteration_terminal_code": self.iteration_code,
            "attempted_iterations": self.attempted_iterations,
            "completed_iterations": self.completed_iterations,
            "translation_validation_established": True,
            "translation_validation_scope": (
                f"this-{self.iteration_status}-source-fixed-count-iteration-evidence" if iteration
                else "this-single-successful-closed-pure-call-evidence"
            ),
            "iteration_execution_succeeded": (
                self.iteration_status == "success" if iteration else None
            ),
            "failed_or_resource_iteration_validated": terminal,
            "denotation_execution_agreement_established": True,
            "denotation_agreement_scope": "successful-attempts-only",
            "every_admitted_iteration_attempt_validated": iteration,
            "terminal_trace_evidence_rebound": iteration,
            "original_source_recomputed": True,
            "all_supplied_artifacts_compared": True,
            "single_module_only": True,
            "imports_out_of_scope": True,
            "programmatic_iteration_descriptors_out_of_scope": True,
            "unsupported_iteration_outcomes_out_of_scope": True,
            "general_loop_translation_out_of_scope": True,
            "stochastic_semantics_established": False,
            "compilation_performed": False,
            "verified_compilation_established": False,
            "general_semantic_preservation_established": False,
            "empirical_validity_established": False,
            "qualification_established": False,
            "production_qualification_established": False,
            "full_w38_established": False,
            "full_w39_lang03_established": False,
            "full_w40_established": False,
            "full_w48_established": False,
        }


def _recompute(
    source_bytes: bytes, binding_name: str,
    limits: execution.ExecutionLimits, inlining_limits: InliningLimits,
    iteration_limits: IterationLimits | None = None,
) -> tuple[ast.Module, CheckedFunctionModule, TranslationExecutionResult, TranslationStageIdentities]:
    require(type(source_bytes) is bytes, "TRANSLATION_SOURCE_BYTES", "original source must be bytes")
    require(
        type(binding_name) is str and bool(binding_name),
        "TRANSLATION_BINDING_NAME", "a nonempty translation binding name is required",
    )
    require(type(limits) is execution.ExecutionLimits, "TRANSLATION_EXECUTION_LIMITS")
    require(type(inlining_limits) is InliningLimits, "TRANSLATION_INLINING_LIMITS")
    if iteration_limits is not None:
        require(type(iteration_limits) is IterationLimits, "TRANSLATION_ITERATION_LIMITS")
    try:
        parsed = ast.parse_module(source_bytes)
    except (ast.ParseError, UnicodeError, ValueError) as error:
        raise VerificationError(
            "TRANSLATION_PARSE_FAILED", f"original source could not be reparsed: {error}",
        ) from error
    require(
        not parsed.imports,
        "UNSUPPORTED_TRANSLATION_IMPORTS",
        "translation validation is limited to a single module without imports",
    )
    try:
        checked = lower_functions(parsed)
    except (LoweringError, VerificationError, ValueError) as error:
        raise VerificationError(
            "TRANSLATION_LOWERING_FAILED", f"original source could not be lowered: {error}",
        ) from error
    binding = _checked_binding(checked, binding_name)
    iteration_budget = iteration_limits
    if type(binding) is FunctionCallBinding:
        require(
            iteration_limits is None,
            "TRANSLATION_ITERATION_LIMITS",
            "iteration budgets are only valid for source iteration bindings",
        )
        result: TranslationExecutionResult = execute_binding(
            checked, binding_name, limits=limits, inlining_limits=inlining_limits,
        )
        if result.status != "success" or result.inlined_expression is None or result.interpreter_result is None:
            code = "UNSUPPORTED_TRANSLATION_PROGRAM" if result.status == "unsupported" else "TRANSLATION_EXECUTION_FAILED"
            raise VerificationError(
                code,
                f"named call did not execute successfully: status={result.status}, code={result.code}",
            )
        require(
            _denotation_agrees(result.inlined_expression, result.interpreter_result),
            "TRANSLATION_DENOTATION_MISMATCH",
            "the independent interpreter result does not equal the typed-IR denotation",
        )
        execution_plan = {
            "binding": binding.export(),
            "limits": _limits_export(limits, inlining_limits),
        }
        iteration_descriptor_sha256 = None
        iteration_digests = None
        final_ir = result.inlined_expression
        final_source_map = result.source_map
    else:
        descriptor = _checked_iteration(checked, binding_name).iteration
        if iteration_budget is None:
            iteration_budget = DEFAULT_ITERATION_LIMITS
        iteration_result = execute_iteration(
            checked, descriptor, limits=limits, inlining_limits=inlining_limits,
            iteration_limits=iteration_budget,
        )
        result = iteration_result
        require(
            iteration_result.status != "unsupported",
            "UNSUPPORTED_TRANSLATION_PROGRAM",
            f"unsupported source iteration outcome: {iteration_result.code}",
        )
        _require_iteration_outcome(iteration_result, descriptor)
        execution_plan = {
            "binding": binding.export(),
            "descriptor": _canonical_artifact(descriptor),
            "limits": _limits_export(limits, inlining_limits, iteration_budget),
        }
        iteration_descriptor_sha256 = _artifact_digest(descriptor)
        iteration_digests = _iteration_digests(iteration_result)
        final_ir = (
            iteration_result.steps[-1].inlined_expression
            if iteration_result.steps else None
        )
        final_source_map = (
            iteration_result.steps[-1].source_map if iteration_result.steps else ()
        )
    environment = checked.export()
    environment_sha256 = _canonical_digest(environment)
    require(
        result.identity.environment_sha256 == environment_sha256,
        "TRANSLATION_ENVIRONMENT_MISMATCH",
        "execution environment identity is not the canonical checked-module digest",
    )
    if type(result) is IterationResult:
        require(
            all(step.identity.environment_sha256 == environment_sha256 for step in result.steps),
            "TRANSLATION_ENVIRONMENT_MISMATCH",
            "an iteration attempt has a different checked-environment identity",
        )
    base = {
        "source_sha256": _digest_bytes(source_bytes),
        "language_version": parsed.language_version,
        "module_path": list(parsed.module.path),
        "module_version": parsed.module.version,
        "source_identity_sha256": _artifact_digest(parsed.source),
        "ast_sha256": _artifact_digest(parsed),
        "environment_sha256": environment_sha256,
        "checked_source_map_sha256": _canonical_digest(
            [entry.export() for entry in checked.source_map],
        ),
        "execution_plan_sha256": _canonical_digest(execution_plan),
        "inlined_ir_sha256": _artifact_digest(final_ir),
        "inlining_source_map_sha256": _canonical_digest(
            [entry.export() for entry in final_source_map],
        ),
        "execution_result_sha256": _canonical_digest(result.export()),
        "iteration_descriptor_sha256": iteration_descriptor_sha256,
        "iteration_steps_sha256": None if iteration_digests is None else iteration_digests["steps"],
        "iteration_ir_sha256": None if iteration_digests is None else iteration_digests["ir"],
        "iteration_source_maps_sha256": None if iteration_digests is None else iteration_digests["source_maps"],
        "iteration_traces_sha256": None if iteration_digests is None else iteration_digests["traces"],
        "iteration_values_sha256": None if iteration_digests is None else iteration_digests["values"],
    }
    identities = TranslationStageIdentities(
        source_sha256=base["source_sha256"],
        language_version=parsed.language_version,
        module_path=parsed.module.path,
        module_version=parsed.module.version,
        source_identity_sha256=base["source_identity_sha256"],
        ast_sha256=base["ast_sha256"],
        environment_sha256=environment_sha256,
        checked_source_map_sha256=base["checked_source_map_sha256"],
        execution_plan_sha256=base["execution_plan_sha256"],
        inlined_ir_sha256=base["inlined_ir_sha256"],
        inlining_source_map_sha256=base["inlining_source_map_sha256"],
        execution_result_sha256=base["execution_result_sha256"],
        claim_root_sha256=_claim_root(
            base, binding_name, limits, inlining_limits, iteration_budget, result.status,
        ),
        iteration_descriptor_sha256=iteration_descriptor_sha256,
        iteration_steps_sha256=base["iteration_steps_sha256"],
        iteration_ir_sha256=base["iteration_ir_sha256"],
        iteration_source_maps_sha256=base["iteration_source_maps_sha256"],
        iteration_traces_sha256=base["iteration_traces_sha256"],
        iteration_values_sha256=base["iteration_values_sha256"],
    )
    return parsed, checked, result, identities


def build_translation(
    source_bytes: bytes, binding_name: str, *,
    limits: execution.ExecutionLimits | None = None,
    inlining_limits: InliningLimits | None = None,
    iteration_limits: IterationLimits | None = None,
) -> TranslationEvidence:
    """Build evidence through the public pipeline without asserting validity."""

    execution_limits = execution.DEFAULT_LIMITS if limits is None else limits
    inlining_budget = DEFAULT_INLINING_LIMITS if inlining_limits is None else inlining_limits
    parsed, checked, result, identities = _recompute(
        source_bytes, binding_name, execution_limits, inlining_budget, iteration_limits,
    )
    normalized_iteration_limits = result.limits if type(result) is IterationResult else None
    return TranslationEvidence(
        source_bytes, binding_name, execution_limits, inlining_budget,
        parsed, checked, result, identities, normalized_iteration_limits,
    )


def _mismatch(
    condition: bool, code: str,
    message: str = "supplied evidence differs from independent recomputation",
) -> None:
    require(condition, code, message)


def _validate_iteration(
    evidence: TranslationEvidence, checked: CheckedFunctionModule,
    result: IterationResult, fresh: TranslationStageIdentities,
) -> None:
    supplied = evidence.identities
    supplied_result = evidence.execution_result
    require(type(supplied_result) is IterationResult, "TRANSLATION_EXECUTION_RESULT_MISMATCH")
    supplied_descriptor = _checked_iteration(
        evidence.checked_module, evidence.binding_name,
    ).iteration
    fresh_descriptor = _checked_iteration(checked, evidence.binding_name).iteration
    _mismatch(
        _canonical_artifact(supplied_descriptor) == _canonical_artifact(fresh_descriptor)
        and supplied.iteration_descriptor_sha256 == fresh.iteration_descriptor_sha256,
        "TRANSLATION_ITERATION_DESCRIPTOR_MISMATCH",
        "iteration function, count, initial value, type, unit, or spans differ",
    )
    _mismatch(
        len(supplied_result.steps) == len(result.steps)
        and supplied_result.count == result.count,
        "TRANSLATION_ITERATION_STEPS_MISMATCH",
        "an admitted attempt was omitted or an attempt was added after termination",
    )
    _mismatch(
        supplied_result.status == result.status and supplied_result.code == result.code
        and tuple((step.status, step.code) for step in supplied_result.steps)
        == tuple((step.status, step.code) for step in result.steps)
        and tuple(step.iteration for step in supplied_result.steps)
        == tuple(step.iteration for step in result.steps),
        "TRANSLATION_ITERATION_OUTCOME_MISMATCH",
        "terminal status, outcome code, or per-attempt outcomes differ from recomputation",
    )
    supplied_parts = _iteration_parts(supplied_result)
    fresh_parts = _iteration_parts(result)
    for key, field, code, message in (
        ("ir", "iteration_ir_sha256", "TRANSLATION_ITERATION_IR_MISMATCH",
         "a per-attempt complete IR tree differs from recomputation"),
        ("source_maps", "iteration_source_maps_sha256", "TRANSLATION_ITERATION_SOURCE_MAP_MISMATCH",
         "a per-attempt source map differs from recomputation"),
        ("traces", "iteration_traces_sha256", "TRANSLATION_ITERATION_TRACE_MISMATCH",
         "a per-attempt interpreter trace differs from recomputation"),
        ("values", "iteration_values_sha256", "TRANSLATION_ITERATION_VALUE_MISMATCH",
         "an initial or per-attempt value differs from recomputation"),
    ):
        _mismatch(
            _canonical_artifact(supplied_parts[key]) == _canonical_artifact(fresh_parts[key])
            and getattr(supplied, field) == getattr(fresh, field),
            code, message,
        )
    _mismatch(
        _canonical_artifact(supplied_result.steps) == _canonical_artifact(result.steps)
        and supplied.iteration_steps_sha256 == fresh.iteration_steps_sha256,
        "TRANSLATION_ITERATION_STEPS_MISMATCH",
        "complete per-attempt evidence differs from recomputation",
    )


def validate_translation(evidence: TranslationEvidence) -> TranslationValidationReceipt:
    """Recompute all stages and reject forged, stale, or rebound evidence.

    No status, verdict, digest, source identity, or execution value supplied by
    the caller is authoritative.  Even a self-consistent modified artifact is
    compared with the artifact freshly derived from the original bytes.
    """

    require(type(evidence) is TranslationEvidence, "TRANSLATION_EVIDENCE_REQUIRED")
    supplied = evidence.identities
    require(type(supplied) is TranslationStageIdentities, "TRANSLATION_STAGE_IDENTITIES_REQUIRED")
    if type(evidence.execution_result) is IterationResult:
        require(type(evidence.iteration_limits) is IterationLimits, "TRANSLATION_ITERATION_LIMITS")
    else:
        require(evidence.iteration_limits is None, "TRANSLATION_ITERATION_LIMITS")
    parsed, checked, result, fresh = _recompute(
        evidence.source_bytes, evidence.binding_name,
        evidence.limits, evidence.inlining_limits, evidence.iteration_limits,
    )
    _mismatch(
        supplied.source_sha256 == fresh.source_sha256,
        "TRANSLATION_SOURCE_MISMATCH", "original-source digest differs from recomputation",
    )
    _mismatch(
        supplied.language_version == fresh.language_version
        and supplied.module_path == fresh.module_path
        and supplied.module_version == fresh.module_version
        and supplied.source_identity_sha256 == fresh.source_identity_sha256,
        "TRANSLATION_MODULE_IDENTITY_MISMATCH", "module or source identity differs from recomputation",
    )
    _mismatch(
        _canonical_artifact(evidence.ast_module) == _canonical_artifact(parsed)
        and supplied.ast_sha256 == fresh.ast_sha256,
        "TRANSLATION_AST_MISMATCH", "full parsed AST differs from recomputation",
    )
    _mismatch(
        evidence.checked_module.source_map == checked.source_map
        and supplied.checked_source_map_sha256 == fresh.checked_source_map_sha256,
        "TRANSLATION_CHECKED_SOURCE_MAP_MISMATCH", "checked source map differs from recomputation",
    )
    _mismatch(
        supplied.execution_plan_sha256 == fresh.execution_plan_sha256,
        "TRANSLATION_EXECUTION_PLAN_MISMATCH", "checked execution plan or limits differ from recomputation",
    )
    if type(result) is IterationResult:
        _validate_iteration(evidence, checked, result, fresh)
    else:
        require(
            type(result) is FunctionExecutionResult,
            "TRANSLATION_EXECUTION_RESULT_MISMATCH",
        )
        supplied_ir = evidence.execution_result.inlined_expression
        _mismatch(
            supplied_ir is not None and result.inlined_expression is not None
            and _canonical_artifact(supplied_ir) == _canonical_artifact(result.inlined_expression)
            and supplied.inlined_ir_sha256 == fresh.inlined_ir_sha256,
            "TRANSLATION_INLINED_IR_MISMATCH", "complete inlined typed IR differs from recomputation",
        )
        _mismatch(
            evidence.execution_result.source_map == result.source_map
            and supplied.inlining_source_map_sha256 == fresh.inlining_source_map_sha256,
            "TRANSLATION_INLINING_SOURCE_MAP_MISMATCH", "inlining source map differs from recomputation",
        )
    _mismatch(
        evidence.checked_module.export() == checked.export()
        and _canonical_artifact(evidence.checked_module) == _canonical_artifact(checked)
        and supplied.environment_sha256 == fresh.environment_sha256,
        "TRANSLATION_ENVIRONMENT_MISMATCH", "checked module or environment differs from recomputation",
    )
    _mismatch(
        type(evidence.execution_result) is type(result)
        and evidence.execution_result.export() == result.export()
        and _canonical_artifact(evidence.execution_result) == _canonical_artifact(result)
        and supplied.execution_result_sha256 == fresh.execution_result_sha256,
        "TRANSLATION_EXECUTION_RESULT_MISMATCH", "execution status, value, trace, or identity differs",
    )
    _mismatch(
        supplied.claim_root_sha256 == fresh.claim_root_sha256,
        "TRANSLATION_CLAIM_ROOT_MISMATCH", "common translation claim root differs from recomputation",
    )
    iteration = result if type(result) is IterationResult else None
    return TranslationValidationReceipt(
        evidence.binding_name, fresh.claim_root_sha256, fresh.source_sha256,
        fresh.environment_sha256, fresh.inlined_ir_sha256, fresh.execution_result_sha256,
        iteration.count if iteration is not None else None,
        fresh.iteration_steps_sha256,
        iteration.status if iteration is not None else None,
        iteration.code if iteration is not None else None,
        iteration.attempted_iterations if iteration is not None else None,
        iteration.completed_iterations if iteration is not None else None,
    )


MODULE_TRANSLATION_FORMAT = "scicert-language-module-translation-evidence/0.1"
MODULE_RECEIPT_FORMAT = "scicert-language-module-translation-receipt/0.1"


@dataclass(frozen=True, slots=True)
class ModuleTranslationStageIdentities:
    """Independent identities for a finite source-qualified call closure."""

    source_bytes_sha256: tuple[str, ...]
    ast_modules_sha256: str
    module_artifacts_sha256: str
    resolution_sha256: str
    resolution_artifact_sha256: str
    checked_modules_sha256: str
    root_descriptor_sha256: str
    execution_result_sha256: str
    execution_steps_sha256: str
    execution_source_maps_sha256: str
    execution_traces_sha256: str
    execution_values_sha256: str
    claim_root_sha256: str

    identity_basis: ClassVar[str] = "canonical-complete-module-artifacts-and-original-source-bytes"

    def export(self) -> dict[str, object]:
        return {
            "source_bytes_sha256": list(self.source_bytes_sha256),
            "ast_modules_sha256": self.ast_modules_sha256,
            "module_artifacts_sha256": self.module_artifacts_sha256,
            "resolution_sha256": self.resolution_sha256,
            "resolution_artifact_sha256": self.resolution_artifact_sha256,
            "checked_modules_sha256": self.checked_modules_sha256,
            "root_descriptor_sha256": self.root_descriptor_sha256,
            "execution_result_sha256": self.execution_result_sha256,
            "execution_steps_sha256": self.execution_steps_sha256,
            "execution_source_maps_sha256": self.execution_source_maps_sha256,
            "execution_traces_sha256": self.execution_traces_sha256,
            "execution_values_sha256": self.execution_values_sha256,
            "claim_root_sha256": self.claim_root_sha256,
            "identity_basis": self.identity_basis,
        }


def _module_execution_parts(result: ModuleExecutionResult) -> dict[str, object]:
    return {
        "steps": result.steps,
        "source_maps": tuple(step.result.source_map for step in result.steps),
        "traces": result.trace,
        "values": tuple(
            step.result.value if step.result.status == "success"
            else (step.result.status, step.result.code)
            for step in result.steps
        ),
    }


def _module_claim_root(
    base: dict[str, object], source_calls: bool,
    limits: ModuleExecutionLimits, inlining_limits: InliningLimits,
    execution_limits: execution.ExecutionLimits, outcome_status: str,
) -> str:
    return _canonical_digest({
        "format": MODULE_TRANSLATION_FORMAT,
        "mode": "source-qualified" if source_calls else "programmatic-qualified",
        "stages": base,
        "limits": {
            "module_execution": limits.export(),
            "inlining": inlining_limits.export(),
            "execution": execution_limits.export(),
        },
        "scope": {
            "finite_pure_acyclic_admitted_calls": True,
            "source_qualified_calls": source_calls,
            "programmatic_qualified_calls": not source_calls,
            "outcome_status": outcome_status,
            "general_evaluator_or_compiler_theorem": False,
            "stochastic_semantics": False,
            "empirical_validity": False,
            "production_qualification": False,
        },
    })


def _parse_module_sources(source_bytes: tuple[bytes, ...]) -> tuple[ast.Module, ...]:
    require(
        type(source_bytes) is tuple and bool(source_bytes)
        and all(type(item) is bytes for item in source_bytes),
        "MODULE_TRANSLATION_SOURCE_BYTES",
        "every original module source must be supplied as bytes",
    )
    parsed: list[ast.Module] = []
    for raw in source_bytes:
        try:
            parsed.append(ast.parse_module(raw))
        except (ast.ParseError, UnicodeError, ValueError) as error:
            raise VerificationError(
                "MODULE_TRANSLATION_PARSE_FAILED",
                f"an original module source could not be reparsed: {error}",
            ) from error
    ordered = tuple(sorted(parsed, key=lambda item: (item.module.path, item.module.version)))
    keys = [(item.module.path, item.module.version) for item in ordered]
    require(len(keys) == len(set(keys)), "MODULE_TRANSLATION_DUPLICATE_MODULE")
    paths = [item.module.path for item in ordered]
    require(len(paths) == len(set(paths)), "MODULE_TRANSLATION_VERSION_CONFLICT")
    return ordered


def _describe_source_closure(
    parsed_modules: tuple[ast.Module, ...],
) -> tuple[ModuleArtifact, ...]:
    by_key = {(item.module.path, item.module.version): item for item in parsed_modules}
    artifacts: dict[tuple[tuple[str, ...], str], ModuleArtifact] = {}
    active: list[tuple[tuple[str, ...], str]] = []

    def visit(module: ast.Module) -> ModuleArtifact:
        key = module.module.path, module.module.version
        if key in artifacts:
            return artifacts[key]
        require(key not in active, "MODULE_TRANSLATION_CYCLE", ".".join(module.module.path))
        active.append(key)
        dependencies: list[ModuleArtifact] = []
        for declaration in module.imports:
            imported_key = declaration.path, declaration.version
            imported = by_key.get(imported_key)
            require(
                imported is not None, "MODULE_TRANSLATION_MISSING_MODULE",
                f"{'.'.join(declaration.path)}@{declaration.version}",
            )
            dependencies.append(visit(imported))
        active.pop()
        artifact = describe_module(module, supplied_modules=tuple(dependencies))
        artifacts[key] = artifact
        return artifact

    for parsed in parsed_modules:
        visit(parsed)
    return tuple(artifacts[(item.module.path, item.module.version)] for item in parsed_modules)


def _require_ir_span(span: ir.SourceSpan, sources: dict[str, bytes]) -> None:
    raw = sources.get(span.source)
    require(raw is not None, "MODULE_TRANSLATION_UNKNOWN_SOURCE")
    require(
        0 <= span.start <= span.end <= len(raw),
        "MODULE_TRANSLATION_SOURCE_SPAN",
        "an IR or trace span is outside its identified original source bytes",
    )


def _require_ir_sources(value: object, sources: dict[str, bytes]) -> None:
    if type(value) is ir.SourceSpan:
        _require_ir_span(value, sources)
        return
    if type(value) is tuple:
        for item in value:
            _require_ir_sources(item, sources)
        return
    if is_dataclass(value) and not isinstance(value, type):
        for field in fields(value):
            _require_ir_sources(getattr(value, field.name), sources)


def _require_ast_span(span: ast.Span, raw: bytes) -> None:
    require(
        0 <= span.start.byte_offset <= span.end.byte_offset <= len(raw),
        "MODULE_TRANSLATION_SOURCE_SPAN",
        "a source-map AST span is outside its caller's original source bytes",
    )


def _require_module_execution_result(
    result: ModuleExecutionResult, resolution: ModuleResolution,
    checked_modules: tuple[CheckedFunctionModule, ...], *, source_calls: bool,
) -> None:
    """Check fresh driver shape before comparing any supplied evidence."""

    expected_origin = (
        "source-qualified-composition" if source_calls
        else "programmatic-qualified-composition"
    )
    require(
        result.status in ("success", "failure", "resource")
        and result.call.descriptor_origin == expected_origin,
        "MODULE_TRANSLATION_OUTCOME",
    )
    require(
        result.identity.resolution_sha256 == resolution.identity
        and result.identity.modules == resolution.modules
        and result.identity.checked_modules == checked_modules,
        "MODULE_TRANSLATION_ENVIRONMENT",
    )
    artifacts = {artifact.identity: artifact for artifact in resolution.modules}
    sources = {artifact.source_sha256: artifact.module.source.raw for artifact in resolution.modules}
    checked = {
        (item.module_path, item.module_version): item for item in checked_modules
    }
    require(
        result.inlining_steps <= result.limits.max_total_inlining_steps
        and result.execution_steps <= result.limits.max_total_execution_steps
        and len(result.steps) <= result.limits.max_calls,
        "MODULE_TRANSLATION_BUDGET",
    )
    depths = [step.depth for step in result.steps]
    require(
        depths == sorted(depths, reverse=True)
        and all(1 <= depth <= result.limits.max_depth for depth in depths),
        "MODULE_TRANSLATION_STEP_ORDER",
        "delegated calls must be retained dependency-first",
    )
    require(
        [step.index for step in result.steps] == list(range(len(result.steps))),
        "MODULE_TRANSLATION_STEP_ORDER",
    )
    roots = [step for step in result.steps if step.depth == 1]
    require(len(roots) <= 1, "MODULE_TRANSLATION_STEP_ORDER")
    if roots:
        require(
            roots[0] is result.steps[-1] and roots[0].function == result.call.function,
            "MODULE_TRANSLATION_ROOT_STEP",
        )
    if result.status == "success":
        require(bool(roots), "MODULE_TRANSLATION_ROOT_STEP")
    for index, step in enumerate(result.steps):
        delegated = step.result
        artifact = artifacts.get(step.function.module_sha256)
        require(
            artifact is not None and artifact.path == step.function.path
            and artifact.version == step.function.version
            and artifact.source_sha256 == step.function.source_sha256
            and delegated.function == step.function.function
            and delegated.identity.source_sha256 == artifact.source_sha256,
            "MODULE_TRANSLATION_STEP_BINDING",
        )
        if step.depth > 1:
            parent = next(
                (later for later in result.steps[index + 1:] if later.depth < step.depth),
                None,
            )
            require(
                parent is not None and parent.depth == step.depth - 1,
                "MODULE_TRANSLATION_PARENT_LINK",
            )
            caller = artifacts.get(parent.function.module_sha256)
            require(caller is not None, "MODULE_TRANSLATION_PARENT_LINK")
            require(
                caller.identity == artifact.identity
                or any(item.module_sha256 == artifact.identity for item in caller.dependencies),
                "MODULE_TRANSLATION_PARENT_LINK",
                "a nested call must target its caller's direct admitted dependency",
            )
        module = checked[(artifact.path, artifact.version)]
        expected_environment = _canonical_digest(module.export())
        require(
            delegated.identity.environment_sha256 == expected_environment,
            "MODULE_TRANSLATION_ENVIRONMENT",
        )
        if delegated.inlined_expression is not None:
            require(
                delegated.identity.ir_sha256 == _canonical_digest(
                    ir.export(delegated.inlined_expression),
                ),
                "MODULE_TRANSLATION_IR_IDENTITY",
            )
            _require_ir_sources(delegated.inlined_expression, sources)
        interpreted = delegated.interpreter_result
        if delegated.status == "success":
            require(
                delegated.inlined_expression is not None and interpreted is not None
                and delegated.value is not None and interpreted.status == "success"
                and bool(interpreted.trace) and interpreted.trace[-1].outcome == "success",
                "MODULE_TRANSLATION_SUCCESS_STEP",
            )
            require(
                _denotation_agrees(delegated.inlined_expression, interpreted),
                "MODULE_TRANSLATION_DENOTATION_MISMATCH",
            )
        if interpreted is None:
            require(
                delegated.inlined_expression is None,
                "MODULE_TRANSLATION_FABRICATED_IR",
            )
        else:
            require(
                delegated.inlined_expression is not None and bool(interpreted.trace)
                and interpreted.status == delegated.status
                and interpreted.code == delegated.code
                and interpreted.trace[-1].outcome == delegated.status
                and interpreted.trace[-1].code == delegated.code,
                "MODULE_TRANSLATION_TERMINAL_TRACE",
            )
        admitted_sources = {artifact.source_sha256}
        admitted_sources.update(
            dependency.source_sha256 for dependency in artifact.dependencies
        )
        # Closed arguments can retain spans from any ancestor caller as they
        # propagate through nested calls.  Sibling/unrelated modules are not
        # admitted by this provenance closure.
        ancestors = {artifact.identity}
        changed = True
        while changed:
            changed = False
            for candidate in resolution.modules:
                if candidate.identity in ancestors:
                    continue
                if any(item.module_sha256 in ancestors for item in candidate.dependencies):
                    ancestors.add(candidate.identity)
                    admitted_sources.add(candidate.source_sha256)
                    changed = True
        for entry in delegated.source_map:
            _require_ast_span(entry.ast_span, artifact.module.source.raw)
            require(
                entry.ir_span.source in admitted_sources,
                "MODULE_TRANSLATION_SOURCE_LAUNDERING",
                "source maps require callee, direct dependency, or ancestor-argument provenance",
            )
            _require_ir_span(entry.ir_span, sources)
        if interpreted is not None:
            require(
                [event.sequence for event in interpreted.trace]
                == list(range(len(interpreted.trace))),
                "MODULE_TRANSLATION_TRACE_ORDER",
            )
            for event in interpreted.trace:
                require(
                    event.span.source in admitted_sources,
                    "MODULE_TRANSLATION_SOURCE_LAUNDERING",
                )
                _require_ir_span(event.span, sources)
    if result.steps:
        terminal = [
            index for index, step in enumerate(result.steps)
            if step.result.status != "success"
        ]
        if terminal:
            first_terminal = terminal[0]
            require(
                all(step.result.status == "success" for step in result.steps[:first_terminal])
                and all(
                    step.result.status in ("failure", "resource")
                    for step in result.steps[first_terminal:]
                ),
                "MODULE_TRANSLATION_AFTER_TERMINAL",
                "no successful call may occur after the first terminal failure",
            )
        if result.status == "success":
            require(not terminal, "MODULE_TRANSLATION_OUTCOME")
        else:
            require(
                result.steps[-1].result.status == result.status
                and result.steps[-1].result.code == result.code
                and result.value is None,
                "MODULE_TRANSLATION_OUTCOME",
            )
    else:
        require(
            result.status == "resource" and result.inlined_expression is None
            and result.interpreter_result is None and result.value is None,
            "MODULE_TRANSLATION_FABRICATED_EARLY_OUTCOME",
        )
    final = result.steps[-1] if roots else None
    if final is None:
        require(
            result.inlined_expression is None and result.interpreter_result is None,
            "MODULE_TRANSLATION_FABRICATED_EARLY_OUTCOME",
        )
    else:
        require(
            result.inlined_expression is final.result.inlined_expression
            and result.interpreter_result is final.result.interpreter_result,
            "MODULE_TRANSLATION_ROOT_STEP",
        )
    if result.inlined_expression is not None:
        require(
            result.identity.ir_sha256 == _canonical_digest(ir.export(result.inlined_expression)),
            "MODULE_TRANSLATION_IR_IDENTITY",
        )
    else:
        require(result.identity.ir_sha256 is None, "MODULE_TRANSLATION_IR_IDENTITY")
    for index, event in enumerate(result.trace):
        require(
            event.sequence == index and 0 <= event.call_index < len(result.steps),
            "MODULE_TRANSLATION_TRACE_ORDER",
        )
        step = result.steps[event.call_index]
        interpreted = step.result.interpreter_result
        require(
            interpreted is not None and event.call_depth == step.depth
            and event.function == step.function and event.event in interpreted.trace,
            "MODULE_TRANSLATION_TRACE_ORDER",
        )


def _recompute_module(
    source_bytes: tuple[bytes, ...], root_call: QualifiedCall, source_calls: bool,
    limits: ModuleExecutionLimits, inlining_limits: InliningLimits,
    execution_limits: execution.ExecutionLimits,
) -> tuple[
    tuple[ast.Module, ...], tuple[ModuleArtifact, ...], ModuleResolution,
    tuple[CheckedFunctionModule, ...], ModuleExecutionResult,
    ModuleTranslationStageIdentities,
]:
    require(type(root_call) is QualifiedCall, "MODULE_TRANSLATION_ROOT_DESCRIPTOR")
    require(
        root_call.descriptor_origin == "programmatic-qualified-composition",
        "MODULE_TRANSLATION_ROOT_DESCRIPTOR",
        "the retained root descriptor is programmatic in both execution modes",
    )
    require(type(source_calls) is bool, "MODULE_TRANSLATION_MODE")
    require(type(limits) is ModuleExecutionLimits, "MODULE_TRANSLATION_EXECUTION_LIMITS")
    require(type(inlining_limits) is InliningLimits, "MODULE_TRANSLATION_INLINING_LIMITS")
    require(type(execution_limits) is execution.ExecutionLimits, "MODULE_TRANSLATION_LIMITS")
    parsed = _parse_module_sources(source_bytes)
    artifacts = _describe_source_closure(parsed)
    by_key = {artifact.key: artifact for artifact in artifacts}
    root = by_key.get((root_call.function.path, root_call.function.version))
    require(root is not None, "MODULE_TRANSLATION_ROOT_MODULE")
    resolution = resolve_modules(artifacts, (DependencyDeclaration.for_module(root),))
    require(
        {artifact.key for artifact in resolution.modules} == set(by_key),
        "MODULE_TRANSLATION_UNREACHABLE_MODULE",
        "all retained source modules must belong to the root's admitted closure",
    )
    checked = lower_resolved_functions(resolution)
    execute = execute_source if source_calls else execute_qualified
    result = execute(
        resolution, checked, root_call, limits=limits,
        inlining_limits=inlining_limits, execution_limits=execution_limits,
    )
    require(result.status != "unsupported", "UNSUPPORTED_MODULE_TRANSLATION_PROGRAM")
    _require_module_execution_result(
        result, resolution, checked, source_calls=source_calls,
    )
    parts = _module_execution_parts(result)
    base = {
        "source_bytes_sha256": [_digest_bytes(item.source.raw) for item in parsed],
        "ast_modules_sha256": _artifact_digest(parsed),
        "module_artifacts_sha256": _artifact_digest(artifacts),
        "resolution_sha256": resolution.identity,
        "resolution_artifact_sha256": _artifact_digest(resolution),
        "checked_modules_sha256": _artifact_digest(checked),
        "root_descriptor_sha256": _artifact_digest(root_call),
        "execution_result_sha256": _artifact_digest(result),
        "execution_steps_sha256": _artifact_digest(parts["steps"]),
        "execution_source_maps_sha256": _artifact_digest(parts["source_maps"]),
        "execution_traces_sha256": _artifact_digest(parts["traces"]),
        "execution_values_sha256": _artifact_digest(parts["values"]),
    }
    identities = ModuleTranslationStageIdentities(
        source_bytes_sha256=tuple(base["source_bytes_sha256"]),
        ast_modules_sha256=base["ast_modules_sha256"],
        module_artifacts_sha256=base["module_artifacts_sha256"],
        resolution_sha256=base["resolution_sha256"],
        resolution_artifact_sha256=base["resolution_artifact_sha256"],
        checked_modules_sha256=base["checked_modules_sha256"],
        root_descriptor_sha256=base["root_descriptor_sha256"],
        execution_result_sha256=base["execution_result_sha256"],
        execution_steps_sha256=base["execution_steps_sha256"],
        execution_source_maps_sha256=base["execution_source_maps_sha256"],
        execution_traces_sha256=base["execution_traces_sha256"],
        execution_values_sha256=base["execution_values_sha256"],
        claim_root_sha256=_module_claim_root(
            base, source_calls, limits, inlining_limits, execution_limits, result.status,
        ),
    )
    return parsed, artifacts, resolution, checked, result, identities


@dataclass(frozen=True, slots=True)
class ModuleTranslationEvidence:
    """Complete qualified-call artifacts, never a validation verdict."""

    source_bytes: tuple[bytes, ...]
    root_call: QualifiedCall
    source_calls: bool
    limits: ModuleExecutionLimits
    inlining_limits: InliningLimits
    execution_limits: execution.ExecutionLimits
    ast_modules: tuple[ast.Module, ...]
    module_artifacts: tuple[ModuleArtifact, ...]
    resolution: ModuleResolution
    checked_modules: tuple[CheckedFunctionModule, ...]
    execution_result: ModuleExecutionResult
    identities: ModuleTranslationStageIdentities

    def export(self) -> dict[str, object]:
        parts = _module_execution_parts(self.execution_result)
        return {
            "format": MODULE_TRANSLATION_FORMAT,
            "mode": "source-qualified" if self.source_calls else "programmatic-qualified",
            "sources": [
                {
                    "path": list(module.module.path),
                    "version": module.module.version,
                    "raw_utf8_hex": module.source.raw.hex(),
                    "byte_length": len(module.source.raw),
                    "sha256": _digest_bytes(module.source.raw),
                }
                for module in self.ast_modules
            ],
            "root_descriptor": _canonical_artifact(self.root_call),
            "limits": {
                "module_execution": self.limits.export(),
                "inlining": self.inlining_limits.export(),
                "execution": self.execution_limits.export(),
            },
            "ast_modules": _canonical_artifact(self.ast_modules),
            "module_artifacts": _canonical_artifact(self.module_artifacts),
            "resolution": _canonical_artifact(self.resolution),
            "checked_modules": _canonical_artifact(self.checked_modules),
            "execution_result": _canonical_artifact(self.execution_result),
            "execution_steps": _canonical_artifact(parts["steps"]),
            "execution_source_maps": _canonical_artifact(parts["source_maps"]),
            "execution_traces": _canonical_artifact(parts["traces"]),
            "execution_values_or_outcomes": _canonical_artifact(parts["values"]),
            "identities": self.identities.export(),
            "validation_receipt": False,
            "compilation_performed": False,
            "verified_compilation_established": False,
            "general_semantic_preservation_established": False,
            "stochastic_semantics_established": False,
            "empirical_validity_established": False,
            "qualification_established": False,
            "full_w40_established": False,
            "full_w48_established": False,
        }


@dataclass(frozen=True, slots=True)
class ModuleTranslationValidationReceipt:
    """Receipt for exactly one recomputed finite qualified execution outcome."""

    root_qualified_name: str
    source_calls: bool
    claim_root_sha256: str
    resolution_sha256: str
    environment_sha256: str
    execution_result_sha256: str
    execution_steps_sha256: str
    status: str
    code: str | None
    retained_steps: int

    def export(self) -> dict[str, object]:
        return {
            "format": MODULE_RECEIPT_FORMAT,
            "root_qualified_name": self.root_qualified_name,
            "mode": "source-qualified" if self.source_calls else "programmatic-qualified",
            "claim_root_sha256": self.claim_root_sha256,
            "resolution_sha256": self.resolution_sha256,
            "environment_sha256": self.environment_sha256,
            "execution_result_sha256": self.execution_result_sha256,
            "execution_steps_sha256": self.execution_steps_sha256,
            "retained_steps": self.retained_steps,
            "terminal_status": self.status,
            "terminal_code": self.code,
            "translation_validation_established": True,
            "translation_validation_scope": "this-finite-qualified-module-execution-evidence",
            "execution_succeeded": self.status == "success",
            "failed_or_resource_execution_validated": self.status != "success",
            "denotation_execution_agreement_established": True,
            "denotation_agreement_scope": "every-successful-delegated-call-only",
            "original_module_sources_recomputed": True,
            "all_supplied_artifacts_compared": True,
            "finite_pure_acyclic_admitted_calls_only": True,
            "general_evaluator_or_compiler_theorem_established": False,
            "stochastic_semantics_established": False,
            "compilation_performed": False,
            "verified_compilation_established": False,
            "general_semantic_preservation_established": False,
            "empirical_validity_established": False,
            "qualification_established": False,
            "production_qualification_established": False,
            "full_w40_established": False,
            "full_w48_established": False,
        }


def build_module_translation(
    source_bytes: tuple[bytes, ...], root_call: QualifiedCall, *,
    source_calls: bool = True, limits: ModuleExecutionLimits | None = None,
    inlining_limits: InliningLimits | None = None,
    execution_limits: execution.ExecutionLimits | None = None,
) -> ModuleTranslationEvidence:
    """Build cross-module evidence without asserting that it validates."""

    module_limits = DEFAULT_MODULE_EXECUTION_LIMITS if limits is None else limits
    inlining_budget = DEFAULT_INLINING_LIMITS if inlining_limits is None else inlining_limits
    execution_budget = execution.DEFAULT_LIMITS if execution_limits is None else execution_limits
    parsed, artifacts, resolution, checked, result, identities = _recompute_module(
        source_bytes, root_call, source_calls,
        module_limits, inlining_budget, execution_budget,
    )
    return ModuleTranslationEvidence(
        tuple(module.source.raw for module in parsed), root_call, source_calls,
        module_limits, inlining_budget, execution_budget, parsed, artifacts,
        resolution, checked, result, identities,
    )


def validate_module_translation(
    evidence: ModuleTranslationEvidence,
) -> ModuleTranslationValidationReceipt:
    """Rebuild the closure and compare every complete retained artifact."""

    require(type(evidence) is ModuleTranslationEvidence, "MODULE_TRANSLATION_EVIDENCE_REQUIRED")
    supplied = evidence.identities
    require(
        type(supplied) is ModuleTranslationStageIdentities,
        "MODULE_TRANSLATION_STAGE_IDENTITIES_REQUIRED",
    )
    parsed, artifacts, resolution, checked, result, fresh = _recompute_module(
        evidence.source_bytes, evidence.root_call, evidence.source_calls,
        evidence.limits, evidence.inlining_limits, evidence.execution_limits,
    )
    _mismatch(
        supplied.source_bytes_sha256 == fresh.source_bytes_sha256,
        "MODULE_TRANSLATION_SOURCE_MISMATCH",
    )
    _mismatch(
        _canonical_artifact(evidence.ast_modules) == _canonical_artifact(parsed)
        and supplied.ast_modules_sha256 == fresh.ast_modules_sha256,
        "MODULE_TRANSLATION_AST_MISMATCH",
    )
    _mismatch(
        _canonical_artifact(evidence.module_artifacts) == _canonical_artifact(artifacts)
        and supplied.module_artifacts_sha256 == fresh.module_artifacts_sha256,
        "MODULE_TRANSLATION_ARTIFACT_MISMATCH",
    )
    _mismatch(
        _canonical_artifact(evidence.resolution) == _canonical_artifact(resolution)
        and supplied.resolution_sha256 == fresh.resolution_sha256
        and supplied.resolution_artifact_sha256 == fresh.resolution_artifact_sha256,
        "MODULE_TRANSLATION_RESOLUTION_MISMATCH",
    )
    _mismatch(
        _canonical_artifact(evidence.checked_modules) == _canonical_artifact(checked)
        and supplied.checked_modules_sha256 == fresh.checked_modules_sha256,
        "MODULE_TRANSLATION_ENVIRONMENT_MISMATCH",
    )
    _mismatch(
        supplied.root_descriptor_sha256 == fresh.root_descriptor_sha256,
        "MODULE_TRANSLATION_DESCRIPTOR_MISMATCH",
    )
    supplied_result = evidence.execution_result
    supplied_parts = _module_execution_parts(supplied_result)
    fresh_parts = _module_execution_parts(result)
    for key, field, code in (
        ("steps", "execution_steps_sha256", "MODULE_TRANSLATION_STEPS_MISMATCH"),
        ("source_maps", "execution_source_maps_sha256", "MODULE_TRANSLATION_SOURCE_MAP_MISMATCH"),
        ("traces", "execution_traces_sha256", "MODULE_TRANSLATION_TRACE_MISMATCH"),
        ("values", "execution_values_sha256", "MODULE_TRANSLATION_VALUE_MISMATCH"),
    ):
        _mismatch(
            _canonical_artifact(supplied_parts[key]) == _canonical_artifact(fresh_parts[key])
            and getattr(supplied, field) == getattr(fresh, field),
            code,
        )
    _mismatch(
        supplied_result.export() == result.export()
        and _canonical_artifact(supplied_result) == _canonical_artifact(result)
        and supplied.execution_result_sha256 == fresh.execution_result_sha256,
        "MODULE_TRANSLATION_EXECUTION_RESULT_MISMATCH",
    )
    _mismatch(
        supplied.claim_root_sha256 == fresh.claim_root_sha256,
        "MODULE_TRANSLATION_CLAIM_ROOT_MISMATCH",
    )
    return ModuleTranslationValidationReceipt(
        result.call.function.qualified_name, evidence.source_calls,
        fresh.claim_root_sha256, fresh.resolution_sha256,
        result.identity.environment_sha256, fresh.execution_result_sha256,
        fresh.execution_steps_sha256, result.status, result.code, len(result.steps),
    )


MODULE_ITERATION_TRANSLATION_FORMAT = "scicert-language-module-iteration-translation-evidence/0.1"
MODULE_ITERATION_RECEIPT_FORMAT = "scicert-language-module-iteration-translation-receipt/0.1"


@dataclass(frozen=True, slots=True)
class ModuleIterationTranslationStageIdentities:
    """Independent identities for one finite resolved-module iteration."""

    source_bytes_sha256: tuple[str, ...]
    ast_modules_sha256: str
    module_artifacts_sha256: str
    resolution_sha256: str
    resolution_artifact_sha256: str
    checked_modules_sha256: str
    iteration_descriptor_sha256: str
    execution_result_sha256: str
    iteration_steps_sha256: str
    execution_source_maps_sha256: str
    execution_traces_sha256: str
    execution_values_sha256: str
    claim_root_sha256: str

    identity_basis: ClassVar[str] = "canonical-complete-module-iteration-and-original-source-bytes"

    def export(self) -> dict[str, object]:
        return {
            "source_bytes_sha256": list(self.source_bytes_sha256),
            "ast_modules_sha256": self.ast_modules_sha256,
            "module_artifacts_sha256": self.module_artifacts_sha256,
            "resolution_sha256": self.resolution_sha256,
            "resolution_artifact_sha256": self.resolution_artifact_sha256,
            "checked_modules_sha256": self.checked_modules_sha256,
            "iteration_descriptor_sha256": self.iteration_descriptor_sha256,
            "execution_result_sha256": self.execution_result_sha256,
            "iteration_steps_sha256": self.iteration_steps_sha256,
            "execution_source_maps_sha256": self.execution_source_maps_sha256,
            "execution_traces_sha256": self.execution_traces_sha256,
            "execution_values_sha256": self.execution_values_sha256,
            "claim_root_sha256": self.claim_root_sha256,
            "identity_basis": self.identity_basis,
        }


def _module_iteration_parts(result: ModuleIterationResult) -> dict[str, object]:
    return {
        "steps": result.steps,
        "source_maps": tuple(
            () if step.execution_result is None else tuple(
                call.result.source_map for call in step.execution_result.steps
            )
            for step in result.steps
        ),
        "traces": result.trace,
        "values": tuple(
            step.value if step.status == "success" else (step.status, step.code)
            for step in result.steps
        ),
    }


def _module_iteration_claim_root(
    base: dict[str, object], limits: ModuleExecutionLimits,
    iteration_limits: IterationLimits, inlining_limits: InliningLimits,
    execution_limits: execution.ExecutionLimits, outcome_status: str,
) -> str:
    return _canonical_digest({
        "format": MODULE_ITERATION_TRANSLATION_FORMAT,
        "stages": base,
        "limits": {
            "iteration": iteration_limits.export(),
            "module_execution": limits.export(),
            "inlining": inlining_limits.export(),
            "execution": execution_limits.export(),
        },
        "scope": {
            "programmatic_qualified_fixed_count_iteration": True,
            "source_qualified_imports_in_function_bodies": True,
            "outcome_status": outcome_status,
            "general_loop_translation_admitted": False,
            "general_evaluator_or_compiler_theorem": False,
            "stochastic_semantics": False,
            "empirical_validity": False,
            "production_qualification": False,
            "full_w40": False,
        },
    })


def _require_module_iteration_result(
    result: ModuleIterationResult, descriptor: QualifiedIteration,
    resolution: ModuleResolution, checked_modules: tuple[CheckedFunctionModule, ...],
) -> None:
    """Check fresh iteration shape and delegate each call to the module checks."""

    require(
        result.iteration == descriptor and result.status in ("success", "failure", "resource")
        and result.identity.resolution_sha256 == resolution.identity
        and result.identity.modules == resolution.modules
        and result.identity.checked_modules == checked_modules,
        "MODULE_ITERATION_TRANSLATION_ENVIRONMENT",
    )
    require(
        result.inlining_steps <= result.limits.max_total_inlining_steps
        and result.execution_steps <= result.limits.max_total_execution_steps
        and len(result.call_steps) <= result.limits.max_calls,
        "MODULE_ITERATION_TRANSLATION_BUDGET",
    )
    if not result.steps:
        require(
            result.status == "resource" and result.code == "ITERATION_LIMIT"
            and descriptor.count > result.iteration_limits.max_iterations
            and result.attempted_iterations == result.completed_iterations == 0,
            "MODULE_ITERATION_TRANSLATION_OUTCOME",
        )
        return
    require(
        result.steps[-1].status == result.status and result.steps[-1].code == result.code,
        "MODULE_ITERATION_TRANSLATION_OUTCOME",
    )
    if result.status == "success":
        require(
            len(result.steps) == descriptor.count + 1
            and result.attempted_iterations == result.completed_iterations == descriptor.count,
            "MODULE_ITERATION_TRANSLATION_OUTCOME",
        )
    else:
        require(result.value is None, "MODULE_ITERATION_TRANSLATION_OUTCOME")
    sources = {artifact.source_sha256: artifact.module.source.raw for artifact in resolution.modules}
    previous_ir: ir.Expr | None = None
    for index, step in enumerate(result.steps):
        require(
            step.iteration == index and step.function == descriptor.function
            and step.identity.source_sha256 == result.identity.root_source_sha256
            and step.identity.environment_sha256 == result.identity.environment_sha256
            and step.identity.resolution_sha256 == resolution.identity
            and step.identity.iteration_descriptor_sha256 == result.identity.descriptor_sha256,
            "MODULE_ITERATION_TRANSLATION_STEP_BINDING",
        )
        expected_ir_identity = (
            None if step.inlined_expression is None
            else _canonical_digest(ir.export(step.inlined_expression))
        )
        require(
            step.identity.ir_sha256 == expected_ir_identity,
            "MODULE_ITERATION_TRANSLATION_IR_IDENTITY",
        )
        if step.inlined_expression is not None:
            _require_ir_sources(step.inlined_expression, sources)
        if index == 0:
            require(
                step.execution_result is None
                and step.inlined_expression is descriptor.initial
                and step.identity.call_descriptor_sha256 is None
                and step.interpreter_result is not None,
                "MODULE_ITERATION_TRANSLATION_INITIAL",
            )
            if step.status == "success":
                require(
                    step.value is not None
                    and _denotation_agrees(descriptor.initial, step.interpreter_result),
                    "MODULE_ITERATION_TRANSLATION_DENOTATION_MISMATCH",
                )
            previous_ir = step.inlined_expression
            continue
        delegated = step.execution_result
        require(
            delegated is not None and previous_ir is not None
            and delegated.call.function == descriptor.function
            and delegated.call.arguments == (previous_ir,)
            and delegated.call.descriptor_origin == "source-qualified-composition"
            and step.inlined_expression is delegated.inlined_expression
            and step.interpreter_result is delegated.interpreter_result
            and step.identity.call_descriptor_sha256 == delegated.identity.descriptor_sha256,
            "MODULE_ITERATION_TRANSLATION_CHAIN",
        )
        _require_module_execution_result(
            delegated, resolution, checked_modules, source_calls=True,
        )
        previous_ir = step.inlined_expression
    require(
        result.identity.ir_sha256 == result.steps[-1].identity.ir_sha256,
        "MODULE_ITERATION_TRANSLATION_IR_IDENTITY",
    )
    for index, event in enumerate(result.trace):
        require(
            event.sequence == index and 0 <= event.iteration < len(result.steps),
            "MODULE_ITERATION_TRANSLATION_TRACE_ORDER",
        )
        step = result.steps[event.iteration]
        delegated = step.execution_result
        admitted_functions = {descriptor.function}
        if delegated is not None:
            admitted_functions.update(call.function for call in delegated.steps)
        require(
            event.iteration == step.iteration and event.function in admitted_functions
            and (delegated is not None or event.iteration == 0),
            "MODULE_ITERATION_TRANSLATION_TRACE_ORDER",
        )
        _require_ir_sources(event.event, sources)


def _recompute_module_iteration(
    source_bytes: tuple[bytes, ...], descriptor: QualifiedIteration,
    limits: ModuleExecutionLimits, iteration_limits: IterationLimits,
    inlining_limits: InliningLimits, execution_limits: execution.ExecutionLimits,
) -> tuple[
    tuple[ast.Module, ...], tuple[ModuleArtifact, ...], ModuleResolution,
    tuple[CheckedFunctionModule, ...], ModuleIterationResult,
    ModuleIterationTranslationStageIdentities,
]:
    require(type(descriptor) is QualifiedIteration, "MODULE_ITERATION_TRANSLATION_DESCRIPTOR")
    require(type(limits) is ModuleExecutionLimits, "MODULE_ITERATION_TRANSLATION_LIMITS")
    require(type(iteration_limits) is IterationLimits, "MODULE_ITERATION_TRANSLATION_LIMITS")
    require(type(inlining_limits) is InliningLimits, "MODULE_ITERATION_TRANSLATION_LIMITS")
    require(type(execution_limits) is execution.ExecutionLimits,
            "MODULE_ITERATION_TRANSLATION_LIMITS")
    parsed = _parse_module_sources(source_bytes)
    artifacts = _describe_source_closure(parsed)
    by_key = {artifact.key: artifact for artifact in artifacts}
    root = by_key.get((descriptor.function.path, descriptor.function.version))
    require(root is not None, "MODULE_ITERATION_TRANSLATION_ROOT_MODULE")
    resolution = resolve_modules(artifacts, (DependencyDeclaration.for_module(root),))
    require(
        {artifact.key for artifact in resolution.modules} == set(by_key),
        "MODULE_ITERATION_TRANSLATION_UNREACHABLE_MODULE",
    )
    checked = lower_resolved_functions(resolution)
    result = execute_module_iteration(
        resolution, checked, descriptor, limits=limits, iteration_limits=iteration_limits,
        inlining_limits=inlining_limits, execution_limits=execution_limits,
    )
    require(result.status != "unsupported", "UNSUPPORTED_MODULE_ITERATION_TRANSLATION_PROGRAM")
    _require_module_iteration_result(result, descriptor, resolution, checked)
    parts = _module_iteration_parts(result)
    base = {
        "source_bytes_sha256": [_digest_bytes(item.source.raw) for item in parsed],
        "ast_modules_sha256": _artifact_digest(parsed),
        "module_artifacts_sha256": _artifact_digest(artifacts),
        "resolution_sha256": resolution.identity,
        "resolution_artifact_sha256": _artifact_digest(resolution),
        "checked_modules_sha256": _artifact_digest(checked),
        "iteration_descriptor_sha256": _artifact_digest(descriptor),
        "execution_result_sha256": _artifact_digest(result),
        "iteration_steps_sha256": _artifact_digest(parts["steps"]),
        "execution_source_maps_sha256": _artifact_digest(parts["source_maps"]),
        "execution_traces_sha256": _artifact_digest(parts["traces"]),
        "execution_values_sha256": _artifact_digest(parts["values"]),
    }
    identities = ModuleIterationTranslationStageIdentities(
        source_bytes_sha256=tuple(base["source_bytes_sha256"]),
        ast_modules_sha256=base["ast_modules_sha256"],
        module_artifacts_sha256=base["module_artifacts_sha256"],
        resolution_sha256=base["resolution_sha256"],
        resolution_artifact_sha256=base["resolution_artifact_sha256"],
        checked_modules_sha256=base["checked_modules_sha256"],
        iteration_descriptor_sha256=base["iteration_descriptor_sha256"],
        execution_result_sha256=base["execution_result_sha256"],
        iteration_steps_sha256=base["iteration_steps_sha256"],
        execution_source_maps_sha256=base["execution_source_maps_sha256"],
        execution_traces_sha256=base["execution_traces_sha256"],
        execution_values_sha256=base["execution_values_sha256"],
        claim_root_sha256=_module_iteration_claim_root(
            base, limits, iteration_limits, inlining_limits, execution_limits, result.status,
        ),
    )
    return parsed, artifacts, resolution, checked, result, identities


@dataclass(frozen=True, slots=True)
class ModuleIterationTranslationEvidence:
    """Complete qualified-iteration artifacts, never a validation verdict."""

    source_bytes: tuple[bytes, ...]
    descriptor: QualifiedIteration
    limits: ModuleExecutionLimits
    iteration_limits: IterationLimits
    inlining_limits: InliningLimits
    execution_limits: execution.ExecutionLimits
    ast_modules: tuple[ast.Module, ...]
    module_artifacts: tuple[ModuleArtifact, ...]
    resolution: ModuleResolution
    checked_modules: tuple[CheckedFunctionModule, ...]
    execution_result: ModuleIterationResult
    identities: ModuleIterationTranslationStageIdentities

    def export(self) -> dict[str, object]:
        parts = _module_iteration_parts(self.execution_result)
        return {
            "format": MODULE_ITERATION_TRANSLATION_FORMAT,
            "sources": [
                {
                    "path": list(module.module.path),
                    "version": module.module.version,
                    "raw_utf8_hex": module.source.raw.hex(),
                    "byte_length": len(module.source.raw),
                    "sha256": _digest_bytes(module.source.raw),
                }
                for module in self.ast_modules
            ],
            "iteration_descriptor": _canonical_artifact(self.descriptor),
            "limits": {
                "iteration": self.iteration_limits.export(),
                "module_execution": self.limits.export(),
                "inlining": self.inlining_limits.export(),
                "execution": self.execution_limits.export(),
            },
            "ast_modules": _canonical_artifact(self.ast_modules),
            "module_artifacts": _canonical_artifact(self.module_artifacts),
            "resolution": _canonical_artifact(self.resolution),
            "checked_modules": _canonical_artifact(self.checked_modules),
            "execution_result": _canonical_artifact(self.execution_result),
            "iteration_steps": _canonical_artifact(parts["steps"]),
            "execution_source_maps": _canonical_artifact(parts["source_maps"]),
            "execution_traces": _canonical_artifact(parts["traces"]),
            "execution_values_or_outcomes": _canonical_artifact(parts["values"]),
            "identities": self.identities.export(),
            "validation_receipt": False,
            "general_loop_admitted": False,
            "compilation_performed": False,
            "verified_compilation_established": False,
            "general_semantic_preservation_established": False,
            "stochastic_semantics_established": False,
            "empirical_validity_established": False,
            "qualification_established": False,
            "full_w40_established": False,
            "full_w48_established": False,
        }


@dataclass(frozen=True, slots=True)
class ModuleIterationTranslationValidationReceipt:
    """Receipt for exactly one recomputed finite qualified-iteration outcome."""

    root_qualified_name: str
    count: int
    claim_root_sha256: str
    resolution_sha256: str
    environment_sha256: str
    execution_result_sha256: str
    iteration_steps_sha256: str
    status: str
    code: str | None
    attempted_iterations: int
    completed_iterations: int
    retained_calls: int

    def export(self) -> dict[str, object]:
        return {
            "format": MODULE_ITERATION_RECEIPT_FORMAT,
            "root_qualified_name": self.root_qualified_name,
            "requested_count": self.count,
            "claim_root_sha256": self.claim_root_sha256,
            "resolution_sha256": self.resolution_sha256,
            "environment_sha256": self.environment_sha256,
            "execution_result_sha256": self.execution_result_sha256,
            "iteration_steps_sha256": self.iteration_steps_sha256,
            "terminal_status": self.status,
            "terminal_code": self.code,
            "attempted_iterations": self.attempted_iterations,
            "completed_iterations": self.completed_iterations,
            "retained_delegated_calls": self.retained_calls,
            "translation_validation_established": True,
            "translation_validation_scope": "this-finite-qualified-module-iteration-evidence",
            "execution_succeeded": self.status == "success",
            "failed_or_resource_iteration_validated": self.status != "success",
            "denotation_execution_agreement_established": True,
            "denotation_agreement_scope": "initial-and-every-successful-delegated-call-only",
            "original_module_sources_recomputed": True,
            "all_supplied_artifacts_compared": True,
            "dependency_first_traces_rebound": True,
            "general_loop_translation_out_of_scope": True,
            "general_evaluator_or_compiler_theorem_established": False,
            "stochastic_semantics_established": False,
            "compilation_performed": False,
            "verified_compilation_established": False,
            "general_semantic_preservation_established": False,
            "empirical_validity_established": False,
            "qualification_established": False,
            "production_qualification_established": False,
            "full_w40_established": False,
            "full_w48_established": False,
        }


def build_module_iteration_translation(
    source_bytes: tuple[bytes, ...], descriptor: QualifiedIteration, *,
    limits: ModuleExecutionLimits | None = None,
    iteration_limits: IterationLimits | None = None,
    inlining_limits: InliningLimits | None = None,
    execution_limits: execution.ExecutionLimits | None = None,
) -> ModuleIterationTranslationEvidence:
    """Build deterministic iteration evidence without asserting validity."""

    module_limits = DEFAULT_MODULE_EXECUTION_LIMITS if limits is None else limits
    count_limits = DEFAULT_ITERATION_LIMITS if iteration_limits is None else iteration_limits
    inlining_budget = DEFAULT_INLINING_LIMITS if inlining_limits is None else inlining_limits
    execution_budget = execution.DEFAULT_LIMITS if execution_limits is None else execution_limits
    parsed, artifacts, resolution, checked, result, identities = _recompute_module_iteration(
        source_bytes, descriptor, module_limits, count_limits, inlining_budget, execution_budget,
    )
    return ModuleIterationTranslationEvidence(
        tuple(module.source.raw for module in parsed), descriptor, module_limits,
        count_limits, inlining_budget, execution_budget, parsed, artifacts,
        resolution, checked, result, identities,
    )


def validate_module_iteration_translation(
    evidence: ModuleIterationTranslationEvidence,
) -> ModuleIterationTranslationValidationReceipt:
    """Recompute original sources and compare every retained iteration artifact."""

    require(
        type(evidence) is ModuleIterationTranslationEvidence,
        "MODULE_ITERATION_TRANSLATION_EVIDENCE_REQUIRED",
    )
    supplied = evidence.identities
    require(
        type(supplied) is ModuleIterationTranslationStageIdentities,
        "MODULE_ITERATION_TRANSLATION_STAGE_IDENTITIES_REQUIRED",
    )
    parsed, artifacts, resolution, checked, result, fresh = _recompute_module_iteration(
        evidence.source_bytes, evidence.descriptor, evidence.limits,
        evidence.iteration_limits, evidence.inlining_limits, evidence.execution_limits,
    )
    _mismatch(
        supplied.source_bytes_sha256 == fresh.source_bytes_sha256,
        "MODULE_ITERATION_TRANSLATION_SOURCE_MISMATCH",
    )
    _mismatch(
        _canonical_artifact(evidence.ast_modules) == _canonical_artifact(parsed)
        and supplied.ast_modules_sha256 == fresh.ast_modules_sha256,
        "MODULE_ITERATION_TRANSLATION_AST_MISMATCH",
    )
    _mismatch(
        _canonical_artifact(evidence.module_artifacts) == _canonical_artifact(artifacts)
        and supplied.module_artifacts_sha256 == fresh.module_artifacts_sha256,
        "MODULE_ITERATION_TRANSLATION_ARTIFACT_MISMATCH",
    )
    _mismatch(
        _canonical_artifact(evidence.resolution) == _canonical_artifact(resolution)
        and supplied.resolution_sha256 == fresh.resolution_sha256
        and supplied.resolution_artifact_sha256 == fresh.resolution_artifact_sha256,
        "MODULE_ITERATION_TRANSLATION_RESOLUTION_MISMATCH",
    )
    _mismatch(
        _canonical_artifact(evidence.checked_modules) == _canonical_artifact(checked)
        and supplied.checked_modules_sha256 == fresh.checked_modules_sha256,
        "MODULE_ITERATION_TRANSLATION_ENVIRONMENT_MISMATCH",
    )
    _mismatch(
        supplied.iteration_descriptor_sha256 == fresh.iteration_descriptor_sha256,
        "MODULE_ITERATION_TRANSLATION_DESCRIPTOR_MISMATCH",
    )
    supplied_parts = _module_iteration_parts(evidence.execution_result)
    fresh_parts = _module_iteration_parts(result)
    for key, field, code in (
        ("steps", "iteration_steps_sha256", "MODULE_ITERATION_TRANSLATION_STEPS_MISMATCH"),
        ("source_maps", "execution_source_maps_sha256", "MODULE_ITERATION_TRANSLATION_SOURCE_MAP_MISMATCH"),
        ("traces", "execution_traces_sha256", "MODULE_ITERATION_TRANSLATION_TRACE_MISMATCH"),
        ("values", "execution_values_sha256", "MODULE_ITERATION_TRANSLATION_VALUE_MISMATCH"),
    ):
        _mismatch(
            _canonical_artifact(supplied_parts[key]) == _canonical_artifact(fresh_parts[key])
            and getattr(supplied, field) == getattr(fresh, field),
            code,
        )
    _mismatch(
        evidence.execution_result.export() == result.export()
        and _canonical_artifact(evidence.execution_result) == _canonical_artifact(result)
        and supplied.execution_result_sha256 == fresh.execution_result_sha256,
        "MODULE_ITERATION_TRANSLATION_EXECUTION_RESULT_MISMATCH",
    )
    _mismatch(
        supplied.claim_root_sha256 == fresh.claim_root_sha256,
        "MODULE_ITERATION_TRANSLATION_CLAIM_ROOT_MISMATCH",
    )
    return ModuleIterationTranslationValidationReceipt(
        evidence.descriptor.function.qualified_name,
        evidence.descriptor.count, fresh.claim_root_sha256, fresh.resolution_sha256,
        result.identity.environment_sha256, fresh.execution_result_sha256,
        fresh.iteration_steps_sha256, result.status, result.code,
        result.attempted_iterations, result.completed_iterations, len(result.call_steps),
    )


__all__ = [
    "MODULE_ITERATION_RECEIPT_FORMAT", "MODULE_ITERATION_TRANSLATION_FORMAT",
    "MODULE_RECEIPT_FORMAT", "MODULE_TRANSLATION_FORMAT", "ModuleIterationTranslationEvidence",
    "ModuleIterationTranslationStageIdentities", "ModuleIterationTranslationValidationReceipt",
    "ModuleTranslationEvidence", "ModuleTranslationStageIdentities",
    "ModuleTranslationValidationReceipt", "RECEIPT_FORMAT", "TRANSLATION_FORMAT",
    "TranslationEvidence", "TranslationExecutionResult", "TranslationStageIdentities",
    "TranslationValidationReceipt", "build_module_iteration_translation",
    "build_module_translation", "build_translation", "validate_module_iteration_translation",
    "validate_module_translation", "validate_translation",
]
