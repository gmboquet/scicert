"""Bounded source authoring, development execution, receipts, and replay.

This adapter composes only public syntax, typed lowering, module resolution,
and execution APIs.  It resolves only explicitly supplied source files, performs
no compilation, and issues no certificate.  Receipts bind exact source bytes and
deterministic local interpreter results; their digest detects edits but is not
a signature or authentication.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import tempfile
from typing import Any

from scicert.core.errors import VerificationError
from scicert.language import (
    execution, function_execution, functions, iteration, module_execution, modules, syntax, typed_ir,
)
from scicert.language.lowering import LoweredBinding


RECEIPT_FORMAT = "scicert-language-development-receipt/0.1"
MODULE_RECEIPT_FORMAT = "scicert-language-module-development-receipt/0.1"
MAX_RECEIPT_BYTES = 64_000_000
TRACE_EXPLANATION_LIMIT = 16
DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
EXACT_ARGUMENT = re.compile(
    r"[+-]?(?:[0-9]+/[0-9]+|[0-9]+(?:\.[0-9]*)?(?:[eE][+-]?[0-9]+)?|"
    r"\.[0-9]+(?:[eE][+-]?[0-9]+)?)"
)
RESOURCE_PARSE_CODES = frozenset({
    "BYTE_LIMIT", "RESOURCE_LIMIT", "DEPTH_LIMIT", "INTEGER_LIMIT", "STRING_LIMIT",
})
CLAIMS = {
    "evidence_class": "local-development-execution-evidence",
    "local_development_execution_evidence": True,
    "certificate_issued": False,
    "certificate_of_empirical_validity": False,
    "empirical_validity_established": False,
    "compilation_performed": False,
    "verified_compilation_established": False,
    "production_admitted": False,
    "qualification_established": False,
}
MODULE_CLAIMS = CLAIMS | {
    "evidence_class": "local-development-module-execution-evidence",
    "full_w40_established": False,
    "general_semantic_preservation_established": False,
    "native_execution_performed": False,
    "signed_evidence": False,
}
EXECUTION_LIMIT_CAP = {
    "max_steps": 100_000,
    "max_depth": 256,
    "max_array_elements": typed_ir.MAX_ARRAY_ELEMENTS,
}
INLINING_LIMIT_CAP = {
    "max_steps": 100_000,
    "max_depth": 128,
    "max_inlined_nodes": 100_000,
}
ITERATION_LIMIT_CAP = {"max_iterations": 1_024}
MODULE_EXECUTION_LIMIT_CAP = {
    "max_calls": 1_024,
    "max_depth": 128,
    "max_total_inlining_steps": 100_000,
    "max_total_execution_steps": 100_000,
}


class WorkflowError(Exception):
    """A deterministic user-facing failure with an explicit process category."""

    def __init__(
        self, code: str, message: str, *, exit_code: int = 1,
        diagnostic: dict[str, Any] | None = None,
    ):
        if exit_code not in (1, 2):
            raise ValueError("workflow errors must be valid outcomes or malformed inputs")
        self.code = code
        self.message = message
        self.exit_code = exit_code
        self.diagnostic = diagnostic
        super().__init__(f"{code}: {message}")


def _digest(raw: bytes) -> str:
    return "sha256:" + hashlib.sha256(raw).hexdigest()


def _compact_json(value: Any) -> bytes:
    return json.dumps(
        value, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False,
    ).encode("utf-8")


def json_bytes(value: Any) -> bytes:
    """The one deterministic receipt encoding, including its final newline."""

    return (json.dumps(
        value, sort_keys=True, indent=2, ensure_ascii=False, allow_nan=False,
    ) + "\n").encode("utf-8")


def digest_json(value: Any) -> str:
    return _digest(_compact_json(value))


def _pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate JSON key")
        result[key] = value
    return result


def _constant(value: str) -> None:
    raise ValueError("non-finite JSON number: " + value)


def _schema(condition: bool, message: str) -> None:
    if not condition:
        raise WorkflowError("RECEIPT_SCHEMA_INVALID", message, exit_code=2)


def _consistent(condition: bool, code: str, message: str) -> None:
    if not condition:
        raise WorkflowError(code, message)


def _bounded_limits(values: Any, caps: dict[str, int], label: str) -> dict[str, int]:
    _schema(type(values) is dict and set(values) == set(caps), f"{label} limits are malformed")
    for name, cap in caps.items():
        value = values[name]
        _schema(type(value) is int and 0 <= value <= cap, f"{label} limit {name} is outside its hard cap")
    return dict(values)


def make_execution_limits(**values: int) -> execution.ExecutionLimits:
    supplied = execution.DEFAULT_LIMITS.export() | values
    try:
        _bounded_limits(supplied, EXECUTION_LIMIT_CAP, "execution")
        return execution.ExecutionLimits(**supplied)
    except VerificationError as error:
        raise WorkflowError(error.code, "execution limits are invalid", exit_code=2) from None


def make_inlining_limits(**values: int) -> function_execution.InliningLimits:
    supplied = function_execution.DEFAULT_INLINING_LIMITS.export() | values
    try:
        _bounded_limits(supplied, INLINING_LIMIT_CAP, "inlining")
        return function_execution.InliningLimits(**supplied)
    except VerificationError as error:
        raise WorkflowError(error.code, "inlining limits are invalid", exit_code=2) from None


def make_iteration_limits(**values: int) -> iteration.IterationLimits:
    supplied = iteration.DEFAULT_ITERATION_LIMITS.export() | values
    try:
        _bounded_limits(supplied, ITERATION_LIMIT_CAP, "iteration")
        return iteration.IterationLimits(**supplied)
    except VerificationError as error:
        raise WorkflowError(error.code, "iteration limits are invalid", exit_code=2) from None


def make_module_execution_limits(**values: int) -> module_execution.ModuleExecutionLimits:
    supplied = module_execution.DEFAULT_MODULE_EXECUTION_LIMITS.export() | values
    try:
        _bounded_limits(supplied, MODULE_EXECUTION_LIMIT_CAP, "module execution")
        return module_execution.ModuleExecutionLimits(**supplied)
    except VerificationError as error:
        raise WorkflowError(error.code, "module execution limits are invalid", exit_code=2) from None


def binding_kind(binding: Any) -> str:
    if type(binding) is functions.FunctionCallBinding:
        return "function-call"
    if type(binding) is functions.IterationBinding:
        return "iteration"
    if type(binding) is LoweredBinding:
        return "closed-term"
    raise WorkflowError("UNSUPPORTED_BINDING", "binding is outside the executable authoring slice")


def checked_module_digest(module: functions.CheckedFunctionModule) -> str:
    return digest_json(module.export())


def check_source(raw: bytes) -> functions.CheckedFunctionModule:
    """Parse and type-check one source file without resolving any imports."""

    try:
        parsed = syntax.parse_module(raw)
    except syntax.ParseError as error:
        raise WorkflowError(
            error.code, error.message,
            exit_code=1 if error.code in RESOURCE_PARSE_CODES else 2,
            diagnostic=error.diagnostic(),
        ) from None
    if parsed.imports:
        declaration = parsed.imports[0]
        diagnostic = {
            "code": "UNSUPPORTED_IMPORT",
            "message": "this bounded workflow performs no module, package, network, or filesystem resolution",
            "source_sha256": parsed.source.sha256,
            "span": declaration.span.to_dict(),
        }
        raise WorkflowError(
            "UNSUPPORTED_IMPORT", diagnostic["message"], diagnostic=diagnostic,
        )
    try:
        checked = functions.lower_functions(parsed)
        for binding in checked.bindings:
            binding_kind(binding)
            if type(binding) is LoweredBinding:
                typed_ir.check(binding.expression)
        checked_module_digest(checked)
    except functions.LoweringError as error:
        raise WorkflowError(
            error.code, error.message, diagnostic=error.diagnostic(),
        ) from None
    except VerificationError as error:
        raise WorkflowError(error.code, "typed checking rejected the source") from None
    except RecursionError:
        raise WorkflowError("TYPED_CHECK_DEPTH_LIMIT", "typed checking exceeded its depth budget") from None
    return checked


def _binding(module: functions.CheckedFunctionModule, name: str) -> Any:
    for binding in module.bindings:
        if binding.name == name:
            return binding
    raise WorkflowError(
        "BINDING_NOT_FOUND", f"typed binding {name!r} does not exist; choose a module-level let binding",
    )


def _execute_with_module(
    module: functions.CheckedFunctionModule,
    name: str,
    execution_limits: execution.ExecutionLimits,
    inlining_limits: function_execution.InliningLimits,
    iteration_limits: iteration.IterationLimits,
) -> dict[str, Any]:
    binding = _binding(module, name)
    try:
        if type(binding) is functions.FunctionCallBinding:
            result = function_execution.execute_binding(
                module, name, limits=execution_limits, inlining_limits=inlining_limits,
            )
            document = result.export()
            kind = "function-call"
            used_inlining: dict[str, int] | None = inlining_limits.export()
        elif type(binding) is functions.IterationBinding:
            result = iteration.execute_iteration(
                module, binding.iteration, limits=execution_limits,
                inlining_limits=inlining_limits, iteration_limits=iteration_limits,
            )
            document = result.export()
            kind = "iteration"
            used_inlining = inlining_limits.export()
        elif type(binding) is LoweredBinding:
            ir_document = typed_ir.export(binding.expression)
            identity = execution.ExecutionIdentity(
                module.source.sha256, digest_json(ir_document), checked_module_digest(module),
            )
            result = execution.execute(binding.expression, identity, limits=execution_limits)
            document = result.export()
            kind = "closed-term"
            used_inlining = None
        else:
            raise WorkflowError("UNSUPPORTED_BINDING", "binding is outside the executable authoring slice")
    except VerificationError as error:
        raise WorkflowError(error.code, "bounded execution could not be constructed") from None
    except RecursionError:
        raise WorkflowError("EXECUTION_DEPTH_LIMIT", "execution exceeded its depth budget") from None
    payload = {
        "source": {
            "sha256": module.source.sha256,
            "byte_length": module.source.byte_length,
        },
        "module": {
            "language_version": module.language_version,
            "path": list(module.module_path),
            "version": module.module_version,
            "checked_module_sha256": checked_module_digest(module),
        },
        "binding": {"name": name, "kind": kind},
        "limits": {
            "execution": execution_limits.export(),
            "inlining": used_inlining,
        },
        "execution": document,
        "execution_sha256": digest_json(document),
        "claims": dict(CLAIMS),
    }
    return {
        "format": RECEIPT_FORMAT,
        "payload": payload,
        "payload_sha256": digest_json(payload),
    }


def execute_receipt(
    raw: bytes,
    name: str = "result",
    *,
    execution_limits: execution.ExecutionLimits | None = None,
    inlining_limits: function_execution.InliningLimits | None = None,
    iteration_limits: iteration.IterationLimits | None = None,
) -> dict[str, Any]:
    """Type-check and execute one named binding, returning a complete receipt."""

    if type(raw) is not bytes:
        raise WorkflowError("SOURCE_BYTES_REQUIRED", "source input must be original bytes", exit_code=2)
    if type(name) is not str or not name:
        raise WorkflowError("BINDING_NAME_INVALID", "binding name must be nonempty", exit_code=2)
    execution_budget = execution.DEFAULT_LIMITS if execution_limits is None else execution_limits
    inlining_budget = (
        function_execution.DEFAULT_INLINING_LIMITS if inlining_limits is None else inlining_limits
    )
    iteration_budget = (
        iteration.DEFAULT_ITERATION_LIMITS if iteration_limits is None else iteration_limits
    )
    if type(execution_budget) is not execution.ExecutionLimits:
        raise WorkflowError("EXECUTION_LIMIT", "invalid execution limits", exit_code=2)
    if type(inlining_budget) is not function_execution.InliningLimits:
        raise WorkflowError("INLINING_LIMIT", "invalid inlining limits", exit_code=2)
    if type(iteration_budget) is not iteration.IterationLimits:
        raise WorkflowError("ITERATION_LIMIT", "invalid iteration limits", exit_code=2)
    _bounded_limits(execution_budget.export(), EXECUTION_LIMIT_CAP, "execution")
    _bounded_limits(inlining_budget.export(), INLINING_LIMIT_CAP, "inlining")
    _bounded_limits(iteration_budget.export(), ITERATION_LIMIT_CAP, "iteration")
    module = check_source(raw)
    return _execute_with_module(module, name, execution_budget, inlining_budget, iteration_budget)


@dataclass(frozen=True, slots=True)
class ModulePreparation:
    """A checked root request over explicitly supplied original module bytes."""

    root: modules.ModuleArtifact
    dependencies: tuple[modules.ModuleArtifact, ...]
    resolution: modules.ModuleResolution
    checked_modules: tuple[functions.CheckedFunctionModule, ...]
    descriptor: module_execution.QualifiedCall
    arguments: tuple[str, ...]


def _parse_source(raw: bytes, label: str) -> syntax.Module:
    if type(raw) is not bytes:
        raise WorkflowError("SOURCE_BYTES_REQUIRED", f"{label} input must be original bytes", exit_code=2)
    try:
        return syntax.parse_module(raw)
    except syntax.ParseError as error:
        raise WorkflowError(
            error.code, f"{label}: {error.message}",
            exit_code=1 if error.code in RESOURCE_PARSE_CODES else 2,
            diagnostic=error.diagnostic(),
        ) from None


def _source_record(artifact: modules.ModuleArtifact) -> dict[str, Any]:
    return {
        "path": list(artifact.path), "version": artifact.version,
        "sha256": artifact.source_sha256, "byte_length": artifact.module.source.byte_length,
    }


def _module_argument(text: str, parameter_type: Any, source: str) -> typed_ir.Expr:
    if type(text) is not str or not text or len(text) > 256:
        raise WorkflowError("ARGUMENT_LITERAL_INVALID", "argument literals must be nonempty bounded text", exit_code=2)
    span = typed_ir.SourceSpan(source, 0, 0)
    if type(parameter_type) is typed_ir.BoolType:
        if text not in {"true", "false"}:
            raise WorkflowError(
                "ARGUMENT_LITERAL_INVALID", "Boolean arguments must be exactly 'true' or 'false'", exit_code=2,
            )
        return typed_ir.BooleanLiteral(text == "true", span)
    if type(parameter_type) not in (typed_ir.ScalarType, typed_ir.QuantityType):
        raise WorkflowError(
            "UNSUPPORTED_ARGUMENT_TYPE",
            "module CLI arguments are limited to closed exact scalar, Boolean, and quantity literals",
            exit_code=2,
        )
    if EXACT_ARGUMENT.fullmatch(text) is None:
        raise WorkflowError(
            "ARGUMENT_LITERAL_INVALID",
            f"expected an exact integer, rational, or decimal literal, got {text!r}", exit_code=2,
        )
    exponent = re.search(r"[eE]([+-]?[0-9]+)$", text)
    if exponent is not None and (
        len(exponent.group(1).lstrip("+-")) > 4 or abs(int(exponent.group(1))) > 1_024
    ):
        raise WorkflowError("ARGUMENT_LITERAL_INVALID", "decimal exponent exceeds its hard cap", exit_code=2)
    try:
        value = Fraction(text)
        if type(parameter_type) is typed_ir.ScalarType:
            return typed_ir.ScalarLiteral(value, span)
        return typed_ir.QuantityLiteral(parameter_type, value, span)
    except (ValueError, ZeroDivisionError):
        raise WorkflowError("ARGUMENT_LITERAL_INVALID", f"invalid exact numeric literal {text!r}", exit_code=2) from None
    except VerificationError as error:
        raise WorkflowError(error.code, "argument literal is outside the admitted type or resource bounds", exit_code=2) from None


def check_module_sources(
    raw: bytes,
    dependency_raws: tuple[bytes, ...] | list[bytes] = (),
    function: str = "result",
    arguments: tuple[str, ...] | list[str] = (),
) -> ModulePreparation:
    """Resolve, type-check, and bind one root function without executing it."""

    if type(dependency_raws) not in (tuple, list) or type(arguments) not in (tuple, list):
        raise WorkflowError("MODULE_REQUEST_INVALID", "dependencies and arguments must be finite sequences", exit_code=2)
    if type(function) is not str or not function:
        raise WorkflowError("FUNCTION_NAME_INVALID", "root function name must be nonempty", exit_code=2)
    root_ast = _parse_source(raw, "root source")
    dependency_asts = [_parse_source(item, "dependency source") for item in dependency_raws]
    parsed = [root_ast, *dependency_asts]
    by_key: dict[tuple[tuple[str, ...], str], syntax.Module] = {}
    for item in parsed:
        key = item.module.path, item.module.version
        if key in by_key:
            raise WorkflowError(
                "MODULE_CONFLICT", f"multiple supplied sources declare {'.'.join(key[0])}@{key[1]}", exit_code=2,
            )
        by_key[key] = item
    ordered = sorted(parsed, key=lambda item: (item.module.path, item.module.version, item.source.sha256))
    artifacts: dict[tuple[tuple[str, ...], str], modules.ModuleArtifact] = {}
    try:
        pending = list(ordered)
        while pending:
            remaining = []
            progressed = False
            for item in pending:
                key = item.module.path, item.module.version
                if not all((entry.path, entry.version) in artifacts for entry in item.imports):
                    remaining.append(item)
                    continue
                artifact = modules.describe_module(
                    item, supplied_modules=tuple(artifacts[name] for name in sorted(artifacts)),
                )
                artifacts[key] = artifact
                progressed = True
            if not progressed:
                first = remaining[0]
                missing = next((
                    entry for entry in first.imports if (entry.path, entry.version) not in by_key
                ), None)
                if missing is not None:
                    raise WorkflowError(
                        "DANGLING_DEPENDENCY",
                        f"no supplied source for {'.'.join(missing.path)}@{missing.version}",
                    )
                raise WorkflowError("MODULE_CYCLE", "supplied module imports contain a cycle")
            pending = remaining
        root = artifacts[(root_ast.module.path, root_ast.module.version)]
        root_declaration = modules.DependencyDeclaration.for_module(root)
        resolution = modules.resolve_modules(list(artifacts.values()), [root_declaration])
        if len(resolution.modules) != len(artifacts):
            unused = sorted(set(artifacts) - {item.key for item in resolution.modules})
            name = f"{'.'.join(unused[0][0])}@{unused[0][1]}"
            raise WorkflowError("UNUSED_DEPENDENCY", f"supplied dependency {name} is outside the root closure", exit_code=2)
        checked_modules = module_execution.lower_resolved_functions(resolution)
        root_checked = next(item for item in checked_modules if item.source == root.module.source)
        matches = [item for item in root_checked.functions if item.name == function]
        if not matches:
            raise WorkflowError("UNKNOWN_FUNCTION", f"root function {function!r} does not exist")
        if len(matches) != 1:
            raise WorkflowError("AMBIGUOUS_FUNCTION", f"root function {function!r} is ambiguous")
        target = matches[0]
        if len(arguments) != len(target.parameters):
            raise WorkflowError(
                "FUNCTION_ARITY",
                f"root function {function!r} expects {len(target.parameters)} arguments, got {len(arguments)}",
                exit_code=2,
            )
        exact_arguments = tuple(
            _module_argument(text, parameter.type, root.source_sha256)
            for text, parameter in zip(arguments, target.parameters, strict=True)
        )
        for argument in exact_arguments:
            typed_ir.check(argument)
        descriptor = module_execution.QualifiedCall(
            module_execution.QualifiedFunction.for_module(root, function), exact_arguments,
        )
        descriptor.export()
    except WorkflowError:
        raise
    except VerificationError as error:
        raise WorkflowError(error.code, "module resolution or typed checking rejected the supplied sources") from None
    except RecursionError:
        raise WorkflowError("MODULE_CHECK_DEPTH_LIMIT", "module checking exceeded its depth budget") from None
    dependencies = tuple(
        artifacts[(item.module.path, item.module.version)] for item in dependency_asts
    )
    return ModulePreparation(
        root, dependencies, resolution, checked_modules, descriptor, tuple(arguments),
    )


def _module_payload(
    preparation: ModulePreparation,
    document: dict[str, Any],
    limits: module_execution.ModuleExecutionLimits,
    inlining_limits: function_execution.InliningLimits,
    execution_limits: execution.ExecutionLimits,
) -> dict[str, Any]:
    return {
        "sources": {
            "root": _source_record(preparation.root),
            "dependencies": [_source_record(item) for item in preparation.dependencies],
        },
        "resolution": preparation.resolution.export(),
        "request": {
            "function": preparation.descriptor.function.function,
            "arguments": list(preparation.arguments),
            "literal_span": "zero-length synthetic span bound to root source identity; not source text",
        },
        "limits": {
            "module_execution": limits.export(),
            "inlining": inlining_limits.export(),
            "execution": execution_limits.export(),
        },
        "execution": document,
        "execution_sha256": digest_json(document),
        "claims": dict(MODULE_CLAIMS),
    }


def execute_module_receipt(
    raw: bytes,
    dependency_raws: tuple[bytes, ...] | list[bytes] = (),
    function: str = "result",
    arguments: tuple[str, ...] | list[str] = (),
    *,
    limits: module_execution.ModuleExecutionLimits | None = None,
    inlining_limits: function_execution.InliningLimits | None = None,
    execution_limits: execution.ExecutionLimits | None = None,
) -> dict[str, Any]:
    """Execute a source-qualified root and retain its complete local evidence."""

    aggregate = module_execution.DEFAULT_MODULE_EXECUTION_LIMITS if limits is None else limits
    inlining = function_execution.DEFAULT_INLINING_LIMITS if inlining_limits is None else inlining_limits
    interpreter = execution.DEFAULT_LIMITS if execution_limits is None else execution_limits
    if type(aggregate) is not module_execution.ModuleExecutionLimits:
        raise WorkflowError("MODULE_EXECUTION_LIMIT", "invalid module execution limits", exit_code=2)
    if type(inlining) is not function_execution.InliningLimits:
        raise WorkflowError("INLINING_LIMIT", "invalid inlining limits", exit_code=2)
    if type(interpreter) is not execution.ExecutionLimits:
        raise WorkflowError("EXECUTION_LIMIT", "invalid execution limits", exit_code=2)
    _bounded_limits(aggregate.export(), MODULE_EXECUTION_LIMIT_CAP, "module execution")
    _bounded_limits(inlining.export(), INLINING_LIMIT_CAP, "inlining")
    _bounded_limits(interpreter.export(), EXECUTION_LIMIT_CAP, "execution")
    preparation = check_module_sources(raw, dependency_raws, function, arguments)
    try:
        result = module_execution.execute_source(
            preparation.resolution, preparation.checked_modules, preparation.descriptor,
            limits=aggregate, inlining_limits=inlining, execution_limits=interpreter,
        )
        document = result.export()
    except VerificationError as error:
        raise WorkflowError(error.code, "bounded module execution could not be constructed") from None
    except RecursionError:
        raise WorkflowError("MODULE_EXECUTION_DEPTH_LIMIT", "module execution exceeded its depth budget") from None
    payload = _module_payload(preparation, document, aggregate, inlining, interpreter)
    return {
        "format": MODULE_RECEIPT_FORMAT,
        "payload": payload,
        "payload_sha256": digest_json(payload),
    }


def _validate_iteration_execution(payload: dict[str, Any]) -> None:
    document = payload["execution"]
    counts = document.get("iteration")
    _schema(
        type(counts) is dict and set(counts) == {
            "requested_count", "attempted_iterations", "completed_iterations", "limits",
        },
        "iteration counts or limits are malformed",
    )
    _bounded_limits(counts["limits"], ITERATION_LIMIT_CAP, "iteration")
    for name in ("requested_count", "attempted_iterations", "completed_iterations"):
        _schema(type(counts[name]) is int and counts[name] >= 0, f"iteration {name} is malformed")
    steps = document.get("steps")
    _schema(type(steps) is list, "iteration attempt history must be a list")
    requested = counts["requested_count"]
    attempted = counts["attempted_iterations"]
    completed = counts["completed_iterations"]
    _consistent(
        (bool(steps) and len(steps) == attempted + 1)
        or (not steps and attempted == completed == 0),
        "RECEIPT_ITERATION_HISTORY", "iteration attempted count does not match retained history",
    )
    for index, step in enumerate(steps):
        _schema(
            type(step) is dict and step.get("iteration") == index
            and step.get("status") in {"success", "unsupported", "failure", "resource"},
            "iteration step index or status is malformed",
        )
        identity = step.get("identity")
        _schema(type(identity) is dict, "iteration step identity is missing")
        _consistent(
            identity.get("source_sha256") == payload["source"]["sha256"]
            and identity.get("environment_sha256") == payload["module"]["checked_module_sha256"],
            "RECEIPT_ITERATION_HISTORY", "iteration step identity differs from its source or module",
        )
    _consistent(
        completed == sum(step["status"] == "success" for step in steps[1:]),
        "RECEIPT_ITERATION_HISTORY", "iteration completed count does not match successful attempts",
    )
    if document["status"] == "success":
        _consistent(
            requested == attempted == completed and len(steps) == requested + 1
            and all(step["status"] == "success" for step in steps),
            "RECEIPT_ITERATION_HISTORY", "successful iteration did not retain every requested attempt",
        )
    elif steps and document["code"] != "ITERATION_IR_REQUIRED":
        _consistent(
            steps[-1]["status"] == document["status"] and steps[-1].get("code") == document["code"],
            "RECEIPT_ITERATION_HISTORY", "iteration outcome differs from its final retained attempt",
        )


def _validate_execution(payload: dict[str, Any]) -> None:
    binding = payload["binding"]
    document = payload["execution"]
    kind = binding["kind"]
    expected_format = {
        "function-call": function_execution.EXPORT_FORMAT,
        "iteration": iteration.EXPORT_FORMAT,
        "closed-term": execution.EXPORT_FORMAT,
    }[kind]
    _schema(type(document) is dict, "execution result must be an object")
    _consistent(
        document.get("format") == expected_format,
        "RECEIPT_BINDING_CONFLICT", "receipt binding kind and execution format disagree",
    )
    status = document.get("status")
    _schema(status in {"success", "unsupported", "failure", "resource"}, "execution status is malformed")
    _schema(
        (status == "success") == (document.get("code") is None)
        and (status == "success") == (document.get("value") is not None),
        "execution status, code, and value are inconsistent",
    )
    identity = document.get("identity")
    _schema(type(identity) is dict, "execution identity is missing")
    _consistent(
        identity.get("source_sha256") == payload["source"]["sha256"],
        "RECEIPT_SOURCE_CONFLICT", "receipt source and execution identity disagree",
    )
    _consistent(
        identity.get("environment_sha256") == payload["module"]["checked_module_sha256"],
        "RECEIPT_ENVIRONMENT_CONFLICT", "checked module and execution environment disagree",
    )
    if kind in {"function-call", "iteration"}:
        # The module-level binding name and the invoked function are distinct:
        # ``let result = shifted_average(...)`` executes ``shifted_average``.
        _schema(
            type(document.get("function")) is str and bool(document["function"]),
            "executed function name is malformed",
        )
        inlining_matches = (
            document.get("inlining_limits") == payload["limits"]["inlining"]
            if kind == "iteration" else
            type(document.get("inlining")) is dict
            and document["inlining"].get("limits") == payload["limits"]["inlining"]
        )
        _consistent(
            document.get("execution_limits") == payload["limits"]["execution"]
            and inlining_matches,
            "RECEIPT_LIMIT_CONFLICT", "receipt and execution limits disagree",
        )
        if kind == "iteration":
            _validate_iteration_execution(payload)
    else:
        _consistent(
            document.get("limits") == payload["limits"]["execution"]
            and payload["limits"]["inlining"] is None,
            "RECEIPT_LIMIT_CONFLICT", "receipt and execution limits disagree",
        )


def _validate_single_receipt(document: Any) -> dict[str, Any]:
    """Validate the original single-module receipt schema without relaxing it."""

    _schema(
        type(document) is dict
        and set(document) == {"format", "payload", "payload_sha256"}
        and document.get("format") == RECEIPT_FORMAT,
        "receipt envelope or format is invalid",
    )
    payload = document["payload"]
    _schema(type(payload) is dict, "receipt payload must be an object")
    _schema(set(payload) == {
        "source", "module", "binding", "limits", "execution", "execution_sha256", "claims",
    }, "receipt payload fields are invalid")
    _schema(
        type(document["payload_sha256"]) is str
        and DIGEST.fullmatch(document["payload_sha256"]) is not None,
        "receipt payload digest is malformed",
    )
    _consistent(
        document["payload_sha256"] == digest_json(payload),
        "RECEIPT_PAYLOAD_CHANGED", "receipt payload does not match its recorded digest",
    )
    source, module, binding, limits = (
        payload[name] for name in ("source", "module", "binding", "limits")
    )
    _schema(
        type(source) is dict and set(source) == {"sha256", "byte_length"}
        and type(source["sha256"]) is str and DIGEST.fullmatch(source["sha256"]) is not None
        and type(source["byte_length"]) is int and source["byte_length"] >= 0,
        "receipt source identity is malformed",
    )
    _schema(
        type(module) is dict
        and set(module) == {"language_version", "path", "version", "checked_module_sha256"}
        and type(module["language_version"]) is str
        and type(module["path"]) is list and all(type(part) is str for part in module["path"])
        and type(module["version"]) is str
        and type(module["checked_module_sha256"]) is str
        and DIGEST.fullmatch(module["checked_module_sha256"]) is not None,
        "receipt module identity is malformed",
    )
    _schema(
        type(binding) is dict and set(binding) == {"name", "kind"}
        and type(binding["name"]) is str and bool(binding["name"])
        and binding["kind"] in {"closed-term", "function-call", "iteration"},
        "receipt binding is malformed",
    )
    _schema(
        type(limits) is dict and set(limits) == {"execution", "inlining"},
        "receipt limits are malformed",
    )
    _bounded_limits(limits["execution"], EXECUTION_LIMIT_CAP, "execution")
    if binding["kind"] in {"function-call", "iteration"}:
        _bounded_limits(limits["inlining"], INLINING_LIMIT_CAP, "inlining")
    else:
        _schema(limits["inlining"] is None, "closed-term inlining limits must be null")
    _consistent(payload["claims"] == CLAIMS, "RECEIPT_CLAIMS_CHANGED", "receipt evidence claims were changed")
    _schema(
        type(payload["execution_sha256"]) is str
        and DIGEST.fullmatch(payload["execution_sha256"]) is not None,
        "execution digest is malformed",
    )
    _consistent(
        payload["execution_sha256"] == digest_json(payload["execution"]),
        "RECEIPT_EXECUTION_CHANGED", "execution result does not match its recorded digest",
    )
    _validate_execution(payload)
    return document


def _validate_source_record(record: Any, label: str) -> None:
    _schema(
        type(record) is dict and set(record) == {"path", "version", "sha256", "byte_length"}
        and type(record["path"]) is list and bool(record["path"])
        and all(type(part) is str and bool(part) for part in record["path"])
        and type(record["version"]) is str and bool(record["version"])
        and type(record["sha256"]) is str and DIGEST.fullmatch(record["sha256"]) is not None
        and type(record["byte_length"]) is int and record["byte_length"] >= 0,
        f"{label} source identity is malformed",
    )


def _validate_module_receipt(document: Any) -> dict[str, Any]:
    payload = document["payload"]
    _schema(type(payload) is dict, "module receipt payload must be an object")
    _schema(set(payload) == {
        "sources", "resolution", "request", "limits", "execution", "execution_sha256", "claims",
    }, "module receipt payload fields are invalid")
    _schema(
        type(document["payload_sha256"]) is str
        and DIGEST.fullmatch(document["payload_sha256"]) is not None,
        "receipt payload digest is malformed",
    )
    _consistent(
        document["payload_sha256"] == digest_json(payload),
        "RECEIPT_PAYLOAD_CHANGED", "receipt payload does not match its recorded digest",
    )
    sources = payload["sources"]
    _schema(type(sources) is dict and set(sources) == {"root", "dependencies"}, "module sources are malformed")
    _validate_source_record(sources["root"], "root")
    _schema(type(sources["dependencies"]) is list, "dependency source identities must be a list")
    for record in sources["dependencies"]:
        _validate_source_record(record, "dependency")
    source_keys = [
        (tuple(item["path"]), item["version"])
        for item in [sources["root"], *sources["dependencies"]]
    ]
    _schema(len(source_keys) == len(set(source_keys)), "module source path/version identities are duplicated")
    resolution = payload["resolution"]
    _schema(
        type(resolution) is dict and resolution.get("format") == modules.RESOLUTION_FORMAT
        and type(resolution.get("identity")) is str
        and DIGEST.fullmatch(resolution["identity"]) is not None
        and type(resolution.get("modules")) is list
        and type(resolution.get("module_identities")) is list
        and len(resolution["modules"]) == len(resolution["module_identities"])
        and all(type(identity) is str and DIGEST.fullmatch(identity) is not None
                for identity in resolution["module_identities"])
        and all(
            type(item) is dict
            and type(item.get("source_sha256")) is str
            and DIGEST.fullmatch(item["source_sha256"]) is not None
            for item in resolution["modules"]
        ),
        "module resolution is malformed",
    )
    expected_sources = {item["source_sha256"] for item in resolution["modules"]}
    _consistent(
        expected_sources == {
            sources["root"]["sha256"], *(item["sha256"] for item in sources["dependencies"])
        },
        "RECEIPT_SOURCE_CONFLICT", "module resolution and original source identities disagree",
    )
    request = payload["request"]
    _schema(
        type(request) is dict and set(request) == {"function", "arguments", "literal_span"}
        and type(request["function"]) is str and bool(request["function"])
        and type(request["arguments"]) is list
        and all(type(item) is str and 0 < len(item) <= 256 for item in request["arguments"])
        and type(request["literal_span"]) is str,
        "root function request is malformed",
    )
    limits = payload["limits"]
    _schema(
        type(limits) is dict and set(limits) == {"module_execution", "inlining", "execution"},
        "module receipt limits are malformed",
    )
    _bounded_limits(limits["module_execution"], MODULE_EXECUTION_LIMIT_CAP, "module execution")
    _bounded_limits(limits["inlining"], INLINING_LIMIT_CAP, "inlining")
    _bounded_limits(limits["execution"], EXECUTION_LIMIT_CAP, "execution")
    _consistent(
        payload["claims"] == MODULE_CLAIMS,
        "RECEIPT_CLAIMS_CHANGED", "module receipt evidence claims were changed",
    )
    _schema(
        type(payload["execution_sha256"]) is str
        and DIGEST.fullmatch(payload["execution_sha256"]) is not None,
        "execution digest is malformed",
    )
    _consistent(
        payload["execution_sha256"] == digest_json(payload["execution"]),
        "RECEIPT_EXECUTION_CHANGED", "execution result does not match its recorded digest",
    )
    result = payload["execution"]
    _schema(
        type(result) is dict and result.get("format") == module_execution.EXPORT_FORMAT
        and result.get("status") in {"success", "unsupported", "failure", "resource"}
        and (result.get("status") == "success") == (result.get("code") is None)
        and (result.get("status") == "success") == (result.get("value") is not None)
        and type(result.get("call")) is dict and type(result.get("identity")) is dict
        and type(result.get("steps")) is list and type(result.get("trace")) is list,
        "module execution result is malformed",
    )
    identity = result["identity"]
    _consistent(
        identity.get("resolution_sha256") == resolution["identity"]
        and identity.get("root_source_sha256") == sources["root"]["sha256"]
        and identity.get("descriptor_sha256") == digest_json(result["call"]),
        "RECEIPT_IDENTITY_CONFLICT", "module execution and receipt identities disagree",
    )
    expected_modules = [
        {**module, "module_sha256": module_identity}
        for module, module_identity in zip(
            resolution["modules"], resolution["module_identities"], strict=True,
        )
    ]
    _consistent(
        identity.get("modules") == expected_modules,
        "RECEIPT_ENVIRONMENT_CONFLICT", "module execution and resolution artifacts disagree",
    )
    _consistent(
        result.get("limits") == limits["module_execution"]
        and result.get("inlining_limits") == limits["inlining"]
        and result.get("execution_limits") == limits["execution"],
        "RECEIPT_LIMIT_CONFLICT", "module receipt and execution limits disagree",
    )
    call = result["call"]
    function = call.get("function")
    _schema(type(function) is dict and type(call.get("arguments")) is list, "root call descriptor is malformed")
    _consistent(
        call.get("descriptor_origin") == "source-qualified-composition"
        and function.get("function") == request["function"]
        and len(call["arguments"]) == len(request["arguments"]),
        "RECEIPT_DESCRIPTOR_CONFLICT", "root request and execution descriptor disagree",
    )
    for index, step in enumerate(result["steps"]):
        _schema(
            type(step) is dict and step.get("index") == index
            and type(step.get("depth")) is int and step["depth"] >= 1
            and type(step.get("function")) is dict and type(step.get("result")) is dict,
            "module execution step is malformed",
        )
        step_result = step["result"]
        interpreted = step_result.get("interpreter_result")
        _schema(
            type(step_result.get("inlining")) is dict
            and type(step_result["inlining"].get("source_map")) is list
            and type(step_result.get("identity")) is dict
            and (interpreted is None or (
                type(interpreted) is dict and type(interpreted.get("trace")) is list
            )),
            "module step source map, identity, or trace history is missing",
        )
        _consistent(
            step_result["identity"].get("source_sha256")
            == step["function"].get("source_sha256"),
            "RECEIPT_SOURCE_CONFLICT", "module step and delegated execution sources disagree",
        )
    return document


def validate_receipt(document: Any) -> dict[str, Any]:
    """Validate the exact single- or multi-module development receipt format."""

    _schema(
        type(document) is dict and set(document) == {"format", "payload", "payload_sha256"}
        and document.get("format") in {RECEIPT_FORMAT, MODULE_RECEIPT_FORMAT},
        "receipt envelope or format is invalid",
    )
    if document["format"] == RECEIPT_FORMAT:
        return _validate_single_receipt(document)
    return _validate_module_receipt(document)


def parse_receipt(raw: bytes) -> dict[str, Any]:
    """Decode strict JSON and require the deterministic original receipt bytes."""

    try:
        document = json.loads(
            raw.decode("utf-8"), object_pairs_hook=_pairs, parse_constant=_constant,
        )
    except (UnicodeDecodeError, json.JSONDecodeError, ValueError):
        raise WorkflowError("RECEIPT_JSON_INVALID", "receipt is not strict UTF-8 JSON", exit_code=2) from None
    validate_receipt(document)
    _consistent(
        raw == json_bytes(document),
        "RECEIPT_ENCODING_CHANGED", "receipt bytes are not the deterministic issued encoding",
    )
    return document


def replay(raw: bytes, receipt: dict[str, Any]) -> dict[str, Any]:
    """Recompute a receipt from current source and reject every stale identity."""

    validate_receipt(receipt)
    if receipt["format"] != RECEIPT_FORMAT:
        raise WorkflowError(
            "MODULE_REPLAY_REQUIRED", "module receipts require their explicit dependency sources", exit_code=2,
        )
    payload = receipt["payload"]
    actual_source = _digest(raw)
    _consistent(
        actual_source == payload["source"]["sha256"]
        and len(raw) == payload["source"]["byte_length"],
        "REPLAY_SOURCE_STALE",
        f"source changed: receipt {payload['source']['sha256']}, current {actual_source}",
    )
    module = check_source(raw)
    current_module = {
        "language_version": module.language_version,
        "path": list(module.module_path),
        "version": module.module_version,
        "checked_module_sha256": checked_module_digest(module),
    }
    _consistent(
        current_module == payload["module"],
        "REPLAY_CHECKED_MODULE_CHANGED", "current typed module differs from the receipt",
    )
    execution_budget = make_execution_limits(**payload["limits"]["execution"])
    inlining_values = payload["limits"]["inlining"]
    inlining_budget = make_inlining_limits(**(
        function_execution.DEFAULT_INLINING_LIMITS.export() if inlining_values is None else inlining_values
    ))
    iteration_values = (
        payload["execution"]["iteration"]["limits"]
        if payload["binding"]["kind"] == "iteration"
        else iteration.DEFAULT_ITERATION_LIMITS.export()
    )
    iteration_budget = make_iteration_limits(**iteration_values)
    fresh = _execute_with_module(
        module, payload["binding"]["name"], execution_budget, inlining_budget, iteration_budget,
    )
    _consistent(
        fresh["payload"]["execution"] == payload["execution"],
        "REPLAY_RESULT_MISMATCH",
        f"execution changed: receipt {payload['execution_sha256']}, current {fresh['payload']['execution_sha256']}",
    )
    _consistent(
        fresh["payload"] == payload,
        "REPLAY_RECEIPT_MISMATCH", "recomputed receipt payload differs from the supplied receipt",
    )
    return fresh


def replay_modules(
    raw: bytes,
    dependency_raws: tuple[bytes, ...] | list[bytes],
    receipt: dict[str, Any],
) -> dict[str, Any]:
    """Recompute a module receipt from original root and dependency bytes."""

    validate_receipt(receipt)
    if receipt["format"] != MODULE_RECEIPT_FORMAT:
        raise WorkflowError(
            "MODULE_RECEIPT_REQUIRED", "dependency options require a module development receipt", exit_code=2,
        )
    if type(raw) is not bytes or type(dependency_raws) not in (tuple, list):
        raise WorkflowError("SOURCE_BYTES_REQUIRED", "replay inputs must be original source bytes", exit_code=2)
    payload = receipt["payload"]
    expected_root = payload["sources"]["root"]
    actual_source = _digest(raw)
    _consistent(
        actual_source == expected_root["sha256"] and len(raw) == expected_root["byte_length"],
        "REPLAY_SOURCE_STALE",
        f"root source changed: receipt {expected_root['sha256']}, current {actual_source}",
    )
    current_dependencies = [_parse_source(item, "dependency source") for item in dependency_raws]
    current_by_key = {}
    for item in current_dependencies:
        key = item.module.path, item.module.version
        _consistent(
            key not in current_by_key,
            "REPLAY_DEPENDENCY_SET_CHANGED", f"duplicate current dependency {'.'.join(key[0])}@{key[1]}",
        )
        current_by_key[key] = item
    expected_by_key = {
        (tuple(item["path"]), item["version"]): item for item in payload["sources"]["dependencies"]
    }
    for key, expected in expected_by_key.items():
        current = current_by_key.get(key)
        _consistent(
            current is not None,
            "REPLAY_DEPENDENCY_MISSING", f"missing dependency {'.'.join(key[0])}@{key[1]}",
        )
        _consistent(
            current.source.sha256 == expected["sha256"]
            and current.source.byte_length == expected["byte_length"],
            "REPLAY_DEPENDENCY_STALE",
            f"dependency {'.'.join(key[0])}@{key[1]} changed: "
            f"receipt {expected['sha256']}, current {current.source.sha256}",
        )
    _consistent(
        set(current_by_key) == set(expected_by_key),
        "REPLAY_DEPENDENCY_SET_CHANGED", "current dependency module set differs from the receipt",
    )
    preparation = check_module_sources(
        raw, dependency_raws, payload["request"]["function"], payload["request"]["arguments"],
    )
    _consistent(
        preparation.resolution.export() == payload["resolution"],
        "REPLAY_RESOLUTION_MISMATCH", "recomputed module resolution differs from the receipt",
    )
    aggregate = make_module_execution_limits(**payload["limits"]["module_execution"])
    inlining = make_inlining_limits(**payload["limits"]["inlining"])
    interpreter = make_execution_limits(**payload["limits"]["execution"])
    try:
        result = module_execution.execute_source(
            preparation.resolution, preparation.checked_modules, preparation.descriptor,
            limits=aggregate, inlining_limits=inlining, execution_limits=interpreter,
        )
        document = result.export()
    except VerificationError as error:
        raise WorkflowError(error.code, "bounded module replay could not be constructed") from None
    except RecursionError:
        raise WorkflowError("MODULE_EXECUTION_DEPTH_LIMIT", "module replay exceeded its depth budget") from None
    fresh_payload = _module_payload(preparation, document, aggregate, inlining, interpreter)
    _consistent(
        document == payload["execution"],
        "REPLAY_RESULT_MISMATCH",
        f"execution changed: receipt {payload['execution_sha256']}, current {digest_json(document)}",
    )
    _consistent(
        fresh_payload == payload,
        "REPLAY_RECEIPT_MISMATCH", "recomputed module receipt payload differs from the supplied receipt",
    )
    return {
        "format": MODULE_RECEIPT_FORMAT,
        "payload": fresh_payload,
        "payload_sha256": digest_json(fresh_payload),
    }


def _explain_single(receipt: dict[str, Any]) -> str:
    """Render the original single-module explanation."""

    validate_receipt(receipt)
    payload = receipt["payload"]
    module, binding, result = payload["module"], payload["binding"], payload["execution"]
    lines = [
        "Local development execution evidence — NOT a certificate.",
        f"Source SHA-256: {payload['source']['sha256']} ({payload['source']['byte_length']} bytes)",
        f"Module: {'.'.join(module['path'])} version {module['version']}",
        f"Checked module SHA-256: {module['checked_module_sha256']}",
        f"Binding: {binding['name']} ({binding['kind']})",
        f"Outcome: {result['status']}" + ("" if result["code"] is None else f" ({result['code']})"),
        "Value: " + json.dumps(result["value"], sort_keys=True, ensure_ascii=False, separators=(",", ":")),
        f"Execution SHA-256: {payload['execution_sha256']}",
        "Limits: " + json.dumps(payload["limits"], sort_keys=True, separators=(",", ":")),
    ]
    if binding["kind"] == "iteration":
        counts = result["iteration"]
        lines.append(
            f"Iteration requested/attempted/completed: {counts['requested_count']}/"
            f"{counts['attempted_iterations']}/{counts['completed_iterations']}; "
            f"global cap {counts['limits']['max_iterations']}"
        )
        for step in result["steps"]:
            outcome = step["status"] + ("" if step["code"] is None else f" ({step['code']})")
            value = json.dumps(step["value"], sort_keys=True, ensure_ascii=False, separators=(",", ":"))
            interpreted = step["interpreter_result"]
            interpreter_steps = "not invoked" if interpreted is None else str(interpreted["steps"])
            lines.append(
                f"  iteration {step['iteration']} ({step['phase']}): {outcome}; "
                f"interpreter steps={interpreter_steps}; value={value}"
            )
        if not result["steps"]:
            lines.append("  no initial value or iteration attempt was executed")
    else:
        interpreted = result if binding["kind"] == "closed-term" else result["interpreter_result"]
        if interpreted is not None:
            lines.append(f"Interpreter steps: {interpreted['steps']}; trace events: {len(interpreted['trace'])}")
            trace = interpreted["trace"][:TRACE_EXPLANATION_LIMIT]
            for event in trace:
                outcome = event["outcome"] + ("" if event["code"] is None else f" ({event['code']})")
                value = json.dumps(event["value"], sort_keys=True, ensure_ascii=False, separators=(",", ":"))
                lines.append(
                    f"  {event['sequence']}: depth={event['depth']} {event['expression']} -> {outcome}; value={value}"
                )
            if len(interpreted["trace"]) > len(trace):
                lines.append(f"  … {len(interpreted['trace']) - len(trace)} further trace events omitted")
        else:
            lines.append("Interpreter was not invoked; no IR or result is fabricated for this early failure.")
    lines.extend([
        "Replay recomputes typed checking and bounded interpretation from the exact original source bytes.",
        "No empirical validity, verified compilation, production admission, or qualification is established.",
    ])
    return "\n".join(lines) + "\n"


def _explain_module(receipt: dict[str, Any]) -> str:
    validate_receipt(receipt)
    payload = receipt["payload"]
    result = payload["execution"]
    identity = result["identity"]
    root = payload["sources"]["root"]
    lines = [
        "Local development module execution evidence — NOT a certificate.",
        f"Root source SHA-256: {root['sha256']} ({root['byte_length']} bytes)",
        f"Resolution SHA-256: {identity['resolution_sha256']}",
        f"Descriptor SHA-256: {identity['descriptor_sha256']}",
        f"Environment SHA-256: {identity['environment_sha256']}",
        "Root request: " + json.dumps(payload["request"], sort_keys=True, separators=(",", ":")),
    ]
    for module, module_identity in zip(
        payload["resolution"]["modules"], payload["resolution"]["module_identities"], strict=True,
    ):
        lines.extend([
            f"Module artifact: {'.'.join(module['path'])}@{module['version']}",
            f"  source SHA-256: {module['source_sha256']} ({module['source_byte_length']} bytes)",
            f"  module SHA-256: {module_identity}",
            f"  interface SHA-256: {module['interface_sha256']}",
            f"  effect SHA-256: {module['effect_sha256']}",
            f"  semantic version: {module['semantic_version']}",
        ])
    lines.extend([
        f"Outcome: {result['status']}" + ("" if result["code"] is None else f" ({result['code']})"),
        "Value: " + json.dumps(result["value"], sort_keys=True, ensure_ascii=False, separators=(",", ":")),
        f"Execution SHA-256: {payload['execution_sha256']}",
        "Limits: " + json.dumps(payload["limits"], sort_keys=True, separators=(",", ":")),
        f"Dependency-first delegated calls: {len(result['steps'])}",
    ])
    for step in result["steps"]:
        delegated = step["result"]
        interpreted = delegated["interpreter_result"]
        interpreter_steps = "not invoked" if interpreted is None else str(interpreted["steps"])
        outcome = delegated["status"] + ("" if delegated["code"] is None else f" ({delegated['code']})")
        lines.append(
            f"  call {step['index']}: depth={step['depth']} {step['function']['qualified_name']}; "
            f"{outcome}; source={step['function']['source_sha256']}; "
            f"source maps={len(delegated['inlining']['source_map'])}; "
            f"interpreter steps={interpreter_steps}"
        )
    lines.append(f"Aggregate interpreter trace events: {len(result['trace'])}")
    for event in result["trace"][:TRACE_EXPLANATION_LIMIT]:
        outcome = event["outcome"] + ("" if event["code"] is None else f" ({event['code']})")
        value = json.dumps(event["value"], sort_keys=True, ensure_ascii=False, separators=(",", ":"))
        lines.append(
            f"  {event['sequence']}: call={event['call_index']} depth={event['depth']} "
            f"{event['function']} {event['expression']} -> {outcome}; value={value}"
        )
    if len(result["trace"]) > TRACE_EXPLANATION_LIMIT:
        lines.append(f"  … {len(result['trace']) - TRACE_EXPLANATION_LIMIT} further trace events omitted")
    lines.extend([
        "CLI literals use zero-length synthetic spans bound to the root source identity, not authored source text.",
        "Replay recomputes resolution, typed checking, and bounded interpretation from every original module byte.",
        "No native execution, general compiler, full W40, empirical validity, production admission, "
        "qualification, or signed evidence is established.",
    ])
    return "\n".join(lines) + "\n"


def explain(receipt: dict[str, Any]) -> str:
    """Render a deterministic human explanation from validated receipt content."""

    validate_receipt(receipt)
    if receipt["format"] == MODULE_RECEIPT_FORMAT:
        return _explain_module(receipt)
    return _explain_single(receipt)


def diagnostic(error: WorkflowError) -> str:
    """Render a source-positioned diagnostic or a deterministic workflow error."""

    if error.diagnostic is None:
        return f"{error.code}\n{error.message}\n"
    item = error.diagnostic
    start = item["span"]["start"]
    return (
        f"{item['code']} at line {start['line']}, column {start['column']}\n"
        f"{item['message']}\nSource SHA-256: {item['source_sha256']}\n"
    )


def atomic_write_receipt(path: Path, receipt: dict[str, Any]) -> None:
    """Atomically replace one explicit receipt output and clean staging files."""

    if path.is_symlink():
        raise WorkflowError("RECEIPT_PATH_UNSAFE", "receipt output must not be a symlink", exit_code=2)
    destination = path.resolve()
    destination.parent.mkdir(parents=True, exist_ok=True)
    validate_receipt(receipt)
    temporary: Path | None = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="wb", prefix="." + destination.name + ".", suffix=".tmp",
            dir=destination.parent, delete=False,
        ) as stream:
            temporary = Path(stream.name)
            stream.write(json_bytes(receipt))
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, destination)
        temporary = None
    finally:
        if temporary is not None:
            try:
                temporary.unlink()
            except FileNotFoundError:
                pass


__all__ = [
    "CLAIMS", "EXECUTION_LIMIT_CAP", "INLINING_LIMIT_CAP", "ITERATION_LIMIT_CAP",
    "MAX_RECEIPT_BYTES", "MODULE_CLAIMS", "MODULE_EXECUTION_LIMIT_CAP", "MODULE_RECEIPT_FORMAT",
    "ModulePreparation", "RECEIPT_FORMAT", "WorkflowError", "atomic_write_receipt",
    "binding_kind", "check_module_sources", "check_source", "checked_module_digest", "diagnostic",
    "digest_json", "execute_module_receipt", "execute_receipt", "explain", "json_bytes",
    "make_execution_limits", "make_inlining_limits", "make_iteration_limits",
    "make_module_execution_limits", "parse_receipt", "replay", "replay_modules", "validate_receipt",
]
