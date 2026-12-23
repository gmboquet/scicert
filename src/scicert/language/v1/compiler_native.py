"""Optional Lean-backed translation evidence for a bounded v1 pure fragment.

This module is deliberately separate from the host compiler and its public
integration. It admits canonical ASCII modules with up to 32 ordered immutable
bindings ending in ``result``. The approved Lean kernel independently re-encodes the original
source bytes, lowers source syntax to typed IR, and replays independent source
and IR evaluators with exact outcomes and traces.

The Python parser/checker/compiler, SHA-256, the host bridge, Lean itself, and
compiled imports remain in the trusted computing base.  A matching host hash or
receipt is never treated as native semantic proof.  No general W39-LANG03,
native-execution, physical-qualification, or independent-review claim is made.
"""
from __future__ import annotations

from dataclasses import asdict
from fractions import Fraction
from itertools import islice
import json
from pathlib import Path
import re
from typing import Any, Mapping

from scicert.core.budget import Budget, Limits as ProofLimits
from scicert.core.errors import require
from scicert.core.lean_bridge import LeanInstallation
from scicert.core.owned_kernel import check_owned_source

from .ast import LanguageError
from .compiler import (
    CEILINGS,
    canonical,
    compile_source,
    digest,
    run_source as _run_source,
    validate_compilation,
)
from .modules import MAX_MODULES
from .runtime import Limits


def run_source(source, **options):
    """Every native translation requires a complete reference receipt."""
    from .execution_refusal import FORMAT
    receipt = _run_source(source, **options)
    if receipt.get("format") == FORMAT:
        from .research_record import note_result
        note_result(receipt, "execution-refusal")
        error = LanguageError("RECEIPT_RESOURCE_LIMIT", "Cannot translate an unpublished execution into a proof")
        error.terminal = receipt
        raise error
    return receipt


CERTIFICATE_FORMAT = "scicert-v1-native-translation-certificate/1"
EVIDENCE_FORMAT = "scicert-v1-native-translation-evidence/1"
PROFILE = "canonical-closed-pure-expression/1"
BINDINGS_PROFILE = "canonical-closed-immutable-bindings/1"
TYPED_BINDINGS_PROFILE = "canonical-closed-typed-immutable-bindings/1"
MODULE = "SciCert.Language.V1.CompilerNative"
AFFINE_MODULE = "SciCert.Language.V1.CompilerAffine"
AFFINE_MODULES = [MODULE, "SciCert.Units", "SciCert.Scientific.Measures", AFFINE_MODULE]
AFFINE_AUDITS = [AFFINE_MODULE + "." + name for name in (
    "reading_agrees", "coordinate_agrees", "translation_agrees", "subtraction_agrees", "different_origins_rejected")]
NAMESPACE = "SciCert.Language.V1.CompilerNative"
INPUT_NAMESPACE = NAMESPACE + ".Input"
BINDING_PREFIX = b"let result = "
LEAN_UNITS = {
    "1": ".one", "m": ".metre", "km": ".kilometre", "cm": ".centimetre", "mm": ".millimetre",
    "s": ".second", "ms": ".millisecond", "min": ".minute", "h": ".hour",
    "kg": ".kilogram", "g": ".gram", "mg": ".milligram", "A": ".ampere",
    "K": ".kelvin", "mol": ".mole", "cd": ".candela", "Hz": ".hertz",
    "N": ".newton", "J": ".joule", "W": ".watt", "Pa": ".pascal",
    "C": ".coulomb", "V": ".volt", "F": ".farad", "S": ".siemens", "Ohm": ".ohm",
    "T": ".tesla", "mT": ".millitesla", "uT": ".microtesla", "nT": ".nanotesla", "pT": ".picotesla",
}
MAX_SOURCE_BYTES = 8192
MAX_EXPRESSION_NODES = 128
MAX_LITERAL_BITS = 256
MAX_DECIMAL_EXPONENT = 77
CANONICAL_LITERAL = re.compile(
    r"(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?(?:0|[1-9][0-9]*))?"
)


def _check_literal(text: Any) -> None:
    if type(text) is not str or not text.isascii() or CANONICAL_LITERAL.fullmatch(text) is None:
        raise _native_error(
            "NATIVE_UNSUPPORTED_LITERAL",
            "only canonical nonnegative integer, decimal, and decimal-exponent literals are admitted",
        )
    _, marker, exponent = text.lower().partition("e")
    if marker and abs(int(exponent)) > MAX_DECIMAL_EXPONENT:
        raise _native_error("NATIVE_RESOURCE_LIMIT", "native decimal exponent limit exceeded")
    value = Fraction(text)
    if max(abs(value.numerator).bit_length(), value.denominator.bit_length()) > MAX_LITERAL_BITS:
        raise _native_error("NATIVE_RESOURCE_LIMIT", "native literal bit limit exceeded")


def _lean_unit(text: Any) -> str:
    """Project source unit syntax, never host-computed dimensions or scale, into Lean."""
    if type(text) is not str or not 0 < len(text) <= 256 or not text.isascii():
        raise _native_error("NATIVE_UNIT", "expected a bounded ASCII unit expression")
    tokens = re.findall(r"[A-Za-z_][A-Za-z_0-9]*|[0-9]+|[*/^()+-]", text)
    if "".join(tokens) != text:
        raise _native_error("NATIVE_UNIT", "unexpected character in native unit")
    position = 0

    def peek() -> str:
        return tokens[position] if position < len(tokens) else ""

    def factor(depth: int) -> str:
        nonlocal position
        token = peek()
        position += 1
        if token == "(":
            if depth >= 32:
                raise _native_error("NATIVE_UNIT", "unit parentheses exceed the nesting bound")
            inner = product(depth + 1)
            if peek() != ")":
                raise _native_error("NATIVE_UNIT", "expected closing unit parenthesis")
            position += 1
            result = f"(.group {inner})"
        elif token in LEAN_UNITS:
            result = LEAN_UNITS[token]
        else:
            raise _native_error("NATIVE_UNIT", "expected a supported atomic unit")
        if peek() == "^":
            position += 1
            sign = ".unsigned"
            if peek() in {"+", "-"}:
                sign = ".plus" if peek() == "+" else ".minus"
                position += 1
            exponent = peek()
            if not re.fullmatch(r"(?:0|[1-9][0-9]?)", exponent) or int(exponent) > 32:
                raise _native_error("NATIVE_UNIT", "expected a bounded integer unit exponent")
            position += 1
            result = f"(.power {result} {sign} {list(exponent.encode('ascii'))})"
        return result

    def product(depth: int) -> str:
        nonlocal position
        result = factor(depth)
        while peek() in {"*", "/"}:
            operator = ".product" if peek() == "*" else ".quotient"
            position += 1
            result = f"({operator} {result} {factor(depth)})"
        return result

    result = product(0)
    if position != len(tokens):
        raise _native_error("NATIVE_UNIT", "unexpected trailing unit token")
    return result


SUPPORTED_CODES = {
    "RESOURCE_LIMIT",
    "DIVISION_BY_ZERO",
    "UNIT_MISMATCH",
    "NUMERIC_TYPE",
    "CONDITION_TYPE",
    "UNIT_DIMENSION_LIMIT",
    "PHASE_UNDEFINED",
    "INDEX_BOUNDS", "EMPTY_REDUCTION", "INVALID_RANGE", "DEPENDENCY_CYCLE",
}
METHOD_AUDITS = [NAMESPACE + "." + name for name in (
    "declaration_translation_preserves",
    "identifier_keyword_reservation",
    "module_binding_reservation",
    "local_binding_reservation",
    "annotation_controls",
    "electrical_dimensions",
    "magnetic_units",
    "power_type_controls",
    "power_evaluation_controls",
    "widening_preserves_evaluation",
    "lexical_scope_controls",
    "evalSource_evalIR",
    "irSpan_translate",
    "translation_preserves",
    "changed_ir_rejected",
    "changed_source_bytes_rejected",
    "changed_unit_rejected",
    "unit_grouping_controls",
    "unit_limit_controls",
    "full_trace_preserves_fault",
    "full_trace_rejects_return",
    "exhausted_budget_is_resource",
    "division_failure_is_not_success",
    "changed_failure_status_rejected",
    "changed_trace_rejected",
)]
INPUT_AUDITS = [INPUT_NAMESPACE + "." + name for name in (
    "source_bytes",
    "typed_ir_translation",
    "source_replay",
    "ir_replay",
    "meaning_preservation",
    "conclusion",
)]


def _native_error(code: str, message: str) -> LanguageError:
    return LanguageError(code, message)


def _authority(profile=None) -> dict[str, Any]:
    authority = {
        "fragment_translation_meaning_preservation": True,
        "general_semantic_preservation": False,
        "general_w39_lang03_established": False,
        "native_execution_established": False,
        "physical_qualification_established": False,
        "independent_review_established": False,
        "host_bridge_in_tcb": True,
        "sha256_host_bound_not_kernel_recomputed": True,
        "compiled_imports_in_tcb": True,
    }
    from .compiler_linked import PROFILE as LINKED_PROFILE
    from .compiler_calls import PROFILE as CALL_PROFILE
    from .compiler_pipeline import PROFILE as PIPELINE_PROFILE
    from .compiler_complex import PROFILE as COMPLEX_PROFILE
    from .compiler_arrays import PROFILE as ARRAY_PROFILE
    from .compiler_record_function_execution import PROFILE as RECORD_FUNCTION_PROFILE
    from .compiler_record_module_execution import PROFILE as RECORD_MODULE_PROFILE, LAYOUT_PROFILE
    from .compiler_worker import PROFILE as WORKER_PROFILE
    if profile == WORKER_PROFILE:
        authority.update({
            "bounded_worker_translation_checked": True,
            "exact_input_request_checked": True,
            "original_input_json_bytes_kernel_checked": True,
            "ordered_worker_trace_checked": True,
            "worker_step_budget_checked": True,
        })
    if profile in (RECORD_MODULE_PROFILE, LAYOUT_PROFILE):
        authority.update({"concrete_record_translation_checked":True,"concrete_record_arrays_translation_checked":True,
                          "concrete_record_function_translation_checked":True,"nominal_identity_and_fields_checked":True,
                          "lexical_global_reads_checked":True,"lazy_global_initialization_checked":True,
                          "bounded_recursive_groups_checked":True,"module_function_globals_translation_checked":True,
                          "immutable_source_imports_and_linked_ir_checked":True,"original_file_positions_checked":True,
                          "exact_input_request_checked":True,"original_input_json_bytes_kernel_checked":True,
                          "original_input_addresses_checked":True,"input_normalization_checked":True,
                          "input_names_kinds_shapes_checked":True,"general_array_compilation_verified":False,
                          "general_nominal_translation_verified":False,"general_input_translation_verified":False,
                          "general_function_translation_verified":False,"general_module_linker_verified":False,
                          "general_module_initialization_verified":False})
    if profile == RECORD_FUNCTION_PROFILE:
        authority.update({"concrete_record_translation_checked":True,"concrete_record_arrays_translation_checked":True,
                          "concrete_record_function_translation_checked":True,"bounded_recursive_groups_checked":True,
                          "exact_input_request_checked":True,"original_input_json_bytes_kernel_checked":True,
                          "input_names_kinds_shapes_checked":True,"input_normalization_checked":True,
                          "nominal_identity_and_fields_checked":True,"general_array_compilation_verified":False,
                          "general_nominal_translation_verified":False,"general_input_translation_verified":False,
                          "general_function_translation_verified":False})
    from .compiler_record_inputs import PROFILE as RECORD_INPUT_PROFILE
    if profile == RECORD_INPUT_PROFILE:
        authority.update({"concrete_record_translation_checked":True,"concrete_record_arrays_translation_checked":True,
                          "exact_input_request_checked":True,"original_input_json_bytes_kernel_checked":True,
                          "input_names_kinds_shapes_checked":True,"input_normalization_checked":True,
                          "nominal_identity_and_fields_checked":True,"general_array_compilation_verified":False,
                          "general_nominal_translation_verified":False,"general_input_translation_verified":False,
                          "general_function_translation_verified":False})
    from .compiler_records import PROFILE as RECORD_PROFILE
    if profile == RECORD_PROFILE:
        authority.update({"concrete_record_translation_checked":True,"nominal_identity_and_fields_checked":True,
                          "concrete_record_arrays_translation_checked":True,"general_array_compilation_verified":False,
                          "general_nominal_translation_verified":False,"general_function_translation_verified":False})
    from .compiler_module_inputs import PROFILE as MODULE_INPUT_PROFILE
    if profile == MODULE_INPUT_PROFILE:
        authority.update({"exact_input_request_checked":True,"input_names_kinds_shapes_checked":True,
                          "original_input_addresses_checked":True,"module_function_globals_translation_checked":True,
                          "immutable_source_imports_and_linked_ir_checked":True,"original_file_positions_checked":True,
                          "general_input_translation_verified":False,"general_module_linker_verified":False,
                          "general_function_translation_verified":False})
    from .compiler_inputs import PROFILE as INPUT_PROFILE
    if profile == INPUT_PROFILE:
        authority.update({"exact_input_request_checked":True,"input_names_kinds_shapes_checked":True,
                          "general_input_translation_verified":False,"general_function_translation_verified":False})
    from .compiler_modules import PROFILE as MODULE_PROFILE
    if profile == MODULE_PROFILE:
        authority.update({"immutable_source_imports_and_linked_ir_checked":True,
                          "module_function_globals_translation_checked":True,"original_file_positions_checked":True,
                          "general_module_linker_verified":False,"general_function_translation_verified":False})
    from .compiler_globals import PROFILE as GLOBAL_PROFILE
    if profile == GLOBAL_PROFILE:
        authority.update({"lexical_global_reads_checked":True,"lazy_global_initialization_checked":True,
                          "closed_function_graph_translation_checked":True,"bounded_recursive_groups_checked":True,
                          "general_module_initialization_verified":False,"general_function_translation_verified":False})
    from .compiler_functions import PROFILE as GRAPH_PROFILE
    if profile == GRAPH_PROFILE:
        authority.update({"closed_function_graph_translation_checked":True,"bounded_recursive_groups_checked":True,
                          "general_function_translation_verified":False})
    if profile == ARRAY_PROFILE:
        authority.update({"closed_array_translation_checked":True,"general_array_compilation_verified":False})
    if profile == COMPLEX_PROFILE:
        authority.update({"closed_complex_translation_checked":True,"general_complex_compilation_verified":False})
    if profile in {CALL_PROFILE, PIPELINE_PROFILE}:
        authority.update({"pure_direct_function_translation_checked": True,
                          "general_function_translation_verified": False,
                          "trace_spans": "original file-local byte offsets in the host outcome"})
    if profile == PIPELINE_PROFILE:
        authority["sequential_pure_function_pipeline_checked"] = True
    if profile == LINKED_PROFILE:
        authority.update({
            "immutable_source_imports_and_linked_ir_checked": True,
            "external_module_lock_selected_by_host": True,
            "general_module_linker_verified": False,
            "trace_spans": "original file-local byte offsets in the host outcome",
        })
    return authority


def _limits(value: Any) -> Limits:
    if value is None:
        result = Limits()
    elif isinstance(value, Limits):
        result = value
    elif type(value) is dict and set(value) == set(CEILINGS):
        try:
            result = Limits(**value)
        except (TypeError, ValueError) as error:
            raise _native_error("NATIVE_LIMITS", str(error)) from None
    else:
        raise _native_error("NATIVE_LIMITS", "all and only the six v1 execution limits are required")
    for name, ceiling in CEILINGS.items():
        if getattr(result, name) > ceiling:
            raise _native_error("NATIVE_LIMITS", f"host ceiling for {name} is {ceiling}")
    return result


def _span(node: Mapping[str, Any]) -> list[int]:
    span = node.get("span")
    if (type(span) is not dict or set(span) != {"start", "end", "line", "column"}
            or any(type(span[key]) is not int for key in ("start", "end", "line", "column"))
            or span["start"] < 0 or span["end"] < span["start"]):
        raise _native_error("NATIVE_SOURCE_MAP", "typed IR contains an invalid UTF-8 byte span")
    return [span["start"], span["end"]]


def _origin_bytes(origin):
    if type(origin) is not str or not re.fullmatch(r"sha256:[0-9a-f]{64}", origin):
        raise _native_error("NATIVE_POINT_ORIGIN", "expected a nominal origin digest")
    return origin.encode("ascii")


def _lean_chart(chart):
    if chart == "degC":
        return ".celsius"
    if chart == "degF":
        return ".fahrenheit"
    return f"(.linear {_lean_unit(chart)})"


def _type(node: Any) -> Any:
    if type(node) is not dict or set(node) != {"name", "arguments"}:
        raise _native_error("NATIVE_TYPED_IR", "invalid typed-IR type")
    name, arguments = node["name"], node["arguments"]
    if name in {"Integer", "Rational", "Bool"} and arguments == []:
        return name
    if (name == "Quantity" and type(arguments) is list and len(arguments) == 1
            and type(arguments[0]) is list and len(arguments[0]) == 7
            and all(type(axis) is int for axis in arguments[0])):
        return {"Quantity": arguments[0]}
    if (name == "AffinePoint" and type(arguments) is list and len(arguments) == 2
            and type(arguments[0]) is list and len(arguments[0]) == 7
            and all(type(axis) is int for axis in arguments[0])):
        _origin_bytes(arguments[1])
        return {"AffinePoint":arguments}
    raise _native_error("NATIVE_UNSUPPORTED_TYPE", "expected an exact scalar, Boolean, quantity or affine point")


def _expression(node: Any, counter: list[int], previous: set[str]) -> tuple[dict[str, Any], dict[str, Any]]:
    counter[0] += 1
    if counter[0] > MAX_EXPRESSION_NODES:
        raise _native_error("NATIVE_RESOURCE_LIMIT", "native expression node limit exceeded")
    if type(node) is not dict or set(node) != {"kind", "fields", "span", "type"}:
        raise _native_error("NATIVE_TYPED_IR", "unexpected typed-IR node shape")
    kind, fields = node["kind"], node["fields"]
    if type(fields) is not dict:
        raise _native_error("NATIVE_TYPED_IR", "typed-IR fields must be an object")
    span, typ = _span(node), _type(node["type"])

    def source(kind_name: str, **items: Any) -> dict[str, Any]:
        return {"k": kind_name, **items}

    def ir(kind_name: str, **items: Any) -> dict[str, Any]:
        # ``y`` is type metadata; ``t`` remains the conditional then-branch.
        return {"k": kind_name, "s": span, "y": typ, **items}

    if kind == "call" and set(fields) == {"callee","arguments"}:
        callee, arguments = fields["callee"], fields["arguments"]
        name = callee.get("fields", {}).get("name")
        arity = {"affine_point":3, "point_coordinate":2}.get(name)
        if callee["kind"] != "name" or arity is None or len(arguments) != arity:
            raise _native_error("NATIVE_UNSUPPORTED_CONSTRUCT", "the native profile admits point construction and coordinate projection")
        if any(a["kind"] != "argument" or a["fields"]["name"] is not None
               or _span(a) != _span(a["fields"]["value"]) for a in arguments):
            raise _native_error("NATIVE_TYPED_IR", "expected positional point arguments")
        arg, *literals = [a["fields"]["value"] for a in arguments]
        if any(v["kind"] != "string" or v["type"] != {"name":"String","arguments":[]} for v in literals):
            raise _native_error("NATIVE_TYPED_IR", "point charts and origins must be literal strings")
        unit = literals[0]["fields"]["value"]
        _lean_chart(unit)
        metadata = {"op":name,"chart":unit}
        if name == "affine_point":
            origin = literals[1]["fields"]["value"]
            _origin_bytes(origin)
            metadata["origin"] = origin
        child, typed = _expression(arg, counter, previous)
        sites = [_span(callee), *[_span(v) for v in literals]]
        return source("affine", a=child, **metadata), ir("affine", a=typed, sites=sites, **metadata)
    if kind == "name" and set(fields) == {"name"}:
        name = fields["name"]
        if name not in previous:
            raise _native_error("NATIVE_NAME_SCOPE", "a binding initializer may use only preceding declarations")
        return source("name", v=name), ir("name", v=name)
    if kind == "number" and set(fields) == {"text"}:
        text = fields["text"]
        _check_literal(text)
        return source("num", v=text), ir("num", v=text)
    if kind == "bool" and set(fields) == {"value"} and type(fields["value"]) is bool:
        return source("bool", v=fields["value"]), ir("bool", v=fields["value"])
    if kind == "quantity" and set(fields) == {"text", "unit"}:
        text, unit = fields["text"], fields["unit"]
        _lean_unit(unit)
        _check_literal(text)
        return source("qty", v=text, u=unit), ir("qty", v=text, u=unit)
    if kind == "unary" and set(fields) == {"op", "operand"} and fields["op"] in {"+", "-", "not"}:
        operand_source, operand_ir = _expression(fields["operand"], counter, previous)
        return (source("un", o=fields["op"], a=operand_source),
                ir("un", o=fields["op"], a=operand_ir))
    if kind == "binary" and set(fields) == {"op", "left", "right"}:
        operator = fields["op"]
        if operator not in {"+", "-", "*", "/", "^", "==", "!=", "<", "<=", ">", ">=", "and", "or"}:
            raise _native_error("NATIVE_UNSUPPORTED_OPERATOR", "operator is outside the native fragment")
        left_source, left_ir = _expression(fields["left"], counter, previous)
        right_source, right_ir = _expression(fields["right"], counter, previous)
        return (source("bin", o=operator, l=left_source, r=right_source),
                ir("bin", o=operator, l=left_ir, r=right_ir))
    if kind == "conditional" and set(fields) == {"condition", "then", "otherwise"}:
        condition_source, condition_ir = _expression(fields["condition"], counter, previous)
        then_source, then_ir = _expression(fields["then"], counter, previous)
        otherwise_source, otherwise_ir = _expression(fields["otherwise"], counter, previous)
        return (source("if", c=condition_source, t=then_source, o=otherwise_source),
                ir("if", c=condition_ir, t=then_ir, o=otherwise_ir))
    raise _native_error("NATIVE_UNSUPPORTED_CONSTRUCT", f"{kind!r} is outside the native pure fragment")


def _name_bytes(name: Any) -> bytes:
    if type(name) is not str or not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]{0,511}", name):
        raise _native_error("NATIVE_NAME", "expected a bounded ASCII binding name")
    return name.encode("ascii")


def _reference_bytes(name):
    if type(name) is not str:
        raise _native_error("NATIVE_NAME", "Expected a lexical or qualified name")
    return b".".join(_name_bytes(part) for part in name.split("."))


def _annotation(node):
    if node.get("kind") != "type" or set(node["fields"]) != {"name", "args"}:
        raise _native_error("NATIVE_UNSUPPORTED_TYPE", "expected a scalar type annotation")
    fields = node["fields"]
    name, args = fields["name"], fields["args"]
    if name in ("Bool", "Integer", "Rational") and args == []:
        return name
    if name == "Quantity" and len(args) == 1 and type(args[0]) is str:
        _lean_unit(args[0])
        return {"unit": args[0]}
    if name == "AffinePoint" and len(args) == 2:
        _lean_chart(args[0])
        _origin_bytes(args[1])
        return {"unit":args[0],"origin":args[1]}
    raise _native_error("NATIVE_UNSUPPORTED_TYPE", "expected an exact scalar annotation")


def _annotation_bytes(annotation):
    if annotation is None:
        return b""
    if annotation in ("Bool", "Integer", "Rational"):
        return b": " + annotation.encode("ascii")
    unit = annotation["unit"]
    if "origin" in annotation:
        _lean_chart(unit)
        return b': AffinePoint<"' + unit.encode("ascii") + b'", "' + _origin_bytes(annotation["origin"]) + b'">'
    _lean_unit(unit)
    return b': Quantity<"' + unit.encode("ascii") + b'">'


def _encode_expression(expression: Mapping[str, Any]) -> bytes:
    kind = expression["k"]
    if kind == "name":
        return _reference_bytes(expression["v"])
    if kind == "num":
        return expression["v"].encode("ascii")
    if kind == "bool":
        return b"true" if expression["v"] else b"false"
    if kind == "qty":
        return expression["v"].encode("ascii") + b"[" + expression["u"].encode("ascii") + b"]"
    if kind == "affine":
        tail = [expression["chart"].encode("ascii")]
        if expression["op"] == "affine_point":
            tail.append(_origin_bytes(expression["origin"]))
        return (expression["op"].encode("ascii") + b"(" + _encode_expression(expression["a"])
                + b"".join(b', "' + value + b'"' for value in tail) + b")")
    if kind == "un":
        prefix = b"(not " if expression["o"] == "not" else b"(" + expression["o"].encode("ascii")
        return prefix + _encode_expression(expression["a"]) + b")"
    if kind == "bin":
        operator = expression["o"]
        token = f" {operator} ".encode("ascii") if operator in {"and", "or"} else operator.encode("ascii")
        return b"(" + _encode_expression(expression["l"]) + token + _encode_expression(expression["r"]) + b")"
    if kind == "if":
        return (b"(if " + _encode_expression(expression["c"]) + b" then "
                + _encode_expression(expression["t"]) + b" else "
                + _encode_expression(expression["o"]) + b")")
    raise _native_error("NATIVE_UNSUPPORTED_CONSTRUCT", "unknown native source expression")


def _encode_module(expression: Mapping[str, Any], name: str, version: str) -> bytes:
    if (type(name) is not str or not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*", name)
            or type(version) is not str or not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]{0,63}", version)):
        raise _native_error("NATIVE_MODULE_HEADER", "The native profile requires an ASCII module name and version")
    prefix = f'language "1.0"; module {name} version "{version}";\n'.encode("ascii")
    if expression["k"] == "lets":
        rows = [b"let " + _name_bytes(d["name"]) + _annotation_bytes(d.get("annotation"))
                + b" = " + _encode_expression(d["rhs"]) + b";"
                for d in expression["declarations"]]
        return prefix + b"\n".join(rows)
    return prefix + BINDING_PREFIX + _encode_expression(expression) + b";"


def _collect_ir_spans(expression: Mapping[str, Any], result: dict[int, list[int]]) -> None:
    result[expression["s"][0]] = expression["s"]
    for key in ("a", "l", "r", "c", "t", "o"):
        child = expression.get(key)
        if type(child) is dict:
            _collect_ir_spans(child, result)


def _outcome(receipt: Mapping[str, Any], declarations: list[dict[str, Any]], *,
             origins: Mapping[str, str] | None = None) -> dict[str, Any]:
    if receipt["binding"] != "result" or receipt["inputs"] != {}:
        raise _native_error("NATIVE_UNSUPPORTED_MODULE", "native execution is closed over result only")
    if receipt["outcome"] not in {"SUCCESS", "FAILED", "RESOURCE_LIMIT"}:
        raise _native_error("NATIVE_UNSUPPORTED_OUTCOME", "unknown host terminal outcome")
    diagnostic = receipt["diagnostic"]
    failure_span = None
    code = None
    if diagnostic is not None:
        code = diagnostic.get("code")
        if code not in SUPPORTED_CODES:
            raise _native_error("NATIVE_UNSUPPORTED_OUTCOME", f"failure {code!r} is outside native semantics")
        span = diagnostic.get("span")
        if (type(span) is not dict or type(span.get("start")) is not int
                or type(span.get("end")) is not int):
            raise _native_error("NATIVE_SOURCE_MAP", "failure has no exact source span")
        failure_span = [span["start"], span["end"]]
    spans: dict[tuple[str, int], list[int]] = {}
    binding_spans = {}
    for declaration in declarations:
        owner = (origins or {}).get(declaration["name"], receipt["source_sha256"])
        local_spans: dict[int, list[int]] = {}
        _collect_ir_spans(declaration["rhs"], local_spans)
        spans.update({(owner, start): span for start, span in local_spans.items()})
        span = declaration["s"]
        binding_spans[(owner, declaration["name"], span[0])] = span
    owners = {owner for owner, _ in spans}
    trace = []
    for event in receipt["trace"]:
        owner = receipt["source_sha256"]
        if type(event) is dict and "source_sha256" in event:
            owner = event["source_sha256"]
            if type(owner) is not str or owner not in owners:
                raise _native_error("NATIVE_SOURCE_MAP", "execution event belongs to an unknown original file")
            event = {key:value for key,value in event.items() if key != "source_sha256"}
        if type(event) is not dict or type(event.get("source_start")) is not int:
            raise _native_error("NATIVE_TRACE", "invalid host trace event")
        start = event["source_start"]
        if event.get("event") == "branch" and set(event) == {"event", "source_start", "selected"}:
            if (owner, start) not in spans or event["selected"] not in {"then", "otherwise"}:
                raise _native_error("NATIVE_TRACE", "branch trace is not source-map bound")
            trace.append({"event": "branch", "span": spans[(owner, start)],
                          "selected": event["selected"] == "then"})
        elif (event.get("event") == "binding" and set(event) == {"event", "source_start", "name"}
              and (owner, event["name"], start) in binding_spans):
            trace.append({"event": "binding", "span": binding_spans[(owner, event["name"], start)]})
        else:
            raise _native_error("NATIVE_UNSUPPORTED_TRACE", "branch or binding event has no matching source declaration")
    if receipt["outcome"] == "SUCCESS":
        if diagnostic is not None or receipt["value"] is None:
            raise _native_error("NATIVE_OUTCOME", "successful host outcome is malformed")
    elif diagnostic is None or receipt["value"] is not None:
        raise _native_error("NATIVE_OUTCOME", "failed host outcome is malformed")
    return {
        "status": receipt["outcome"],
        "code": code,
        "value": receipt["value"],
        "steps": receipt["steps"],
        "trace": trace,
        "failure_span": failure_span,
    }


def _snapshot_dependencies(dependencies):
    if isinstance(dependencies, (bytes, str)):
        raise _native_error("NATIVE_UNSUPPORTED_MODULE", "Supply an iterable of original dependency byte strings")
    dependencies = tuple(islice(dependencies, MAX_MODULES))
    if len(dependencies) >= MAX_MODULES:
        raise _native_error("MODULE_RESOURCE_LIMIT", f"at most {MAX_MODULES} modules are permitted")
    return dependencies


def prepare_native(source: bytes, compilation: Any = None, *, dependencies=(), limits=None, module_lock=None, inputs=None, input_request=None) -> dict[str, Any]:
    """Build deterministic host evidence without invoking or trusting Lean.

    The complete committed compiler artifact is rebuilt first.  Admission then
    maps its actual typed IR and UTF-8 spans to the native term and requires the
    source encoder to reproduce the admitted bytes or the checked record
    layout relation to recover each expression and its original location.
    """
    from . import compiler_inputs
    if input_request is not None:
        from .compiler_record_inputs import request_packet
        inputs, _ = request_packet(inputs,input_request)
    else:
        inputs = compiler_inputs.snapshot(inputs)
    dependencies = _snapshot_dependencies(dependencies)
    if dependencies:
        from .compiler_linked import prepare
        return prepare(source, dependencies, module_lock, compilation, limits, inputs, input_request)
    if module_lock is not None:
        raise _native_error("NATIVE_MODULE_LOCK_UNUSED", "An import lock requires its original dependencies")
    if type(source) is not bytes or len(source) > MAX_SOURCE_BYTES:
        raise _native_error("NATIVE_RESOURCE_LIMIT", "native source must be at most 8192 original bytes")
    compiled = compile_source(source) if compilation is None else validate_compilation(source, compilation)
    if "questions" in compiled or "investigation" in compiled:
        raise _native_error("NATIVE_UNSUPPORTED_MODULE", "Pure execution cannot certify question obligations")
    if "typed_ir_types" in compiled:
        raise _native_error("NATIVE_UNSUPPORTED_MODULE", "Native translation needs inline expression types")
    from . import compiler_iteration, compiler_worker
    if compiler_worker.requested(compiled["typed_ir"]):
        if not inputs and input_request is None and compiler_iteration.requested(compiled):
            try:
                return compiler_iteration.prepare(source, compiled, limits)
            except LanguageError as error:
                if error.code not in {"NATIVE_UNSUPPORTED_MODULE", "NATIVE_NONCANONICAL_SOURCE"}:
                    raise
        return compiler_worker.prepare(source, compiled, limits, inputs, input_request)
    from . import compiler_record_inputs,compiler_records
    from . import compiler_record_module_execution
    if compiler_record_module_execution.requested(compiled):
        return compiler_record_module_execution.prepare(source,(),None,compiled,limits,inputs,input_request)
    if compiler_records.requested(compiled) and any(r['kind']=='function'for r in compiled['typed_ir']):
        from . import compiler_record_function_execution
        if not compiled['inputs'] and (inputs or input_request is not None):
            raise _native_error("NATIVE_INPUT_UNUSED","The original source declares no inputs")
        return compiler_record_function_execution.prepare(source,inputs,limits,input_request,compilation=compiled)
    if compiled["inputs"] and compiler_records.requested(compiled):
        return compiler_record_inputs.prepare(source,compiled,inputs,limits,input_request)
    if input_request is not None:
        code = "NATIVE_INPUT_BYTES_UNSUPPORTED" if compiled["inputs"] else "NATIVE_INPUT_UNUSED"
        raise _native_error(code,"Original request bytes require standalone concrete-record input declarations")
    if compiled["inputs"]:
        seen_definition = False
        for row in compiled['typed_ir']:
            if row['kind'] == 'input' and seen_definition:
                from . import compiler_module_inputs
                return compiler_module_inputs.prepare(source,(),None,compiled,limits,inputs)
            seen_definition = seen_definition or row['kind'] != 'input'
        return compiler_inputs.prepare(source, compiled, inputs, limits)
    if inputs:
        raise _native_error("NATIVE_INPUT_UNUSED", "The original source declares no inputs")
    from . import compiler_records
    if compiler_records.requested(compiled):
        return compiler_records.prepare(source, compiled, limits)
    from . import compiler_calls, compiler_pipeline, compiler_complex, compiler_arrays, compiler_functions, compiler_globals, compiler_modules
    if compiler_globals.requested(compiled):
        return compiler_globals.prepare(source, (), None, compiled, limits)
    # Generic direct calls and pipelines retain main's checked specialization;
    # compiler_functions intentionally admits only monomorphic Function signatures.
    if (compiler_calls.generic_requested(compiled)
            and not compiler_pipeline.requested(compiled)
            and compiler_calls.requested(compiled)):
        return compiler_calls.prepare(source, (), None, compiled, limits)
    if compiler_functions.requested(compiled):
        return compiler_functions.prepare(source, (), None, compiled, limits)
    if compiler_arrays.requested(compiled["typed_ir"]):
        return compiler_arrays.prepare(source, (), None, compiled, limits)
    if compiler_complex.requested(compiled["typed_ir"]):
        return compiler_complex.prepare(source, (), None, compiled, limits)
    if compiler_pipeline.requested(compiled):
        return compiler_pipeline.prepare(source, (), None, compiled, limits)
    if compiler_calls.requested(compiled):
        return compiler_calls.prepare(source, (), None, compiled, limits)
    roots = compiled["typed_ir"]
    if compiled["inputs"] or not 1 <= len(roots) <= 32:
        raise _native_error("NATIVE_UNSUPPORTED_MODULE", "native execution requires 1 through 32 closed immutable bindings")
    source_decls, ir_decls, previous, counter = [], [], set(), [0]
    for root in roots:
        fields = root.get("fields", {})
        if root.get("kind") != "let" or set(fields) != {"name", "type", "value"}:
            raise _native_error("NATIVE_UNSUPPORTED_MODULE", "only immutable declarations are admitted")
        name = fields["name"]
        _name_bytes(name)
        if name in previous:
            raise _native_error("NATIVE_NAME_SCOPE", "duplicate native binding")
        rhs, typed = _expression(fields["value"], counter, previous)
        source_decls.append({"name": name, "rhs": rhs})
        ir_decls.append({"name": name, "s": _span(root), "rhs": typed})
        if fields["type"] is not None:
            syntax = _annotation(fields["type"])
            source_decls[-1]["annotation"] = syntax
            ir_decls[-1]["annotation"] = {"syntax": syntax, "s": _span(fields["type"]),
                                         "y": _type(compiled["bindings"][name])}
        previous.add(name)
    if (name != "result" or set(compiled["bindings"]) != previous
            or compiled["execution_plan"]["entry_points"] != sorted(previous)):
        raise _native_error("NATIVE_UNSUPPORTED_MODULE", "native closed bindings must end in result")
    annotated = any("annotation" in d for d in source_decls)
    bare_result = len(roots) == 1 and not annotated
    expression = rhs if bare_result else {"k": "lets", "declarations": source_decls}
    ir = typed if bare_result else {"k": "lets", "declarations": ir_decls}
    if _encode_module(expression, compiled["module"], compiled["version"]) != source:
        raise _native_error("NATIVE_NONCANONICAL_SOURCE", "original bytes differ from the canonical native source encoding")
    execution_limits = _limits(limits)
    receipt = run_source(source, limits=execution_limits)
    outcome = _outcome(receipt, ir_decls)
    return {
        "format": EVIDENCE_FORMAT,
        "profile": PROFILE if bare_result else (TYPED_BINDINGS_PROFILE if annotated else BINDINGS_PROFILE),
        "source_sha256": compiled["source_sha256"],
        "module_lock_sha256": digest(compiled["lock"]),
        "typed_ir_sha256": digest(compiled["typed_ir"]),
        "execution_plan_sha256": digest(compiled["execution_plan"]),
        "compilation_identity": compiled["identity"],
        "source_map": "utf8-byte-spans/1",
        "compilation": compiled,
        "native_source": expression,
        "native_typed_ir": ir,
        "limits": asdict(execution_limits),
        "execution": outcome,
    }


def _lean_digits(text: str) -> str:
    _check_literal(text)  # Retain canonical-literal validation before byte rendering.
    return "[" + ", ".join(str(ord(character)) for character in text) + "]"


def _lean_dimension(dimension: Any) -> str:
    if type(dimension) is not list or len(dimension) != 7 or any(type(axis) is not int for axis in dimension):
        raise _native_error("NATIVE_DIMENSION", "invalid native dimension")
    return "⟨" + ", ".join(str(axis) for axis in dimension) + "⟩"


def _lean_type_value(typ: Any) -> str:
    if typ == "Integer":
        return ".integer"
    if typ == "Rational":
        return ".rational"
    if typ == "Bool":
        return ".boolean"
    if type(typ) is dict and set(typ) == {"Quantity"}:
        return "(.quantity " + _lean_dimension(typ["Quantity"]) + ")"
    if type(typ) is dict and set(typ) == {"AffinePoint"}:
        dim, origin = typ["AffinePoint"]
        return f"(.point {_lean_dimension(dim)} {list(_origin_bytes(origin))})"
    raise _native_error("NATIVE_TYPE", "invalid native type")


def _lean_type(typ: Any) -> str:
    return "some " + _lean_type_value(typ)


def _point_op(expression):
    chart = _lean_chart(expression["chart"])
    if expression["op"] == "affine_point":
        return f"(.make {chart} {list(_origin_bytes(expression['origin']))})"
    if expression["op"] == "point_coordinate":
        return f"(.coordinate {chart})"
    raise _native_error("NATIVE_UNSUPPORTED_CONSTRUCT", "unknown point operation")


def _lean_annotation(value):
    if type(value) is dict and set(value) == {"unit","origin"}:
        return f"(.point {_lean_chart(value['unit'])} {list(_origin_bytes(value['origin']))})"
    if type(value) is dict and set(value) == {"unit"}:
        return f"(.quantity {_lean_unit(value['unit'])})"
    return {"Bool": ".boolean", "Integer": ".integer", "Rational": ".rational"}[value]


def _lean_declaration(declaration, *, typed):
    name = list(_name_bytes(declaration["name"]))
    annotation = declaration.get("annotation")
    if typed:
        mark = "none" if annotation is None else (
            f"some ({_lean_span(annotation['s'])}, {_lean_annotation(annotation['syntax'])}, "
            f"{_lean_type_value(annotation['y'])})")
        return f"⟨{_lean_span(declaration['s'])}, {name}, {_lean_ir(declaration['rhs'])}, {mark}⟩"
    mark = "none" if annotation is None else f"some {_lean_annotation(annotation)}"
    return f"⟨{name}, {_lean_source(declaration['rhs'])}, {mark}⟩"


def _lean_source(expression: Mapping[str, Any]) -> str:
    kind = expression["k"]
    if kind == "name":
        return f".name {list(_reference_bytes(expression['v']))}"
    if kind == "num":
        return ".number " + _lean_digits(expression["v"])
    if kind == "bool":
        return ".boolean " + ("true" if expression["v"] else "false")
    if kind == "qty":
        unit = _lean_unit(expression["u"])
        return ".quantity " + _lean_digits(expression["v"]) + " " + unit
    if kind == "affine":
        return f".affine {_point_op(expression)} ({_lean_source(expression['a'])})"
    if kind == "un":
        operator = {"+": ".plus", "-": ".minus", "not": ".not"}.get(expression["o"])
        if operator is None:
            raise _native_error("NATIVE_OPERATOR", "invalid native unary operator")
        return ".unary " + operator + " (" + _lean_source(expression["a"]) + ")"
    if kind == "bin":
        operator = {
            "+": ".add", "-": ".sub", "*": ".mul", "/": ".div", "^": ".power", "==": ".eq",
            "!=": ".ne", "<": ".lt", "<=": ".le", ">": ".gt", ">=": ".ge",
            "and": ".and", "or": ".or",
        }.get(expression["o"])
        if operator is None:
            raise _native_error("NATIVE_OPERATOR", "invalid native binary operator")
        return (".binary " + operator + " (" + _lean_source(expression["l"])
                + ") (" + _lean_source(expression["r"]) + ")")
    if kind == "if":
        return (".conditional (" + _lean_source(expression["c"]) + ") ("
                + _lean_source(expression["t"]) + ") (" + _lean_source(expression["o"]) + ")")
    raise _native_error("NATIVE_SOURCE_TERM", "invalid native source term")


def _lean_span(span: Any) -> str:
    if (type(span) is not list or len(span) != 2
            or any(type(bound) is not int or bound < 0 for bound in span)):
        raise _native_error("NATIVE_SPAN", "invalid native span")
    return f"⟨{span[0]}, {span[1]}⟩"


def _lean_ir(expression: Mapping[str, Any]) -> str:
    kind = expression["k"]
    span, typ = _lean_span(expression["s"]), _lean_type(expression["y"])
    if kind == "name":
        return f".name {span} ({typ}) {list(_name_bytes(expression['v']))}"
    if kind == "num":
        return f".number {span} ({typ}) {_lean_digits(expression['v'])}"
    if kind == "bool":
        return f".boolean {span} ({typ}) " + ("true" if expression["v"] else "false")
    if kind == "qty":
        unit = _lean_unit(expression["u"])
        return f".quantity {span} ({typ}) {_lean_digits(expression['v'])} {unit}"
    if kind == "affine":
        callee, *literals = [_lean_span(s) for s in expression["sites"]]
        sites = f"⟨{callee}, [{', '.join(literals)}]⟩"
        return f".affine {span} ({typ}) {_point_op(expression)} {sites} ({_lean_ir(expression['a'])})"
    if kind == "un":
        operator = {"+": ".plus", "-": ".minus", "not": ".not"}.get(expression["o"])
        if operator is None:
            raise _native_error("NATIVE_OPERATOR", "invalid native unary operator")
        return f".unary {span} ({typ}) {operator} ({_lean_ir(expression['a'])})"
    if kind == "bin":
        operator = {
            "+": ".add", "-": ".sub", "*": ".mul", "/": ".div", "^": ".power", "==": ".eq",
            "!=": ".ne", "<": ".lt", "<=": ".le", ">": ".gt", ">=": ".ge",
            "and": ".and", "or": ".or",
        }.get(expression["o"])
        if operator is None:
            raise _native_error("NATIVE_OPERATOR", "invalid native binary operator")
        return (f".binary {span} ({typ}) {operator} ({_lean_ir(expression['l'])}) "
                f"({_lean_ir(expression['r'])})")
    if kind == "if":
        return (f".conditional {span} ({typ}) ({_lean_ir(expression['c'])}) "
                f"({_lean_ir(expression['t'])}) ({_lean_ir(expression['o'])})")
    raise _native_error("NATIVE_IR_TERM", "invalid native IR term")


def _lean_rational(text: Any) -> str:
    if type(text) is not str:
        raise _native_error("NATIVE_VALUE", "rational value must be exact text")
    from .exact_wire import parse_rational
    try:
        parse_rational(text)
    except LanguageError as error:
        raise _native_error("NATIVE_VALUE", error.message) from None
    numerator, denominator = text.split("/")
    return f"(({numerator} : Rat) / ({denominator} : Rat))"


def _lean_value(value: Any) -> str:
    if value is None:
        return "none"
    if type(value) is not dict:
        raise _native_error("NATIVE_VALUE", "invalid native value")
    kind = value.get("kind")
    if kind == "number" and set(value) == {"kind", "value"}:
        return "some (.number " + _lean_rational(value["value"]) + ")"
    if kind == "bool" and set(value) == {"kind", "value"} and type(value["value"]) is bool:
        return "some (.boolean " + ("true" if value["value"] else "false") + ")"
    if (kind == "quantity" and set(value) == {"kind", "value", "dimension"}):
        return ("some (.quantity " + _lean_rational(value["value"]) + " "
                + _lean_dimension(value["dimension"]) + ")")
    if kind == "affine_point" and set(value) == {"kind","value","dimension","origin"}:
        return (f"some (.point {_lean_rational(value['value'])} {_lean_dimension(value['dimension'])} "
                f"{list(_origin_bytes(value['origin']))})")
    raise _native_error("NATIVE_VALUE", "unsupported native value")


def _lean_code(code: Any) -> str:
    if code is None:
        return "none"
    name = {
        "RESOURCE_LIMIT": ".resourceLimit",
        "DIVISION_BY_ZERO": ".divisionByZero",
        "UNIT_MISMATCH": ".unitMismatch",
        "NUMERIC_TYPE": ".numericType",
        "CONDITION_TYPE": ".conditionType",
        "UNIT_DIMENSION_LIMIT": ".unitDimensionLimit",
        "PHASE_UNDEFINED": ".phaseUndefined",
        "INDEX_BOUNDS": ".indexBounds", "EMPTY_REDUCTION": ".emptyReduction", "INVALID_RANGE": ".invalidRange", "DEPENDENCY_CYCLE": ".dependencyCycle",
    }.get(code)
    if name is None:
        raise _native_error("NATIVE_FAILURE", "unsupported native failure code")
    return "some " + name


def _lean_event(event: Mapping[str, Any]) -> str:
    if event.get("event") in ("call", "return", "call_failed"):
        kind = event["event"]
        fields = {"event","span","function"} | ({"reason"} if kind == "call_failed" else set())
        if set(event) != fields:
            raise _native_error("NATIVE_TRACE", "Invalid source function trace event")
        operation = {"call":"call", "return":"returned", "call_failed":"callFailed"}[kind]
        term = f".{operation} {_lean_span(event['span'])} {list(_name_bytes(event['function']))}"
        if kind == "call_failed":
            term += " " + _lean_code(event["reason"]).removeprefix("some ")
        return term
    if event.get("event") == "branch" and set(event) == {"event", "span", "selected"}:
        if type(event["selected"]) is not bool:
            raise _native_error("NATIVE_TRACE", "invalid native branch selection")
        return (".branch " + _lean_span(event["span"]) + " "
                + ("true" if event["selected"] else "false"))
    if event.get("event") == "binding" and set(event) == {"event", "span"}:
        return ".binding " + _lean_span(event["span"])
    raise _native_error("NATIVE_TRACE", "invalid native trace")


def _lean_outcome(outcome: Mapping[str, Any]) -> str:
    status = {"SUCCESS": ".success", "FAILED": ".failure", "RESOURCE_LIMIT": ".resource"}.get(outcome["status"])
    if status is None or type(outcome["steps"]) is not int or type(outcome["trace"]) is not list:
        raise _native_error("NATIVE_OUTCOME", "invalid native outcome")
    events = ", ".join(_lean_event(event) for event in outcome["trace"])
    span = "none" if outcome["failure_span"] is None else "some (" + _lean_span(outcome["failure_span"]) + ")"
    return (f"⟨{status}, {_lean_code(outcome['code'])}, {_lean_value(outcome['value'])}, "
            f"{outcome['steps']}, [{events}], {span}⟩")


def _lean_limits(limits: Mapping[str, Any]) -> str:
    names = ("max_steps", "max_depth", "max_bits", "max_trace_events", "max_calls", "max_elements")
    if any(type(limits.get(name)) is not int or limits[name] < 0 for name in names):
        raise _native_error("NATIVE_LIMITS", "invalid native execution limits")
    return "⟨" + ", ".join(str(limits[name]) for name in names) + "⟩"


def _uses_point(expr):
    if expr["k"] == "lets":
        return any(_uses_point(entry["rhs"]) for entry in expr["declarations"])
    return expr["k"] == "affine" or any(_uses_point(child) for child in expr.values() if type(child) is dict)


_BASE_PROFILES = (PROFILE, BINDINGS_PROFILE, TYPED_BINDINGS_PROFILE)


def _native_adapters():
    from . import (
        compiler_arrays, compiler_calls, compiler_complex, compiler_functions, compiler_globals,
        compiler_inputs, compiler_iteration, compiler_linked, compiler_module_inputs, compiler_modules,
        compiler_pipeline, compiler_record_function_execution, compiler_record_inputs,
        compiler_record_module_execution, compiler_records, compiler_worker,
    )

    adapters = {
        module.PROFILE: (module, "source")
        for module in (compiler_arrays, compiler_calls, compiler_complex, compiler_functions, compiler_globals,
                       compiler_iteration, compiler_linked, compiler_modules, compiler_pipeline, compiler_records)
    }
    adapters.update({module.PROFILE: (module, "inputs") for module in (compiler_inputs, compiler_module_inputs)})
    adapters.update({
        module.PROFILE: (module, "request")
        for module in (compiler_record_function_execution, compiler_record_inputs, compiler_worker)
    })
    for profile in (compiler_record_module_execution.PROFILE, compiler_record_module_execution.LAYOUT_PROFILE):
        adapters[profile] = (compiler_record_module_execution, "modules")
    return adapters


def _native_route(profile):
    if profile in _BASE_PROFILES:
        return None, "source"
    routes = _native_adapters()
    if profile not in routes:
        raise _native_error("NATIVE_PROFILE", "The proof profile is outside the verifier's admitted route inventory")
    return routes[profile]


def native_profile_inventory():
    """Return the exact native proof dispatch roster, including original-input boundaries."""
    paths = {profile: "source" for profile in _BASE_PROFILES}
    paths.update({profile: originals for profile, (_, originals) in _native_adapters().items()})
    return dict(sorted(paths.items()))


def render_native_proof(evidence: Mapping[str, Any], *, original_source: bytes | None = None, original_inputs=None, original_input_request=None, original_dependencies=None, original_module_lock=None) -> str:
    """Render the verifier-owned per-compilation Lean input, never bundle code."""
    if type(evidence) is not dict or evidence.get("format") != EVIDENCE_FORMAT:
        raise _native_error("NATIVE_EVIDENCE_FORMAT", "expected native deterministic evidence")
    module, originals = _native_route(evidence["profile"])
    if originals == "modules":
        return module.render(evidence, original_source, original_inputs, original_input_request,
                             dependencies=original_dependencies, module_lock=original_module_lock)
    if originals == "request":
        return module.render(evidence, original_source, original_inputs, original_input_request)
    if originals == "inputs":
        return module.render(evidence, original_source, original_inputs)
    if module is not None:
        return module.render(evidence, original_source)
    name, version = evidence["compilation"]["module"], evidence["compilation"]["version"]
    # Fresh public certification and replay supply the caller's original bytes.
    # A standalone preview can still recover canonical bytes from the evidence.
    raw = original_source if original_source is not None else _encode_module(evidence["native_source"], name, version)
    if type(raw) is not bytes or len(raw) > MAX_SOURCE_BYTES:
        raise _native_error("NATIVE_RESOURCE_LIMIT", "unexpected original source size or type")
    original_bytes = ", ".join(str(byte) for byte in raw)
    if evidence["native_source"]["k"] == "lets":
        source_rows = [_lean_declaration(d, typed=False) for d in evidence["native_source"]["declarations"]]
        ir_rows = [_lean_declaration(d, typed=True) for d in evidence["native_typed_ir"]["declarations"]]
        terms = (f"def sourceTerm : List SourceDecl := [{', '.join(source_rows)}]\n"
                 f"def irTerm : List IRDecl := [{', '.join(ir_rows)}]")
        encoding = "namedModulePrefix nameBytes versionBytes ++ encodeDecls sourceTerm"
        translation = "translateDecls [] declarationStart sourceTerm = some irTerm"
        run_source_term = "declOutcome (evalSourceDecls executionLimits [] declarationStart sourceTerm)"
        run_ir_term = "declOutcome (evalIRDecls executionLimits [] irTerm)"
        preservation = ("congrArg declOutcome (declaration_translation_preserves executionLimits sourceTerm "
                        "[] [] declarationStart irTerm typed_ir_translation)")
    else:
        terms = (f"def sourceTerm : Expr := {_lean_source(evidence['native_source'])}\n"
                 f"def irTerm : IR := {_lean_ir(evidence['native_typed_ir'])}")
        encoding = "encodeNamedModule nameBytes versionBytes sourceTerm"
        translation = "translateAt expressionStart sourceTerm = irTerm"
        run_source_term = "runSource executionLimits expressionStart declarationStart sourceTerm"
        run_ir_term = "runIR executionLimits declarationStart irTerm"
        preservation = "translation_preserves executionLimits expressionStart declarationStart sourceTerm"
    library = AFFINE_MODULE if _uses_point(evidence["native_source"]) else MODULE
    return f"""import {library}

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace SciCert.Language.V1.CompilerNative.Input
open SciCert.Language.V1.CompilerNative

def nameBytes : List UInt8 := {list(name.encode("ascii"))}
def versionBytes : List UInt8 := {list(version.encode("ascii"))}
def declarationStart : Nat := (namedModulePrefix nameBytes versionBytes).length
def expressionStart : Nat := declarationStart + bindingPrefix.length
{terms}
def originalBytes : List UInt8 := [{original_bytes}]
def executionLimits : Limits := {_lean_limits(evidence['limits'])}
def expectedOutcome : Outcome := {_lean_outcome(evidence['execution'])}

theorem source_bytes : (sourceHeader nameBytes versionBytes = true ∧ {encoding} = originalBytes) := by
  decide +kernel

theorem typed_ir_translation : {translation} := by
  decide +kernel

theorem source_replay : {run_source_term} = expectedOutcome := by
  decide +kernel

theorem ir_replay : {run_ir_term} = expectedOutcome := by
  decide +kernel

theorem meaning_preservation : {run_source_term} = {run_ir_term} :=
  {preservation}

theorem conclusion : (sourceHeader nameBytes versionBytes = true ∧ {encoding} = originalBytes) ∧
    {translation} ∧
    {run_source_term} = expectedOutcome ∧
    {run_ir_term} = expectedOutcome :=
  ⟨source_bytes, typed_ir_translation, source_replay, ir_replay⟩

#print axioms source_bytes
#print axioms typed_ir_translation
#print axioms source_replay
#print axioms ir_replay
#print axioms meaning_preservation
#print axioms conclusion
end SciCert.Language.V1.CompilerNative.Input
"""


def _helpers() -> list[Path]:
    root = Path(__file__).resolve().parent
    return [Path(__file__).resolve()] + [root / name for name in (
        "compiler.py", "parser.py", "checker.py", "modules.py", "runtime.py", "types.py", "ast.py", "affine.py", "exact_wire.py",
    )]


def _prove(original_source, evidence, installation, proof_source, budget, **originals):
    """Require a fresh, source-bound kernel result from every proof adapter."""
    report = _prove_route(original_source, evidence, installation, proof_source, budget, **originals)
    require(isinstance(report, Mapping) and all(report.get(k) is True for k in
            ("accepted", "kernel_checked", "per_input_kernel_proof")),
            "NATIVE_KERNEL_NOT_ESTABLISHED")
    require(all(report.get(key) for key in ("owned_library", "method_sources", "proof_environment",
            "proof_source_sha256", "proof_object_sha256", "checker_build", "registry")),
            "NATIVE_PROOF_IDENTITY")
    for key in ("method_audits", "input_audits"):
        audits = report.get(key)
        require(isinstance(audits, Mapping) and audits and
                all(isinstance(row, Mapping) and row.get("passed") is True for row in audits.values()),
                "NATIVE_PROOF_AUDIT")
    return report


def _prove_route(original_source: bytes, evidence: Mapping[str, Any], installation: LeanInstallation, proof_source: Any, budget: Budget, *, original_inputs=None, original_input_request=None, original_dependencies=(), original_module_lock=None) -> dict[str, Any]:
    module, originals = _native_route(evidence["profile"])
    if originals == "modules":
        return module.prove(original_source, evidence, installation, proof_source, budget,
                            dependencies=original_dependencies, module_lock=original_module_lock,
                            original_inputs=original_inputs, original_request=original_input_request)
    if originals == "request":
        return module.prove(original_source, evidence, installation, proof_source, budget,
                            original_inputs, original_input_request)
    if originals == "inputs":
        return module.prove(original_source, evidence, installation, proof_source, budget, original_inputs)
    if module is not None:
        return module.prove(original_source, evidence, installation, proof_source, budget)
    generated = render_native_proof(evidence, original_source=original_source)
    uses_point = _uses_point(evidence["native_source"])
    report = check_owned_source(
        installation,
        AFFINE_MODULES if uses_point else [MODULE],
        [*METHOD_AUDITS, *AFFINE_AUDITS] if uses_point else METHOD_AUDITS,
        INPUT_AUDITS,
        generated,
        proof_source,
        budget,
        helpers=_helpers(),
    )
    require(report.get("accepted") is True and report.get("kernel_checked") is True
            and report.get("per_input_kernel_proof") is True, "NATIVE_KERNEL_NOT_ESTABLISHED")
    return report


def certify_native(source: bytes, *, proof_backend: LeanInstallation, dependencies=(),
                   proof_source: Any, budget: Budget | None = None, limits=None,
                   compilation: Any = None, module_lock=None, inputs=None, input_request=None) -> dict[str, Any]:
    """Compile, execute, and freshly kernel-check one admitted native certificate."""
    require(type(proof_backend) is LeanInstallation, "NATIVE_LEAN_BACKEND",
            "An exact approved LeanInstallation is required")
    from .compiler_inputs import snapshot
    inputs = snapshot(inputs)
    dependencies = _snapshot_dependencies(dependencies)
    evidence = prepare_native(source, compilation, dependencies=dependencies, limits=limits, module_lock=module_lock, inputs=inputs, input_request=input_request)
    verification = _prove(source, evidence, proof_backend, proof_source, budget or Budget(ProofLimits(seconds=280)), original_inputs=inputs, original_dependencies=dependencies, original_module_lock=module_lock, **({"original_input_request":input_request} if input_request is not None else {}))
    return {
        "format": CERTIFICATE_FORMAT,
        "evidence": evidence,
        "verification": verification,
        "authority": _authority(evidence["profile"]),
    }


def validate_native_evidence(source: bytes, artifact: Any, *, dependencies=(), limits=None, module_lock=None, inputs=None, input_request=None) -> dict[str, Any]:
    """Host-only stale-artifact gate; retained verification is never authority."""
    if (type(artifact) is not dict or set(artifact) != {"format", "evidence", "verification", "authority"}
            or artifact.get("format") != CERTIFICATE_FORMAT):
        raise _native_error("NATIVE_CERTIFICATE_FORMAT", "expected a native translation certificate")
    evidence = prepare_native(source, artifact["evidence"].get("compilation")
                              if type(artifact["evidence"]) is dict else None,
                              dependencies=dependencies, limits=limits, module_lock=module_lock, inputs=inputs, input_request=input_request)
    if artifact["authority"] != _authority(evidence["profile"]):
        raise _native_error("NATIVE_AUTHORITY", "native authority exceeds its fragment-scoped fresh-proof claim")
    if canonical(artifact["evidence"]) != canonical(evidence):
        raise _native_error("NATIVE_EVIDENCE_MISMATCH",
                            "source, lock, typed IR, source map, plan, trace, outcome, or limits changed")
    return evidence


def replay_native(source: bytes, artifact: Any, *, proof_backend: LeanInstallation, dependencies=(),
                  proof_source: Any, budget: Budget | None = None, limits=None, module_lock=None, inputs=None, input_request=None) -> dict[str, Any]:
    """Rebuild all evidence and run a fresh proof, ignoring the stored report."""
    require(type(proof_backend) is LeanInstallation, "NATIVE_LEAN_BACKEND",
            "An exact approved LeanInstallation is required")
    from .compiler_inputs import snapshot
    inputs = snapshot(inputs)
    dependencies = _snapshot_dependencies(dependencies)
    evidence = validate_native_evidence(source, artifact, dependencies=dependencies, limits=limits, module_lock=module_lock, inputs=inputs, input_request=input_request)
    verification = _prove(source, evidence, proof_backend, proof_source, budget or Budget(ProofLimits(seconds=280)), original_inputs=inputs, original_dependencies=dependencies, original_module_lock=module_lock, **({"original_input_request":input_request} if input_request is not None else {}))
    return {
        "format": CERTIFICATE_FORMAT,
        "evidence": evidence,
        "verification": verification,
        "authority": _authority(evidence["profile"]),
    }


__all__ = [
    "CERTIFICATE_FORMAT", "EVIDENCE_FORMAT", "PROFILE", "BINDINGS_PROFILE", "TYPED_BINDINGS_PROFILE", "certify_native",
    "native_profile_inventory", "prepare_native", "render_native_proof", "replay_native", "validate_native_evidence",
]
