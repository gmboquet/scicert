"""Optional bounded Lean correspondence for the committed language/v1 parser.

The host parser supplies an immutable reference AST under the exact supplied
limits.  Owned Lean independently replays original bytes, checks an AST-driven
source grammar, every source span and literal, resource bounds, and equality of
the complete host-shaped AST.  Host SHA-256 and host AST capture remain in the
TCB.  There is no host-only success path and no complete Draft 6, semantic,
scientific, typing, or verified-compilation claim.
"""
from __future__ import annotations

from collections.abc import Mapping
from dataclasses import asdict
import copy
import json
from pathlib import Path
import re
import tempfile

from scicert.core.budget import Budget, Limits as ProcessLimits
from scicert.core.codec import raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.lean_bridge import LeanInstallation
from scicert.core.owned_kernel import check_owned_source

from . import ast as module_ast
from . import parser as module_parser
from .ast import Module, Node, Span, export
from .parser import DEFAULT_LIMITS, Limits, parse, tokenize


NATIVE_PROFILE = "scicert-language-v1-parser-correspondence-native/1"
REPORT_FORMAT = "scicert-language-v1-parser-native-report/1"
NATIVE_MODULES = ["SciCert.Wire." + name for name in [
    "StrictJson", "FormalGrammar", "GrammarLemmas", "ParserSoundness",
    "RecursiveSoundness", "ResourceSoundness", "RationalText",
]] + [
    "SciCert.Language.V1.Parser",
    "SciCert.Language.V1.ParserSoundness",
]
METHOD_AUDITS = [
    "SciCert.Language.V1.Parser.parseBytes_sound",
    "SciCert.Language.V1.Parser.hostView_sound",
]
INPUT_NAMESPACE = "SciCert.Language.V1.ParserInput"
INPUT_THEOREM = INPUT_NAMESPACE + ".correspondence"
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
ROOT = Path(__file__).resolve().parents[3]
HELPERS = [Path(path).resolve() for path in (module_parser.__file__, module_ast.__file__, __file__)]
PRIMITIVE_TYPES = frozenset({"Type", "Integer", "Rational", "Real", "Bool", "String"})
UNARY = frozenset({"+", "-", "not"})
BINARY = frozenset({
    "+", "-", "*", "/", "^", "==", "!=", "<", "<=", ">", ">=", "and", "or",
})
CANONICAL_NUMBER = re.compile(
    r"(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?(?:0|[1-9][0-9]*))?"
)
MAX_NATIVE_SOURCE_BYTES = 100_000


def _reject(message):
    raise VerificationError("UNSUPPORTED_PARSER_NATIVE_FRAGMENT", message)


def _helper_hashes():
    return {str(path.relative_to(ROOT)): raw_digest(path.read_bytes()) for path in HELPERS}


def _string(value):
    return json.dumps(value, ensure_ascii=False)


def _list(values):
    return "[" + ", ".join(values) + "]"


def _span(span):
    return f"⟨{span.start}, {span.end}, {span.line}, {span.column}⟩"


def _option(value):
    return "none" if value is None else "some " + value


def _exact_fields(node, kind, fields):
    require(type(node) is Node and node.kind == kind and set(node.fields) == set(fields),
            "PARSER_NATIVE_AST_SHAPE", f"expected {kind} with exact fields")


def _validate_type(node):
    if node is None:
        return
    _exact_fields(node, "type", {"name", "args"})
    require(node["name"] in PRIMITIVE_TYPES and node["args"] == (),
            "UNSUPPORTED_PARSER_NATIVE_FRAGMENT", "only unapplied primitive type annotations are admitted")


def _validate_expr(node):
    require(type(node) is Node, "PARSER_NATIVE_AST_SHAPE")
    kind = node.kind
    if kind == "number":
        _exact_fields(node, kind, {"text"})
        text = node["text"]
        require(type(text) is str and text, "PARSER_NATIVE_LITERAL")
        require(CANONICAL_NUMBER.fullmatch(text) is not None,
                "UNSUPPORTED_PARSER_NATIVE_FRAGMENT",
                "only canonical decimal literals with optional canonical exponents are admitted")
    elif kind == "string":
        _exact_fields(node, kind, {"value"})
        require(type(node["value"]) is str, "PARSER_NATIVE_LITERAL")
    elif kind == "bool":
        _exact_fields(node, kind, {"value"})
        require(type(node["value"]) is bool, "PARSER_NATIVE_LITERAL")
    elif kind == "name":
        _exact_fields(node, kind, {"name"})
        require(type(node["name"]) is str, "PARSER_NATIVE_NAME")
    elif kind == "array":
        _exact_fields(node, kind, {"items"})
        for item in node["items"]:
            _validate_expr(item)
    elif kind == "record_value":
        _exact_fields(node, kind, {"members"})
        for member in node["members"]:
            _exact_fields(member, "property", {"name", "value"})
            require(type(member["name"]) is str, "PARSER_NATIVE_NAME")
            _validate_expr(member["value"])
    elif kind == "unary":
        _exact_fields(node, kind, {"op", "operand"})
        require(node["op"] in UNARY, "UNSUPPORTED_PARSER_NATIVE_FRAGMENT")
        _validate_expr(node["operand"])
    elif kind == "binary":
        _exact_fields(node, kind, {"op", "left", "right"})
        require(node["op"] in BINARY, "UNSUPPORTED_PARSER_NATIVE_FRAGMENT")
        _validate_expr(node["left"])
        _validate_expr(node["right"])
    elif kind == "conditional":
        _exact_fields(node, kind, {"condition", "then", "otherwise"})
        _validate_expr(node["condition"])
        _validate_expr(node["then"])
        _validate_expr(node["otherwise"])
    elif kind == "call":
        _exact_fields(node, kind, {"callee", "arguments"})
        _validate_expr(node["callee"])
        for argument in node["arguments"]:
            _exact_fields(argument, "argument", {"name", "value"})
            require(argument["name"] is None or type(argument["name"]) is str,
                    "PARSER_NATIVE_NAME")
            _validate_expr(argument["value"])
    elif kind == "field":
        _exact_fields(node, kind, {"value", "name"})
        require(type(node["name"]) is str, "PARSER_NATIVE_NAME")
        _validate_expr(node["value"])
    elif kind == "index":
        _exact_fields(node, kind, {"value", "indices"})
        require(bool(node["indices"]), "UNSUPPORTED_PARSER_NATIVE_FRAGMENT")
        _validate_expr(node["value"])
        for index in node["indices"]:
            _validate_expr(index)
    else:
        _reject(f"expression kind {kind!r} is outside the bounded correspondence profile")


def _nodes(value):
    if isinstance(value, Node):
        yield value
        for child in value.fields.values():
            yield from _nodes(child)
    elif isinstance(value, Mapping):
        for child in value.values():
            yield from _nodes(child)
    elif isinstance(value, (tuple, list)):
        for child in value:
            yield from _nodes(child)


def _validate_fragment(module, raw, limits):
    require(type(module) is Module and module.source == raw, "PARSER_NATIVE_SOURCE_IDENTITY")
    for declaration in module.declarations:
        if declaration.kind == "input":
            _exact_fields(declaration, "input", {"name", "type"})
            _validate_type(declaration["type"])
        elif declaration.kind == "let":
            _exact_fields(declaration, "let", {"name", "type", "value"})
            _validate_type(declaration["type"])
            _validate_expr(declaration["value"])
        elif declaration.kind == "function":
            _exact_fields(declaration, "function", {
                "name", "generics", "parameters", "result", "effects", "limit", "body",
            })
            require(declaration["generics"] == () and declaration["effects"] == ("pure",) and
                    declaration["limit"] is None and len(declaration["body"]) == 1,
                    "UNSUPPORTED_PARSER_NATIVE_FRAGMENT",
                    "only plain single-return functions are admitted")
            _validate_type(declaration["result"])
            for parameter in declaration["parameters"]:
                _exact_fields(parameter, "parameter", {"name", "type"})
                _validate_type(parameter["type"])
            statement = declaration["body"][0]
            _exact_fields(statement, "return", {"value"})
            _validate_expr(statement["value"])
        else:
            _reject(f"declaration kind {declaration.kind!r} is outside the bounded correspondence profile")
    for node in _nodes(module.declarations):
        span = node.span
        require(type(span) is Span and all(type(getattr(span, field)) is int for field in
                ("start", "end", "line", "column")), "PARSER_NATIVE_SOURCE_SPAN")
        require(0 <= span.start <= span.end <= len(raw) and span.line >= 1 and span.column >= 1,
                "PARSER_NATIVE_SOURCE_SPAN")
    # Escapes are deliberately outside this profile, including private headers.
    for token in tokenize(raw, limits)[1]:
        if token.kind == "string":
            value = token.value.encode("utf-8")
            require(token.text.encode("utf-8") == b'"' + value + b'"' and
                    all(byte >= 32 and byte not in (34, 92, 127) for byte in value),
                    "UNSUPPORTED_PARSER_NATIVE_FRAGMENT",
                    "only direct UTF-8 strings without backslash escapes are admitted")


def _type(node):
    return f".primitive {_span(node.span)} {_string(node['name'])}"


def _expr(node):
    span = _span(node.span)
    kind = node.kind
    if kind == "number":
        return f".number {span} {_string(node['text'])}"
    if kind == "string":
        return f".string {span} {_string(node['value'])}"
    if kind == "bool":
        return f".boolean {span} {str(node['value']).lower()}"
    if kind == "name":
        return f".name {span} {_string(node['name'])}"
    if kind == "array":
        return f".array {span} {_list([_expr(item) for item in node['items']])}"
    if kind == "record_value":
        members = node["members"]
        return (f".record {span} {_list([_span(member.span) for member in members])} "
                f"{_list([_string(member['name']) for member in members])} "
                f"{_list([_expr(member['value']) for member in members])}")
    if kind == "unary":
        return f".unary {span} {_string(node['op'])} ({_expr(node['operand'])})"
    if kind == "binary":
        return (f".binary {span} {_string(node['op'])} ({_expr(node['left'])}) "
                f"({_expr(node['right'])})")
    if kind == "conditional":
        return (f".conditional {span} ({_expr(node['condition'])}) ({_expr(node['then'])}) "
                f"({_expr(node['otherwise'])})")
    if kind == "call":
        arguments = node["arguments"]
        return (f".call {span} ({_expr(node['callee'])}) "
                f"{_list([_span(argument.span) for argument in arguments])} "
                f"{_list([_option(_string(argument['name'])) if argument['name'] is not None else 'none'
                          for argument in arguments])} "
                f"{_list([_expr(argument['value']) for argument in arguments])}")
    if kind == "field":
        return f".field {span} ({_expr(node['value'])}) {_string(node['name'])}"
    if kind == "index":
        return (f".index {span} ({_expr(node['value'])}) "
                f"{_list([_expr(index) for index in node['indices']])}")
    raise AssertionError(kind)


def _parameter(node):
    return f"⟨{_span(node.span)}, {_string(node['name'])}, ({_type(node['type'])})⟩"


def _declaration(node):
    if node.kind == "input":
        return (f".input ⟨{_span(node.span)}, {_string(node['name'])}, "
                f"({_type(node['type'])})⟩")
    if node.kind == "let":
        annotation = "none" if node["type"] is None else f"some ({_type(node['type'])})"
        return (f".letBinding ⟨{_span(node.span)}, {_string(node['name'])}, {annotation}, "
                f"({_expr(node['value'])})⟩")
    statement = node["body"][0]
    return (f".function ⟨{_span(node.span)}, {_string(node['name'])}, "
            f"{_list([_parameter(parameter) for parameter in node['parameters']])}, "
            f"({_type(node['result'])}), ⟨{_span(statement.span)}, ({_expr(statement['value'])})⟩⟩")


def _host_module(module):
    return (f"⟨{_string(module.language)}, {_string(module.name)}, {_string(module.version)}, "
            f"{_list([_declaration(declaration) for declaration in module.declarations])}⟩")


def _limits(limits):
    return "⟨" + ", ".join(str(value) for value in (
        limits.max_source_bytes, limits.max_tokens, limits.max_depth,
        limits.max_numeric_digits, limits.max_decimal_exponent,
        limits.max_string_bytes, limits.max_declarations,
    )) + "⟩"


def _prepare(source, limits, sha256_host_bound):
    require(sha256_host_bound is True, "HOST_SHA256_PREMISE_REQUIRED",
            "the host must explicitly bind SHA-256 computed from the exact original bytes")
    require(type(limits) is Limits, "LIMITS_INVALID")
    require(type(source) in (bytes, str), "PARSER_NATIVE_SOURCE_TYPE")
    raw = source.encode("utf-8") if type(source) is str else source
    module = parse(raw, limits)
    _validate_fragment(module, raw, limits)
    generated = f"""import SciCert.Language.V1.ParserSoundness

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace {INPUT_NAMESPACE}
open SciCert.Language.V1.Parser

def originalBytes : List UInt8 := {_list([str(byte) for byte in raw])}

def parserLimits : Limits := {_limits(limits)}

def expectedHost : HostModule :=
  {_host_module(module)}

theorem correspondence :
    (parseHostBytes parserLimits originalBytes expectedHost).isSome = true := by
  decide +kernel

#print axioms correspondence
end {INPUT_NAMESPACE}
"""
    require(len(generated.encode("utf-8")) <= MAX_NATIVE_SOURCE_BYTES,
            "KERNEL_SOURCE_BYTE_LIMIT")
    return raw, module, generated


def render_parser_certificate(source, limits=DEFAULT_LIMITS, *, sha256_host_bound=False):
    """Render a fresh certificate from original bytes and the complete host AST."""
    return _prepare(source, limits, sha256_host_bound)[2]


def _assert_audits(evidence):
    require(evidence["accepted"] is True and evidence["kernel_checked"] is True and
            evidence["per_input_kernel_proof"] is True, "PARSER_NATIVE_AUDIT_MISSING")
    require(set(evidence["method_audits"]) == set(METHOD_AUDITS) and
            set(evidence["input_audits"]) == {INPUT_THEOREM}, "PARSER_NATIVE_AUDIT_MISSING")
    for cohort in (evidence["method_audits"], evidence["input_audits"]):
        for row in cohort.values():
            require(row["passed"] is True and set(row["axioms"]) <= ALLOWED_AXIOMS and
                    "sorryAx" not in row["axioms"], "PARSER_NATIVE_AXIOM_POLICY")


def verify_parser_correspondence(source, *, installation, limits=None,
                                 sha256_host_bound=False, proof_source=None, budget=None):
    """Freshly prove correspondence for one source packet, or raise fail-closed."""
    require(type(installation) is LeanInstallation, "UNSUPPORTED_LEAN_BACKEND")
    parser_limits = DEFAULT_LIMITS if limits is None else limits
    require(type(parser_limits) is Limits, "LIMITS_INVALID")
    initial_helpers = _helper_hashes()
    raw, module, generated = _prepare(source, parser_limits, sha256_host_bound)
    require(_helper_hashes() == initial_helpers, "REPLAY_HELPER_CHANGED")
    budget = budget or Budget(ProcessLimits(seconds=installation.timeout))
    if proof_source is None:
        with tempfile.TemporaryDirectory(prefix="scicert-v1-parser-native-") as folder:
            evidence = check_owned_source(
                installation, NATIVE_MODULES, METHOD_AUDITS, [INPUT_THEOREM], generated,
                Path(folder) / "ParserInput.lean", budget, helpers=HELPERS,
            )
    else:
        evidence = check_owned_source(
            installation, NATIVE_MODULES, METHOD_AUDITS, [INPUT_THEOREM], generated,
            proof_source, budget, helpers=HELPERS,
        )
    require(_helper_hashes() == initial_helpers, "REPLAY_HELPER_CHANGED")
    _assert_audits(evidence)
    return {
        "format": REPORT_FORMAT,
        "profile": NATIVE_PROFILE,
        "accepted": True,
        "kernel_checked": True,
        "per_input_kernel_proof": True,
        "input_proof_reused": False,
        "source_sha256": raw_digest(raw),
        "source_hex": raw.hex(),
        "source_bytes": len(raw),
        "limits": asdict(parser_limits),
        "host_module": export(module),
        "host_premises": {
            "sha256_host_bound": True,
            "sha256": "host-recomputed-from-exact-original-bytes",
            "ast_capture": "host-parser-output-under-exact-supplied-limits",
        },
        "native_scope": {
            "original_utf8_bytes": True,
            "independent_ast_grammar": True,
            "exact_spans_and_literals": True,
            "resource_bounds": True,
            "complete_host_ast_correspondence": True,
            "draft6_complete": False,
            "python_equivalence_for_unadmitted_constructs": False,
            "semantic_or_type_authority": False,
            "scientific_qualification": False,
            "verified_compilation": False,
            "sha256_computed_by_lean": False,
            "host_ast_capture_in_tcb": True,
            "host_fallback": False,
        },
        "kernel": evidence,
    }


def _stable_evidence(value):
    """Exclude only measured timing and cache-origin labels from replay equality."""
    stable = copy.deepcopy(value)
    kernel = stable.get("kernel", {}) if type(stable) is dict else {}
    if type(kernel) is dict:
        kernel.pop("elapsed_seconds", None)
        library = kernel.get("owned_library", {})
        if type(library) is dict:
            library.pop("origin", None)
            library.pop("fresh_compilations", None)
        for row in kernel.get("method_compilations", []):
            if type(row) is dict:
                row.pop("compilation_origin", None)
                row.pop("freshly_compiled", None)
    return stable


def revalidate_parser_native_evidence(evidence, *, installation, proof_source=None, budget=None):
    """Rerun the full native proof and compare all stable retained evidence."""
    require(type(installation) is LeanInstallation, "UNSUPPORTED_LEAN_BACKEND")
    require(type(evidence) is dict and evidence.get("format") == REPORT_FORMAT,
            "PARSER_NATIVE_EVIDENCE_INVALID")
    try:
        raw = bytes.fromhex(evidence["source_hex"])
        fields = evidence["limits"]
        require(type(fields) is dict and set(fields) == set(asdict(DEFAULT_LIMITS)),
                "LIMITS_INVALID")
        limits = Limits(**fields)
        require(evidence["host_premises"]["sha256_host_bound"] is True,
                "HOST_SHA256_PREMISE_REQUIRED")
    except (KeyError, TypeError, ValueError) as error:
        raise VerificationError("PARSER_NATIVE_EVIDENCE_INVALID", str(error)) from error
    current = verify_parser_correspondence(
        raw, installation=installation, limits=limits, sha256_host_bound=True,
        proof_source=proof_source, budget=budget,
    )
    require(_stable_evidence(current) == _stable_evidence(evidence),
            "STALE_PARSER_NATIVE_EVIDENCE",
            "retained evidence differs from a fresh full native replay")
    return current


__all__ = [
    "ALLOWED_AXIOMS", "HELPERS", "INPUT_NAMESPACE", "INPUT_THEOREM", "METHOD_AUDITS",
    "NATIVE_MODULES", "NATIVE_PROFILE", "REPORT_FORMAT", "render_parser_certificate",
    "revalidate_parser_native_evidence", "verify_parser_correspondence",
]
