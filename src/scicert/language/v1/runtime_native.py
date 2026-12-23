"""Optional owned-Lean replay for a bounded pure SciCert 1.0 runtime fragment.

The committed parser/checker/interpreter remain unchanged. The committed runtime
is executed once as a reference; an independent Lean operational evaluator must
then kernel-prove equality of the complete value or failure, steps, and trace.
There is deliberately no host-only fallback. AST serialization, numeric literal
decoding, source hashing, and parser/checker admission remain in the host bridge
and its TCB; this interface does not verify the parser or qualify scientific code.
"""
from __future__ import annotations

from collections.abc import Mapping
from dataclasses import asdict
from fractions import Fraction
import json
from pathlib import Path
import tempfile

from scicert.core.budget import Budget, Limits as VerificationLimits
from scicert.core.codec import raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.lean_bridge import LeanInstallation
from scicert.core.owned_kernel import check_owned_source

from .ast import LanguageError, Module, Node, Span, export
from .exact_wire import decimal_integer
from .parser import parse
from .runtime import Limits, Quantity, encode_value, execute
from .types import unit_info


NATIVE_MODULES = [
    "SciCert.Units",
    "SciCert.Scientific.Measures",
    "SciCert.Language.Types",
    "SciCert.Language.V1.RuntimeSemantics",
    "SciCert.Language.V1.RuntimeProofs",
]
NATIVE_METHODS = [
    "SciCert.Language.V1.RuntimeProofs.exact_arithmetic",
    "SciCert.Language.V1.RuntimeProofs.division_failure_retained",
    "SciCert.Language.V1.RuntimeProofs.function_trace_retained",
    "SciCert.Language.V1.RuntimeProofs.zero_step_budget",
    "SciCert.Language.V1.RuntimeProofs.quantity_arithmetic",
    "SciCert.Language.V1.RuntimeProofs.quantity_unit_mismatch",
]
INPUT_THEOREM = "SciCert.Language.V1.RuntimeReplay.native_replay"
ROOT = Path(__file__).resolve().parents[3]
HELPERS = [
    ROOT / "scicert/language/v1/runtime.py",
    ROOT / "scicert/language/v1/exact_wire.py",
    ROOT / "scicert/language/v1/checker.py",
    ROOT / "scicert/language/v1/types.py",
    ROOT / "scicert/language/v1/ast.py",
    ROOT / "scicert/language/v1/parser.py",
    ROOT / "scicert/language/v1/runtime_native.py",
]
UNARY = {"+": "plus", "-": "minus", "not": "not"}
BINARY = {
    "+": "add", "-": "sub", "*": "mul", "/": "div", "^": "pow",
    "==": "eq", "!=": "ne", "<": "lt", "<=": "le", ">": "gt", ">=": "ge",
    "and": "and", "or": "or",
}
SCALAR_TYPES = {"Integer", "Rational", "Real", "Bool"}


def _plain(value):
    if isinstance(value, Mapping):
        return {key: _plain(item) for key, item in value.items()}
    if isinstance(value, (tuple, list)):
        return [_plain(item) for item in value]
    return value


def _reject(message):
    raise VerificationError("UNSUPPORTED_NATIVE_FRAGMENT", message)


def _identifier(name):
    if (type(name) is not str or not name or len(name) > 1024 or not name.isascii()):
        _reject("native names must be bounded ASCII source identifiers")


def _scalar_type(node):
    if node is None:
        return
    if not isinstance(node, Node) or node.kind != "type" or node["name"] not in SCALAR_TYPES or node.get("args"):
        _reject("only exact numeric and Bool source types are admitted")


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


def _validate_source_identity(module):
    require(type(module) is Module, "NATIVE_MODULE_REQUIRED")
    require(type(module.source) is bytes and module.language == "1.0", "NATIVE_SOURCE_IDENTITY")
    for node in _nodes(module.declarations):
        span = node.span
        require(type(span) is Span and all(type(getattr(span, field)) is int for field in
                ("start", "end", "line", "column")), "NATIVE_SOURCE_SPAN")
        require(0 <= span.start <= span.end <= len(module.source) and
                span.line >= 1 and span.column >= 1, "NATIVE_SOURCE_SPAN")
    # Reparsing binds the supplied immutable AST to the exact current bytes. In
    # particular, dataclasses.replace cannot attach a stale AST to new bytes.
    reparsed = parse(module.source)
    require(export(reparsed) == export(module), "NATIVE_SOURCE_CHANGED",
            "module declarations and spans do not match the current source bytes")


def _validate_fragment(module, binding):
    _validate_source_identity(module)
    _identifier(binding)
    declarations = module.declarations
    lets = {declaration["name"]: index for index, declaration in enumerate(declarations)
            if declaration.kind == "let"}
    functions = {declaration["name"]: declaration for declaration in declarations
                 if declaration.kind == "function"}
    names = [declaration.get("name") for declaration in declarations]
    require(len(names) == len(set(names)), "UNSUPPORTED_NATIVE_FRAGMENT", "duplicate declarations")
    require(binding in lets, "UNSUPPORTED_NATIVE_FRAGMENT", "native binding must be a top-level immutable let")
    require(all(declaration.kind in ("let", "function") for declaration in declarations),
            "UNSUPPORTED_NATIVE_FRAGMENT", "only pure functions and immutable globals are admitted")
    edges = {name: set() for name in functions}

    def expression(node, locals_, previous_globals, owner=None, callee_position=False):
        if not isinstance(node, Node):
            _reject("expression must be a source node")
        kind = node.kind
        if kind in {"number", "quantity"}:
            require(type(node["text"]) is str, "UNSUPPORTED_NATIVE_FRAGMENT")
            if kind == "quantity":
                require(type(node["unit"]) is str, "UNSUPPORTED_NATIVE_FRAGMENT")
                try:
                    unit_info(node["unit"])
                except LanguageError as error:
                    raise VerificationError("UNSUPPORTED_NATIVE_FRAGMENT", error.message) from None
            return
        if kind == "bool":
            require(type(node["value"]) is bool, "UNSUPPORTED_NATIVE_FRAGMENT")
            return
        if kind == "name":
            name = node["name"]
            _identifier(name)
            if name in locals_:
                return
            if name in lets and name not in previous_globals:
                _reject("forward or cyclic global references are not admitted")
            if name in functions and not callee_position:
                _reject("functions are admitted only as direct call targets")
            return
        if kind == "unary":
            require(node["op"] in UNARY, "UNSUPPORTED_NATIVE_FRAGMENT")
            expression(node["operand"], locals_, previous_globals, owner)
            return
        if kind == "binary":
            require(node["op"] in BINARY, "UNSUPPORTED_NATIVE_FRAGMENT")
            expression(node["left"], locals_, previous_globals, owner)
            expression(node["right"], locals_, previous_globals, owner)
            return
        if kind == "conditional":
            for field in ("condition", "then", "otherwise"):
                expression(node[field], locals_, previous_globals, owner)
            return
        if kind == "call":
            callee = node["callee"]
            require(callee.kind == "name" and callee["name"] in functions and
                    callee["name"] not in locals_, "UNSUPPORTED_NATIVE_FRAGMENT",
                    "only direct named function application is admitted")
            expression(callee, locals_, previous_globals, owner, True)
            if owner is not None:
                edges[owner].add(callee["name"])
            for argument in node["arguments"]:
                require(argument.kind == "argument", "UNSUPPORTED_NATIVE_FRAGMENT")
                if argument.get("name") is not None:
                    _identifier(argument["name"])
                expression(argument["value"], locals_, previous_globals, owner)
            return
        _reject(f"unsupported expression {kind}")

    for index, declaration in enumerate(declarations):
        name = declaration["name"]
        _identifier(name)
        previous_globals = frozenset(item["name"] for item in declarations[:index] if item.kind == "let")
        if declaration.kind == "let":
            _scalar_type(declaration.get("type"))
            expression(declaration["value"], frozenset(), previous_globals)
            continue
        require(not declaration.get("generics") and declaration.get("limit") is None,
                "UNSUPPORTED_NATIVE_FRAGMENT", "generic, recursive-fuel, or limited functions are not admitted")
        require(tuple(declaration.get("effects", ("pure",))) == ("pure",),
                "UNSUPPORTED_NATIVE_FRAGMENT", "only pure functions are admitted")
        _scalar_type(declaration["result"])
        parameters = declaration["parameters"]
        for parameter in parameters:
            require(parameter.kind == "parameter", "UNSUPPORTED_NATIVE_FRAGMENT")
            _identifier(parameter["name"])
            _scalar_type(parameter["type"])
        body = declaration["body"]
        require(bool(body) and body[-1].kind == "return" and
                all(statement.kind == "let" for statement in body[:-1]),
                "UNSUPPORTED_NATIVE_FRAGMENT", "function bodies must be immutable lets followed by one return")
        locals_ = {parameter["name"] for parameter in parameters}
        for statement in body:
            if statement.kind == "let":
                _identifier(statement["name"])
                require(statement["name"] not in locals_, "UNSUPPORTED_NATIVE_FRAGMENT",
                        "same-scope duplicate locals are not admitted")
                _scalar_type(statement.get("type"))
                expression(statement["value"], frozenset(locals_), previous_globals, name)
                locals_.add(statement["name"])
            else:
                expression(statement["value"], frozenset(locals_), previous_globals, name)

    # A direct call graph cycle would change committed runtime fuel behavior.
    visiting, finished = set(), set()
    def acyclic(name):
        if name in finished:
            return
        require(name not in visiting, "UNSUPPORTED_NATIVE_FRAGMENT", "recursive functions are not admitted")
        visiting.add(name)
        for target in edges[name]:
            acyclic(target)
        visiting.remove(name)
        finished.add(name)
    for name in functions:
        acyclic(name)


def _helper_hashes():
    return {str(path.relative_to(ROOT)): raw_digest(path.read_bytes()) for path in HELPERS}


def _string(value):
    return json.dumps(value, ensure_ascii=True)


def _span(span, source_sha256, source_bytes):
    return (f"⟨{_string(source_sha256)}, {source_bytes}, {span.start}, {span.end}, "
            f"{span.line}, {span.column}⟩")


def _rational(value):
    return f"(({decimal_integer(value.numerator)} : ℚ) / ({decimal_integer(value.denominator)} : ℚ))"


def _number_metadata(text, limits):
    exponent_text = text.lower().split("e")[-1] if "e" in text.lower() else "0"
    digits = len(exponent_text.lstrip("+-"))
    exponent = int(exponent_text) if digits <= 6 else 0
    within = digits <= 6 and abs(exponent) * 4 <= limits.max_bits
    # The value is unreachable when the exponent guard fails; avoiding huge host
    # allocation here mirrors the committed interpreter's guard-before-Fraction order.
    value = Fraction(text) if within else Fraction(0)
    return exponent, digits, value


def _expression(node, source_sha256, source_bytes, limits):
    return f"({_expression_unwrapped(node, source_sha256, source_bytes, limits)})"


def _expression_unwrapped(node, source_sha256, source_bytes, limits):
    span = _span(node.span, source_sha256, source_bytes)
    kind = node.kind
    if kind in {"number", "quantity"}:
        exponent, digits, value = _number_metadata(node["text"], limits)
        number = f"{span} {_string(node['text'])} ({exponent} : Int) {digits} {_rational(value)}"
        if kind == "number":
            return f".number {number}"
        dimension, scale = unit_info(node["unit"])
        axes = ", ".join(f"({axis} : Int)" for axis in dimension)
        return f".quantity {number} {_rational(scale)} [{axes}]"
    if kind == "bool":
        return f".boolean {span} {str(node['value']).lower()}"
    if kind == "name":
        return f".name {span} {_string(node['name'])}"
    if kind == "unary":
        return f".unary {span} .{UNARY[node['op']]} {_expression(node['operand'], source_sha256, source_bytes, limits)}"
    if kind == "binary":
        left = _expression(node["left"], source_sha256, source_bytes, limits)
        right = _expression(node["right"], source_sha256, source_bytes, limits)
        return f".binary {span} .{BINARY[node['op']]} {left} {right}"
    if kind == "conditional":
        condition = _expression(node["condition"], source_sha256, source_bytes, limits)
        then = _expression(node["then"], source_sha256, source_bytes, limits)
        otherwise = _expression(node["otherwise"], source_sha256, source_bytes, limits)
        return f".conditional {span} {condition} {then} {otherwise}"
    if kind == "call":
        callee = _expression(node["callee"], source_sha256, source_bytes, limits)
        arguments = []
        for argument in node["arguments"]:
            argument_span = _span(argument.span, source_sha256, source_bytes)
            label = "none" if argument.get("name") is None else f"(some {_string(argument['name'])})"
            value = _expression(argument["value"], source_sha256, source_bytes, limits)
            arguments.append(f"({argument_span}, {label}, {value})")
        return f".call {span} {callee} [{', '.join(arguments)}]"
    raise VerificationError("UNSUPPORTED_NATIVE_FRAGMENT", f"cannot serialize {kind}")


def _module_expression(module, limits):
    declarations = []
    for declaration in module.declarations:
        span = _span(declaration.span, module.source_sha256, len(module.source))
        name = _string(declaration["name"])
        if declaration.kind == "let":
            value = _expression(declaration["value"], module.source_sha256, len(module.source), limits)
            declarations.append(f".letBinding {span} {name} {value}")
            continue
        parameters = ", ".join(_string(parameter["name"]) for parameter in declaration["parameters"])
        statements = []
        for statement in declaration["body"]:
            statement_span = _span(statement.span, module.source_sha256, len(module.source))
            value = _expression(statement["value"], module.source_sha256, len(module.source), limits)
            if statement.kind == "let":
                statements.append(f".letBinding {statement_span} {_string(statement['name'])} {value}")
            else:
                statements.append(f".returnValue {statement_span} {value}")
        declarations.append(f".function {span} {name} [{parameters}] [{', '.join(statements)}]")
    return f"⟨{_string(module.source_sha256)}, {len(module.source)}, [{', '.join(declarations)}]⟩"


def _limits_expression(limits):
    return ("{ maxSteps := " + str(limits.max_steps) + ", maxDepth := " + str(limits.max_depth) +
            ", maxBits := " + str(limits.max_bits) + ", maxCalls := " + str(limits.max_calls) +
            ", maxTraceEvents := " + str(limits.max_trace_events) + " }")


def _value_expression(value):
    if type(value) is Fraction:
        return f"(.number {_rational(value)})"
    if type(value) is bool:
        return f"(.boolean {str(value).lower()})"
    if isinstance(value, Quantity):
        axes = ", ".join(f"({axis} : Int)" for axis in value.dimension)
        return f"(.quantity {_rational(value.reference_value)} [{axes}])"
    raise VerificationError("UNSUPPORTED_NATIVE_FRAGMENT", "native result must be an exact scalar or quantity")


def _event_expression(event, source_sha256, source_bytes):
    kind = event["event"]
    start = event["source_start"]
    if kind == "binding":
        require(set(event) == {"event", "source_start", "name"}, "NATIVE_TRACE_SHAPE")
        return f".binding {start} {_string(event['name'])}"
    if kind == "branch":
        require(set(event) == {"event", "source_start", "selected"}, "NATIVE_TRACE_SHAPE")
        return f".branch {start} {_string(event['selected'])}"
    if kind in ("call", "return"):
        require(set(event) == {"event", "source_start", "function"}, "NATIVE_TRACE_SHAPE")
        constructor = "call" if kind == "call" else "returned"
        return f".{constructor} {start} {_string(event['function'])}"
    if kind == "call_failed":
        require(set(event) == {"event", "source_start", "function", "reason"}, "NATIVE_TRACE_SHAPE")
        return f".callFailed {start} {_string(event['function'])} {_string(event['reason'])}"
    raise VerificationError("NATIVE_TRACE_SHAPE", f"unexpected trace event {kind}")


def _render_expected(expected):
    """Render the complete host outcome; tests adversarially alter this string."""
    source_sha256, source_bytes = expected["source_sha256"], expected["source_bytes"]
    if expected["status"] == "success":
        outcome = f".success {_value_expression(expected['value'])}"
    else:
        error = expected["failure"]
        span = _span(error.span, source_sha256, source_bytes)
        outcome = f".failure ⟨{_string(error.code)}, {_string(error.message)}, {span}⟩"
    trace = ", ".join(_event_expression(event, source_sha256, source_bytes) for event in expected["trace"])
    return f"⟨{outcome}, {expected['steps']}, [{trace}]⟩"


def _proof_source(module, binding, limits, expected):
    rendered_module = _module_expression(module, limits)
    rendered_expected = _render_expected(expected)
    return f"""import SciCert.Language.V1.RuntimeProofs

namespace SciCert.Language.V1.RuntimeReplay
open SciCert.Language.V1.RuntimeSemantics

def replayModule : Module := {rendered_module}
def replayLimits : Limits := {_limits_expression(limits)}
def expectedResult : ExecutionResult := {rendered_expected}

theorem native_replay : execute replayModule {_string(binding)} replayLimits = expectedResult := by
  decide +kernel

#print axioms native_replay
end SciCert.Language.V1.RuntimeReplay
"""


def replay_native(module, installation, binding="result", limits=None, working_directory=None):
    """Kernel-replay one exact scalar or quantity binding, including failures and full traces.

    Expected source runtime failures are returned as verified failure outcomes.
    Admission errors, stale bytes, backend failures, changed traces, and any
    semantic mismatch raise instead. No host result is returned as native success
    without a fresh accepted per-input kernel proof.
    """
    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    require(limits is None or type(limits) is Limits, "LIMITS_INVALID")
    runtime_limits = Limits() if limits is None else limits
    _validate_fragment(module, binding)
    initial_export = export(module)
    initial_helpers = _helper_hashes()
    try:
        reference = execute(module, binding=binding, limits=runtime_limits)
        expected = {
            "status": "success", "value": reference.value, "trace": reference.trace,
            "steps": reference.steps, "failure": None,
        }
    except LanguageError as error:
        if not hasattr(error, "execution_trace") or not hasattr(error, "execution_steps"):
            raise
        expected = {
            "status": "failure", "value": None, "trace": error.execution_trace,
            "steps": error.execution_steps, "failure": error,
        }
    require(export(module) == initial_export and _helper_hashes() == initial_helpers,
            "REPLAY_HELPER_CHANGED")
    if expected["status"] == "success":
        require(type(expected["value"]) in (Fraction, bool) or isinstance(expected["value"], Quantity),
                "UNSUPPORTED_NATIVE_FRAGMENT", "native result must be an exact number, Bool, or quantity")
    expected.update(source_sha256=module.source_sha256, source_bytes=len(module.source))
    source = _proof_source(module, binding, runtime_limits, expected)
    require(len(source.encode("utf-8")) <= 100_000, "KERNEL_SOURCE_BYTE_LIMIT")
    if working_directory is not None:
        Path(working_directory).mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=working_directory, prefix="scicert-v1-native-") as directory:
        audit = check_owned_source(
            installation, NATIVE_MODULES, NATIVE_METHODS, [INPUT_THEOREM], source,
            Path(directory) / "RuntimeReplay.lean",
            Budget(VerificationLimits(seconds=installation.timeout)), helpers=HELPERS,
        )
    require(export(module) == initial_export and _helper_hashes() == initial_helpers,
            "REPLAY_HELPER_CHANGED")
    require(audit["accepted"] and audit["kernel_checked"] and audit["per_input_kernel_proof"],
            "NATIVE_AUDIT_MISSING")
    trace = _plain(expected["trace"])
    outcome = {
        "status": expected["status"], "steps": expected["steps"], "trace": trace,
        "value": encode_value(expected["value"]) if expected["status"] == "success" else None,
        "failure": None if expected["status"] == "success" else {
            "code": expected["failure"].code,
            "message": expected["failure"].message,
            "span": _plain(export(expected["failure"].span)),
        },
    }
    return {
        "format": "scicert-language-v1-native-replay/0.1",
        "accepted": True, "kernel_checked": True,
        "source_sha256": module.source_sha256, "source_bytes": len(module.source),
        "binding": binding, "limits": asdict(runtime_limits),
        "outcome": outcome,
        "value": expected["value"] if expected["status"] == "success" else None,
        "trace": trace, "steps": expected["steps"],
        "native": audit,
        "runtime_sha256": initial_helpers["scicert/language/v1/runtime.py"],
        "checker_sha256": initial_helpers["scicert/language/v1/checker.py"],
        "runtime_native_sha256": initial_helpers["scicert/language/v1/runtime_native.py"],
        "authority": "bounded pure operational-semantics replay only",
        "host_bridge_in_tcb": True, "parser_verified": False,
        "host_fallback": False, "scientific_qualification": False,
    }
