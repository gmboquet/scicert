"""Original-source certification of bounded serial workers and ordered collections."""
from dataclasses import asdict
from pathlib import Path

from scicert.core.codec import raw_digest
from scicert.core.lean_source import byte_source, kernel_decision

from . import compiler_iteration as iteration, compiler_native as native
from .ast import export
from .compiler import encode_value, run_compiled
from .compiler_record_inputs import request_packet
from .parser import parse

PROFILE = "canonical-bounded-workers/1"
REQUESTS = "SciCert.Language.Compilation.BoundedIterationRequests"
MODULES = [f"SciCert.Wire.{name}" for name in (
    "StrictJson", "FormalGrammar", "GrammarLemmas", "ParserSoundness", "RecursiveSoundness",
    "ResourceSoundness", "RationalText", "Fields",
)] + [native.MODULE, iteration.MODULE, REQUESTS]
METHODS = [f"{REQUESTS}.{name}" for name in (
    "original_request_document_sound", "replayDetailed_uses_originals", "replayDetailed_workerExecutable",
    "replayDetailed_result_typed", "replayDetailed_matches_schemas", "replayDetailedAt_exact",
)] + [iteration.MODULE + ".executeDetailed_steps_bounded"]
INPUTS = [native.INPUT_NAMESPACE + "." + name for name in (
    "source_bytes", "typed_translation", "input_request", "ir_replay", "source_replay",
    "meaning_preservation", "step_budget",
)]
FAILURES = {"DIVISION_BY_ZERO": ".divisionByZero", "RESOURCE_LIMIT": ".resourceLimit"}
RESOURCE_DIAGNOSTICS = {"while iteration limit exhausted", "exact arithmetic bit budget exhausted"}
EVENTS = {
    "call": ("call", ("call", "emitCall"), ("function",)),
    "return": ("returned", ("call", "emitCall"), ("function",)),
    "call_failed": ("callFailed", ("call", "emitCall"), ("function", "reason")),
    "binding": ("binding", ("binding",), ("name",)),
    "iteration": ("iteration", ("forLoop", "whileLoop"), ("iteration",)),
    "break": ("stopLoop", ("stopLoop",), ()),
    "continue": ("nextLoop", ("nextLoop",), ()),
    "parallel_start": ("parallelStart", ("parallelCollect",), ("tasks",)),
    "task_start": ("taskStart", ("parallelCollect",), ("index",)),
    "task_success": ("taskSuccess", ("parallelCollect",), ("index",)),
    "task_failed": ("taskFailed", ("parallelCollect",), ("index", "reason")),
    "parallel_aborted": ("parallelAborted", ("parallelCollect",), ("never_started",)),
}


def requested(roots):
    if len(roots) < 2 or roots[-1]["kind"] != "let" or roots[-2]["kind"] != "function":
        return False
    if any(s["kind"] == "parallel" for s in roots[-2]["fields"]["body"]):
        return len(roots) >= 3 and roots[-3]["kind"] == "function" and all(
            r["kind"] in {"input", "record"} for r in roots[:-3])
    return all(r["kind"] in {"input", "record"} for r in roots[:-2]) and any(
        s["kind"] in {"for", "while", "var", "assign"} for s in roots[-2]["fields"]["body"])


def execution(receipt, rows):
    diagnostic = receipt["diagnostic"]
    code = diagnostic["code"] if diagnostic else None
    iteration.admit(receipt["steps"] <= 4096, "The worker checker permits at most 4096 execution steps")
    iteration.admit((receipt["outcome"] == "SUCCESS" and diagnostic is None) or
                    (code in FAILURES and (code != "RESOURCE_LIMIT" or
                                          diagnostic["message"] in RESOURCE_DIAGNOSTICS)),
                    "The worker needs a completed value or an admitted runtime diagnostic")
    sites = {(r["op"], r["span"][0]): r["span"] for r in rows}
    trace = []
    for event in receipt["trace"]:
        iteration.admit(event["event"] in EVENTS, "Unsupported worker trace event")
        _, row_ops, fields = EVENTS[event["event"]]
        iteration.admit(set(event) == {"event", "source_start", "source_sha256", *fields}
                        and event["source_sha256"] == receipt["source_sha256"],
                        "Worker trace event must belong to the original module")
        spans = [sites[op, event["source_start"]] for op in row_ops
                 if (op, event["source_start"]) in sites]
        iteration.admit(len(spans) == 1, "Worker trace event has no unique original source span")
        trace.append({"event": event["event"], "span": spans[0], **{key: event[key] for key in fields}})
    span = diagnostic["span"] if diagnostic else None
    return {"status": receipt["outcome"], "code": code, "value": receipt["value"], "steps": receipt["steps"],
            "failure_span": [span["start"], span["end"]] if span else None, "trace": trace}


def prepare(source, compiled, limits, inputs, original_request):
    return prepare_with_receipt(source, compiled, limits, inputs, original_request)[0]


def prepare_with_receipt(source, compiled, limits, inputs, original_request):
    """Retain the exact source execution used to prepare the bounded worker proof."""
    limits = native._limits(limits)
    iteration.admit(limits == native.Limits(), "Use the standard execution limits for bounded workers")
    iteration.admit(source.isascii(), "Use bounded ASCII worker source")
    names = compiled["inputs"]
    if not names and (inputs or original_request is not None):
        raise native._native_error("NATIVE_INPUT_UNUSED", "The original source declares no inputs")
    if len(names) > 16 or any(ty != iteration.RATIONAL for ty in names.values()):
        raise native._native_error("NATIVE_INPUT_REQUEST", "Bounded workers admit up to sixteen rational inputs")
    if names and original_request is None:
        raise native._native_error("NATIVE_INPUT_REQUEST", "Supply the original worker request bytes")
    inputs, request = request_packet(inputs, original_request)
    encoded = {name: encode_value(value) for name, value in (inputs or {}).items()}
    if set(encoded) != set(names) or any(value.get("kind") != "number" for value in encoded.values()):
        raise native._native_error("NATIVE_INPUT_REQUEST", "Supply exactly the declared rational inputs")
    parsed = export(parse(source))
    project = iteration.project
    syntax = project(source, parsed["declarations"], parsed["name"], parsed["version"], typed=False, detailed=True)
    rows = project(source, compiled["typed_ir"], compiled["module"], compiled["version"], typed=True, detailed=True)
    receipt = native.run_source(source, inputs=inputs, limits=limits)
    iteration.admit(receipt == run_compiled(source, compiled, inputs=inputs, limits=limits),
                    "The original and compiled worker receipts must agree")
    return {
        "format": native.EVIDENCE_FORMAT, "profile": PROFILE, "compilation": compiled,
        "source_sha256": compiled["source_sha256"], "source_bytes": source.decode("ascii"),
        "module_lock_sha256": native.digest(compiled["lock"]), "typed_ir_sha256": native.digest(compiled["typed_ir"]),
        "execution_plan_sha256": native.digest(compiled["execution_plan"]),
        "compilation_identity": compiled["identity"], "source_map": "original-module-and-utf8-byte-spans/1",
        "native_source": syntax, "native_typed_ir": rows, "limits": asdict(limits),
        "inputs": encoded, "input_request_sha256": native.digest(encoded),
        "input_request_bytes": request.decode("ascii"), "input_request_bytes_sha256": raw_digest(request),
        "execution": execution(receipt, rows),
    }, receipt


def record_fields(value, schema, labels):
    iteration.admit(type(value) is dict and set(value) == {"kind", "type", "fields"}
                    and value["kind"] == "record" and value["type"] == schema,
                    "The worker must return a record of its declared type")
    fields = value["fields"]
    iteration.admit(type(fields) is dict and set(fields) == set(labels) and all(
        type(field) is dict and set(field) == {"kind", "value"} and field["kind"] == "number"
        for field in fields.values()
    ),
                    "The result must have exactly the declared rational fields")
    return "[" + ", ".join(f"({iteration.string_term(name)}, {native._lean_rational(fields[name]['value'])})"
                            for name in labels) + "]"


def result_term(value, rows):
    binding = rows[rows[-1]["children"][-1]]
    declared = rows[binding["children"][0]]["type"]
    if isinstance(declared, list) and declared[0] in {"record", "recordArray"}:
        kind, schema = declared
        labels = next((r["args"][1] for r in rows if r["op"] == "recordDecl" and r["args"][0] == schema), None)
        iteration.admit(labels is not None, "The record result must have a declared schema")
        name = iteration.string_term(schema)
        if kind == "record":
            return f".record {name} {record_fields(value, schema, labels)}"
        iteration.admit(type(value) is dict and set(value) == {"kind", "items"}
                        and value["kind"] == "array" and type(value["items"]) is list, "Expected ordered worker records")
        items = ", ".join(record_fields(item, schema, labels) for item in value["items"])
        return f".recordArray {name} [{items}]"
    iteration.admit(value is not None, "The completed worker must have a value")
    return ".scalar " + native._lean_value(value).removeprefix("some ")


def event_term(event):
    kind = event["event"]
    iteration.admit(kind in EVENTS, "Unsupported worker proof event")
    operation, _, fields = EVENTS[kind]
    iteration.admit(set(event) == {"event", "span", *fields}, "Invalid worker proof event fields")
    term = [f".{operation}", native._lean_span(event["span"])]
    for key in fields:
        value = event[key]
        if key == "function":
            term.append(iteration.string_term(value))
        elif key == "name":
            iteration.admit(value == "result", "Unexpected module binding event")
        elif key == "reason":
            iteration.admit(value in FAILURES, "Unsupported worker failure")
            term.append(FAILURES[value])
        elif key == "never_started":
            iteration.admit(type(value) is list, "Use the ordered unstarted task indices")
            term.append("[" + ", ".join(natural(index) for index in value) + "]")
        else:
            term.append(natural(value))
    return " ".join(term)


def natural(value):
    iteration.admit(type(value) is int and value >= 0, "Expected a nonnegative proof count")
    return str(value)


def outcome_term(e, rows):
    if e["status"] == "SUCCESS":
        iteration.admit(e["code"] is None and e["failure_span"] is None, "Unexpected worker success diagnostic")
        result = f".success ({result_term(e['value'], rows)})"
    else:
        code, span = e["code"], e["failure_span"]
        status = "RESOURCE_LIMIT" if code == "RESOURCE_LIMIT" else "FAILED"
        iteration.admit(code in FAILURES and e["status"] == status and e["value"] is None and span is not None,
                        "Invalid worker diagnostic")
        result = f".failure ⟨{FAILURES[code]}, {native._lean_span(span)}⟩"
    events = ", ".join(map(event_term, e["trace"]))
    return f"⟨{result}, {natural(e['steps'])}, [{events}]⟩"


def render(e, original_source, original_inputs=None, original_request=None):
    src, ir = e["native_source"], e["native_typed_ir"]
    recorded_source = e["source_bytes"].encode("ascii")
    raw = recorded_source if original_source is None else original_source
    recorded_request = e["input_request_bytes"].encode("ascii")
    # Diagnostic rendering can use retained originals. The proof path supplies independent bytes or values.
    if original_inputs is None and original_request is None:
        independent = recorded_request
    else:
        _, independent = request_packet(original_inputs, original_request)
    names = [r["args"][0] for r in src if r["op"] == "inputRational"]
    iteration.admit(set(e["inputs"]) == set(names), "Expected exactly the declared proof inputs")
    request = ", ".join(f"({iteration.string_term(name)}, {native._lean_rational(e['inputs'][name]['value'])})"
                        for name in names)
    rows = [f"⟨⟨{iteration.instr_term(r)}, {native._lean_span(r['span'])}⟩, {iteration.ty_term(r['type'])}⟩"
            for r in ir]
    source_check = "original = recordedSource ∧ layoutValid original ir = true"
    input_check = "originalRequest = recordedRequest ∧ inputNames ir = some names ∧ decodeRequestBytes limits names originalRequest = some request"
    translated = "sourceProgram original syntaxRows marks = some ir"
    source_run = "replayDetailed limits original syntaxRows marks originalRequest"
    ir_run = "executeDetailed limits ir request"
    return f'''import {REQUESTS}
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
namespace {native.INPUT_NAMESPACE}
open SciCert.Language.V1.CompilerNative (Limits)
open SciCert.Language.V1.CompilerIteration
open SciCert.Language.Compilation.BoundedIterationRequests

def original : List UInt8 := {byte_source(raw)}
def recordedSource : List UInt8 := {byte_source(recorded_source)}
def originalRequest : List UInt8 := {byte_source(independent)}
def recordedRequest : List UInt8 := {byte_source(recorded_request)}
def syntaxRows : List Instr := [{", ".join(map(iteration.instr_term, src))}]
def ir : List Row := [{", ".join(rows)}]
def marks := ir.map (fun row => (row.site, row.ty))
def limits : Limits := {native._lean_limits(e["limits"])}
def names : List String := [{", ".join(map(iteration.string_term, names))}]
def request : InputRequest := [{request}]
def expected : Execution := {outcome_term(e["execution"], ir)}

theorem source_bytes : {source_check} := {kernel_decision(source_check, "WORKER_SOURCE_BYTES")}
theorem typed_translation : {translated} := {kernel_decision(translated, "WORKER_TYPED_TRANSLATION")}
theorem input_request : {input_check} := {kernel_decision(input_check, "WORKER_INPUT_REQUEST")}
theorem ir_replay : {ir_run} = some expected := {kernel_decision(ir_run + " = some expected", "WORKER_IR_REPLAY")}
theorem source_replay : {source_run} = some expected :=
  {kernel_decision(source_run + " = some expected", "WORKER_SOURCE_REPLAY")}
theorem meaning_preservation : {source_run} = {ir_run} := source_replay.trans ir_replay.symm
theorem step_budget : expected.steps ≤ 4096 := executeDetailed_steps_bounded limits ir request ir_replay
{chr(10).join("#print axioms " + name for name in INPUTS)}
end {native.INPUT_NAMESPACE}
'''


def prove(source, evidence, installation, path, budget, original_inputs=None, original_request=None):
    if original_inputs is None and original_request is None:
        original_inputs = {}
    return native.check_owned_source(
        installation, MODULES, METHODS, INPUTS, render(evidence, source, original_inputs, original_request),
        path, budget, helpers=[*native._helpers(), Path(__file__), Path(iteration.__file__),
                               Path(__file__).with_name("compiler_record_inputs.py"),
                               Path(__file__).with_name("compiler_inputs.py"),
                               Path(__file__).parents[2] / "core" / "lean_source.py"],
    )
