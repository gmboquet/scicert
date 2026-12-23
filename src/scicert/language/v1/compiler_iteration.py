"""Source-bound certificates for closed functions with bounded scalar loops."""
from dataclasses import asdict
from pathlib import Path
import json
import re

from . import compiler_native as native
from .ast import export
from .compiler import run_compiled
from .parser import parse

PROFILE = "canonical-closed-bounded-iteration/1"
MODULE = "SciCert.Language.V1.CompilerIteration"
INPUTS = [native.INPUT_NAMESPACE + "." + name for name in (
    "source_bytes", "typed_translation", "source_replay", "ir_replay", "meaning_preservation",
)]
LENGTH = {"name": "Quantity", "arguments": [[1, 0, 0, 0, 0, 0, 0]]}
INTEGER = {"name": "Integer", "arguments": []}
RATIONAL = {"name": "Rational", "arguments": []}
BINARY = {"+": "add", "-": "sub", "*": "mul", "/": "div", "<": "lt"}


def admit(condition, message):
    if not condition:
        raise native._native_error("NATIVE_UNSUPPORTED_MODULE", message)


def requested(compiled):
    roots = compiled["typed_ir"]
    return (len(roots) == 2 and roots[0]["kind"] == "function" and roots[1]["kind"] == "let"
            and any(s["kind"] in {"for", "while"} for s in roots[0]["fields"]["body"]))


def expr_type(t, records=None):
    if t == LENGTH:
        return "length"
    for name, result in (("Integer", "integer"), ("Bool", "boolean")):
        if t == {"name": name, "arguments": []}:
            return result
    if records is not None:
        if t == RATIONAL:
            return "rational"
        if t["name"] in records:
            return ["record", t["name"]]
    if t["name"] == "Array":
        element, size = t["arguments"]
        if records is not None and size is None:
            if element == INTEGER:
                return "integerArray"
            if element["name"] in records:
                return ["recordArray", element["name"]]
        admit(element == LENGTH, "Use length arrays or an admitted bounded range or record collection")
        if size is None:
            return ["array", None]
        if type(size) is list and len(size) == 1 and type(size[0]) is int:
            return ["array", size[0]]
    admit(False, "Use integers, scalar lengths and one-dimensional arrays of lengths")


def annotation(node, name):
    return node is not None and node["fields"] == {"name": name, "args": []}


def positional_call(node):
    admit(node["kind"] == "call", "Use a direct positional call")
    fields = node["fields"]
    admit(fields["callee"]["kind"] == "name"
          and all(a["fields"]["name"] is None for a in fields["arguments"]),
          "Use a direct positional call")
    return fields["callee"]["fields"]["name"], [a["fields"]["value"] for a in fields["arguments"]]


def collection_parts(node, worker, records):
    f = node["fields"]
    body = f["body"]
    result = f["result"]["fields"]
    args = result["args"]
    admit(not f["parameters"] and result["name"] == "Array" and len(args) == 1
          and any(annotation(args[0], name) for name in records),
          "The collector must return an array of its worker's records")
    admit(len(body) == 2 and [s["kind"] for s in body] == ["parallel", "return"],
          "Use one ordered parallel collection followed by its return")
    parallel, returned = body
    loop = parallel["fields"]
    collected, index = loop["collect"], loop["name"]
    admit(collected is not None and returned["fields"]["value"]["kind"] == "name"
          and returned["fields"]["value"]["fields"]["name"] == collected,
          "Return the declared ordered collection")
    target, bounds = positional_call(loop["iterable"])
    admit(target == "range" and len(bounds) == 1 and bounds[0]["kind"] == "number"
          and re.fullmatch(r"0|[1-9][0-9]{0,31}", bounds[0]["fields"]["text"]),
          "Use one nonnegative integer literal for the collection count")
    count = bounds[0]["fields"]["text"]
    admit(int(count) <= 4096, "The collection permits at most 4096 tasks")
    emit = loop["body"]
    admit(len(emit) == 1 and emit[0]["kind"] == "emit", "Use one worker call per collection task")
    call = emit[0]["fields"]["value"]
    target, args = positional_call(call)
    admit(target == worker and len(args) == 1 and args[0]["kind"] == "name"
          and args[0]["fields"]["name"] == index, "Call the declared worker with the task index")
    return parallel, call, f["name"], index, collected, count, result["args"][0]["fields"]["name"]


def project(source, roots, module, version, *, typed, detailed=False, original_spans=None):
    """Read the syntax tree or the compiler's saved IR into postorder rows."""
    rows = []
    records = {r["fields"]["name"] for r in roots if r["kind"] == "record"}
    functions = [r for r in roots if r["kind"] == "function"]
    admit(len(functions) == 1 or (detailed and len(functions) == 2), "Use one worker with an optional collector")
    worker, entry = functions[0]["fields"]["name"], functions[-1]["fields"]["name"]

    def add_row(op, args, children, site, typ="stmt"):
        if not 0 <= site[0] <= site[1] <= len(source):
            raise native._native_error("NATIVE_SOURCE_MAP", "Projected row is outside the original source bytes")
        if original_spans is not None:
            original_spans.append(site)
        row = {"op": op, "args": args, "children": children}
        if typed:
            row.update(span=site, type=typ)
        rows.append(row)
        admit(len(rows) <= 128, "The loop profile permits at most 128 syntax nodes")
        return len(rows) - 1

    def visit(node):
        k, f = node["kind"], node["fields"]
        site = native._span(node)
        children, args = [], []
        if k == "input" and detailed:
            admit(annotation(f["type"], "Rational"), "Use declared rational inputs")
            k, args = "inputRational", [f["name"]]
        elif k == "record" and detailed:
            admit(not f["generics"] and f["members"] and all(
                annotation(member["fields"]["type"], "Rational") for member in f["members"]
            ), "Use concrete record schemas with rational fields")
            k, args = "recordDecl", [f["name"], [member["fields"]["name"] for member in f["members"]]]
        elif k == "function":
            params = f["parameters"]
            admit(not f["generics"] and f["limit"] is None and f["effects"] == ["pure"]
                  and len(params) <= 1, "Use one monomorphic pure function")
            if detailed and len(functions) == 2 and node is functions[-1]:
                parallel, call, name, index, collected, count, schema = collection_parts(node, worker, records)
                result_ty = expr_type(call["type"], records) if typed else "stmt"
                emitted = add_row("emitCall", [worker, index], [], native._span(call), result_ty)
                tasks = add_row("parallelCollect", [index, collected, count], [emitted], native._span(parallel))
                return add_row("collectFn", [name, collected, schema], [tasks], site)
            param = None
            integer_parameter = False
            if params:
                field = params[0]["fields"]
                t = field["type"]["fields"]
                integer_parameter = detailed and annotation(field["type"], "Integer")
                admit(integer_parameter or (t["name"] == "Array" and len(t["args"]) == 1
                      and t["args"][0]["fields"] == {"name": "Quantity", "args": ["m"]}),
                      "Use an optional integer or length-array worker parameter" if detailed
                      else "The optional parameter must be an array of lengths")
                param = field["name"]
            result = f["result"]["fields"]
            if result == {"name": "Integer", "args": []}:
                result = "integer"
            elif result == {"name": "Quantity", "args": ["m"]}:
                result = "length"
            elif detailed and result == {"name": "Rational", "args": []}:
                result = "rational"
            elif detailed and result["name"] in records and result["args"] == []:
                result = ["record", result["name"]]
            else:
                admit(False, "Return an integer or a length in metres")
            k = "fnInteger" if integer_parameter else "fn"
            args, children = [f["name"], param, result], f["body"]
        elif k == "let" and node is roots[-1]:
            admit(f["name"] == "result" and f["type"] is None
                  and f["value"]["kind"] == "call", "End with a direct call bound to result")
            k, children = "binding", [f["value"]]
        elif k == "let" and detailed:
            admit(f["type"] is None, "Use inferred local immutable bindings")
            k, args, children = "letDecl", [f["name"]], [f["value"]]
        elif k == "call":
            name, children = positional_call(node)
            if node is roots[-1]["fields"]["value"]:
                admit(name == entry and len(children) <= 1, "Use a direct call to the declared entry")
                args = [name]
            elif detailed and name == "range":
                admit(len(children) == 1, "Use one integer range bound")
                k = "range"
            elif detailed and name in records:
                k, args = "construct", [name]
            else:
                admit(False, "Use a direct positional call to the declared function")
        elif k == "array":
            children = f["items"]
        elif k in {"number", "quantity"}:
            literal = f["text"]
            admit(re.fullmatch(r"(?:0|[1-9][0-9]{0,31})(?:\.[0-9]{1,32})?", literal)
                  and (detailed or k == "quantity" or "." not in literal), "Use bounded nonnegative decimal literals")
            args = [literal]
            if k == "quantity":
                admit(f["unit"] in {"m", "cm", "mm"}, "Use m, cm or mm")
                args.append(f["unit"])
            k = ("decimal" if "." in literal else "num") if k == "number" else "qty"
        elif k == "name":
            k, args = "ref", [f["name"]]
        elif k == "binary":
            admit(f["op"] in (BINARY if detailed else {"+", "<"}), "Use admitted loop arithmetic")
            k = BINARY[f["op"]]
            # Parentheses around a child are distinct from parentheses around this node.
            args = [site[0] < f["left"]["span"]["start"]]
            children = [f["left"], f["right"]]
        elif k == "unary" and detailed:
            admit(f["op"] == "-", "Use numeric negation")
            k, args, children = "neg", [source[site[0]:site[0]+1] == b"("], [f["operand"]]
        elif k in {"var", "assign"}:
            if k == "var" and detailed and annotation(f["type"], "Rational"):
                k = "varRational"
            else:
                admit(f.get("type") is None, "Use an inferred local variable type")
                k = "varDecl" if k == "var" else "assign"
            args, children = [f["name"]], [f["value"]]
        elif k == "return":
            k, children = "ret", [f["value"]]
        elif k == "for":
            k, args, children = "forLoop", [f["name"]], [f["iterable"], *f["body"]]
        elif k == "while":
            k, children = "whileLoop", [f["condition"], f["limit"], *f["body"]]
        elif k in {"break", "continue"}:
            k = "stopLoop" if k == "break" else "nextLoop"
        else:
            admit(False, f"Unsupported bounded iteration construct {k!r}")
        indices = [visit(child) for child in children]
        typ = expr_type(node["type"], records if detailed else None) if typed and "type" in node else "stmt"
        return add_row(k, args, indices, site, typ)

    children = [visit(root) for root in roots]
    add_row("program", [module, version], children, [0, len(source)])
    return rows


def spelling(rows):
    """Fail early on noncanonical source. The kernel repeats this check."""
    texts = []
    for r in rows:
        k, a = r["op"], r["args"]
        c = [texts[i] for i in r["children"]]
        if k == "program":
            text = f'language "1.0"; module {a[0]} version "{a[1]}";\n' + "\n".join(c)
        elif k == "fn":
            param = "" if a[1] is None else a[1] + ': Array<Quantity<"m">>'
            typ = "Integer" if a[2] == "integer" else 'Quantity<"m">'
            text = f"fn {a[0]}({param}) -> {typ} {{ " + " ".join(c) + " }"
        elif k == "forLoop":
            text = f"for {a[0]} in {c[0]} {{ " + " ".join(c[1:]) + " }"
        elif k == "whileLoop":
            text = f"while ({c[0]}) limit {c[1]} {{ " + " ".join(c[2:]) + " }"
        elif k in {"add", "lt"}:
            text = ("+" if k == "add" else "<").join(c)
            if a[0]:
                text = "(" + text + ")"
        elif k == "array":
            text = "[" + ", ".join(c) + "]"
        elif k == "call":
            text = a[0] + "(" + ", ".join(c) + ")"
        elif k in {"ref", "num"}:
            text = a[0]
        elif k == "qty":
            text = f"{a[0]}[{a[1]}]"
        elif k == "varDecl":
            text = f"var {a[0]} = {c[0]};"
        elif k == "assign":
            text = f"{a[0]} := {c[0]};"
        elif k == "binding":
            text = f"let result = {c[0]};"
        elif k == "ret":
            text = f"return {c[0]};"
        else:
            text = {"stopLoop": "break;", "nextLoop": "continue;"}[k]
        texts.append(text)
    return texts[-1].encode("ascii")


def execution(receipt, rows):
    diag = receipt["diagnostic"]
    admit((receipt["outcome"] == "SUCCESS" and diag is None) or
          (receipt["outcome"] == "RESOURCE_LIMIT" and diag["code"] == "RESOURCE_LIMIT"
           and diag["message"] == "while iteration limit exhausted"), "Unsupported loop outcome")
    sites = {(r["op"], r["span"][0]): r["span"] for r in rows}
    ops = {"call": ["call"], "return": ["call"], "call_failed": ["call"], "binding": ["binding"],
           "iteration": ["forLoop", "whileLoop"], "break": ["stopLoop"], "continue": ["nextLoop"]}
    trace = []
    for event in receipt["trace"]:
        kind = event["event"]
        spans = [sites[op, event["source_start"]] for op in ops.get(kind, []) if (op, event["source_start"]) in sites]
        admit(len(spans) == 1, "Unknown loop event site")
        trace.append({"event": kind, "span": spans[0],
                      **{k: event[k] for k in ("iteration", "function", "reason", "name") if k in event}})
    return {"status": receipt["outcome"], "code": diag["code"] if diag else None,
            "failure_span": [diag["span"]["start"], diag["span"]["end"]] if diag else None,
            "value": receipt["value"], "steps": receipt["steps"], "trace": trace}


def prepare(source, compiled, limits):
    execution_limits = native._limits(limits)
    admit(execution_limits == native.Limits(), "Use the standard execution limits for bounded iteration")
    admit(source.isascii(), "The loop profile requires canonical ASCII source")
    parsed = export(parse(source))
    original_spans = []
    syntax = project(source, parsed["declarations"], parsed["name"], parsed["version"], typed=False,
                     original_spans=original_spans)
    if spelling(syntax) != source:
        raise native._native_error("NATIVE_NONCANONICAL_SOURCE", "Use canonical bounded iteration spelling")
    ir = project(source, compiled["typed_ir"], compiled["module"], compiled["version"], typed=True)
    if ([row["span"] for row in ir] != original_spans or
            [{key: row[key] for key in ("op", "args", "children")} for row in ir] != syntax):
        raise native._native_error("NATIVE_SOURCE_MAP", "Projected typed rows differ from the original source map")
    receipt = native.run_source(source, limits=execution_limits)
    admit(receipt == run_compiled(source, compiled, limits=execution_limits),
          "The source and saved IR execution receipts must agree")
    admit(receipt["steps"] <= 4096, "The bounded iteration proof permits at most 4096 execution steps")
    return {"format": native.EVIDENCE_FORMAT, "profile": PROFILE, "compilation": compiled,
            "source_sha256": compiled["source_sha256"], "module_lock_sha256": native.digest(compiled["lock"]),
            "typed_ir_sha256": native.digest(compiled["typed_ir"]),
            "execution_plan_sha256": native.digest(compiled["execution_plan"]),
            "compilation_identity": compiled["identity"], "source_map": "original-module-and-utf8-byte-spans/1",
            "native_source": syntax, "native_typed_ir": ir, "limits": asdict(execution_limits),
            "execution": execution(receipt, ir)}


def ty_term(t):
    if isinstance(t, list):
        if t[0] in {"record", "recordArray"}:
            return f".{t[0]} {string_term(t[1])}"
        size = t[1]
        return ".array " + ("none" if size is None else f"(some {size:d})")
    admit(t in {"boolean", "integer", "rational", "length", "stmt", "integerArray"}, "Unknown worker proof type")
    return "." + t


def string_term(s):
    admit(isinstance(s, str) and re.fullmatch(r"[A-Za-z0-9_.-]+", s), "Invalid loop proof token")
    return json.dumps(s)


def instr_term(row):
    k, args = row["op"], row["args"]
    if k in {"fn", "fnInteger"}:
        name, param, typ = args
        if k == "fnInteger":
            p = string_term(param)
        else:
            p = "none" if param is None else "(some " + string_term(param) + ")"
        result = ty_term(typ)
        if isinstance(typ, list):
            result = f"({result})"
        op = f".{k} {string_term(name)} {p} {result}"
    elif k in {"add", "sub", "mul", "div", "lt", "neg"}:
        op = "." + k + (" true" if args[0] else " false")
    elif k == "recordDecl":
        name, labels = args
        op = f".recordDecl {string_term(name)} [{', '.join(map(string_term, labels))}]"
    else:
        admit(k in {"program", "binding", "call", "array", "num", "qty", "ref", "varDecl", "assign", "ret",
                    "forLoop", "whileLoop", "stopLoop", "nextLoop", "inputRational", "construct",
                    "letDecl", "varRational", "decimal", "range", "emitCall", "parallelCollect", "collectFn"},
              "Unknown loop proof instruction")
        op = " ".join(["." + k, *map(string_term, args)])
    return f"⟨{op}, [{', '.join(format(i,'d') for i in row['children'])}]⟩"


def outcome_term(e):
    events = []
    for event in e["trace"]:
        k = event["event"]
        op = {"call": "call", "return": "returned", "call_failed": "failed", "iteration": "iteration",
              "binding": "binding", "continue": "nextLoop", "break": "stopLoop"}[k]
        term = f".{op} {native._lean_span(event['span'])}"
        if k == "iteration":
            term += f" {event['iteration']:d}"
        elif k in {"call", "return", "call_failed"}:
            term += " " + string_term(event["function"])
        if k == "binding":
            admit(event["name"] == "result", "Unknown binding event")
        if k == "call_failed":
            admit(event["reason"] == "RESOURCE_LIMIT", "Unknown call failure")
        events.append(term)
    span = e["failure_span"]
    failed = span is not None
    admit((e["status"], e["code"], e["value"] is None) ==
          (("RESOURCE_LIMIT", "RESOURCE_LIMIT", True) if failed else ("SUCCESS", None, False)),
          "The loop outcome must agree with its value and diagnostic")
    failure = "some " + native._lean_span(span) if failed else "none"
    return f"⟨{native._lean_value(e['value'])}, {failure}, {e['steps']:d}, [{', '.join(events)}]⟩"


def render(e, original_source):
    src, ir = e["native_source"], e["native_typed_ir"]
    raw = spelling(src) if original_source is None else original_source
    rows = [f"⟨⟨{instr_term(r)}, {native._lean_span(r['span'])}⟩, {ty_term(r['type'])}⟩" for r in ir]
    return f'''import {MODULE}
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace {native.INPUT_NAMESPACE}
open SciCert.Language.V1.CompilerNative SciCert.Language.V1.CompilerIteration

def original : List UInt8 := {list(raw)}
def syntaxRows : List Instr := [{", ".join(map(instr_term, src))}]
def ir : List Row := [{", ".join(rows)}]
def marks := ir.map (fun r => (r.site,r.ty))
def limits : Limits := {native._lean_limits(e["limits"])}
def expected : CompilerIteration.Outcome := {outcome_term(e["execution"])}

theorem source_bytes : layoutValid original ir = true := by decide +kernel
theorem typed_translation : sourceProgram original syntaxRows marks = some ir := by decide +kernel
theorem ir_replay : execute limits ir = some expected := by decide +kernel
theorem meaning_preservation : (sourceProgram original syntaxRows marks >>= execute limits) = execute limits ir :=
  CompilerIteration.translation_preserves _ _ _ _ _ typed_translation
theorem source_replay : (sourceProgram original syntaxRows marks >>= execute limits) = some expected :=
  meaning_preservation.trans ir_replay
{chr(10).join("#print axioms " + n for n in INPUTS)}
end {native.INPUT_NAMESPACE}
'''


def prove(source, evidence, installation, path, budget):
    return native.check_owned_source(installation, [native.MODULE, MODULE], [MODULE + ".translation_preserves"],
                                     INPUTS, render(evidence, source), path, budget,
                                     helpers=[*native._helpers(), Path(__file__)])
