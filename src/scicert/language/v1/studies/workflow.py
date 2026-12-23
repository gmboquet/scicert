"""Run a public scientific workflow from declarations and a terminal study block."""
from scicert.core.codec import raw_digest
from ..ast import LanguageError, Span
from ..physical_source import _record, _text
from . import encoded
from .balance import require, wire
from .originals import resolve
from .portable import COUNT_LIMIT, TOTAL_LIMIT

PROFILE = "scientific-workflow/v1"
# The integrated application build supplies a read-only formatter here.
_application_detail = None


def literal(node, bindings=None):
    """Encode exact request documents. No expression evaluation or external commands."""
    if node.kind == "record_value":
        return {k: literal(v, bindings) for k, v in _record(node).items()}
    if node.kind == "array":
        return [literal(v, bindings) for v in node["items"]]
    if node.kind in {"string", "bool"}:
        return node["value"]
    if node.kind == "name" and bindings and node["name"] in bindings:
        return bindings[node["name"]]["sha256"]
    if node.kind == "name" and node["name"] == "null":
        return None
    if node.kind == "number" and node["text"].isdecimal():
        return int(node["text"])
    if node.kind == "binary" and node["op"] == "/":
        from fractions import Fraction
        a, b = literal(node["left"]), literal(node["right"])
        require(type(a) is type(b) is int and b > 0, "Expected an integer over a positive integer", node)
        return wire(Fraction(a, b))
    if node.kind == "unary" and node["op"] == "-":
        value = literal(node["operand"])
        require(type(value) is int, "Expected an integer after minus", node)
        return -value
    raise LanguageError("STUDY_LITERAL", "Use records, arrays, strings, integers or exact fractions", node.span)


def _files(props, key, asset):
    if key not in props:
        return []
    array = props[key]
    require(array.kind == "array" and len(array["items"]) <= 64, "Expected a list of files", array)
    return [asset(_text(item), item) for item in array["items"]]


def _diagnostic(record, study, references):
    for name in ("author", "admit", "compile", "execute", "verify", "replay"):
        fault = record["layers"][name].get("diagnostic")
        if not fault:
            continue
        span = fault.get("span")
        where = references.location(Span(**span)) if span and span.get("end", 0) else study.span
        message = fault["message"]
        if fault["code"] == "W52_DEMO_SOURCE_ATTACHMENT":
            message = "Check the original measurements and metadata against the source manifest"
        raise LanguageError(fault["code"], f"{name}: {message}", where)
    raise LanguageError("STUDY_WORKFLOW", "The workflow could not establish an execution and replay", study.span)


def evaluate(module, study, asset, proof_backend=None):
    from ..api import run_workflow
    from ..cli import workflow_exit
    from ..compiler import decode_value

    require(study is module.declarations[-1], "Put the workflow study after the scientific declarations", study)
    members = study["members"]
    require(all(m.kind == "property" for m in members), "Expected named workflow fields", study)
    props = {m["name"]: m["value"] for m in members}
    keys = {"assurance", "use", "binding", "request", "requests", "attachments", "dependencies", "inputs"}
    require(len(props) == len(members) and {"use", "assurance"} <= props.keys() <= keys,
            "Specify use and assurance, with optional binding, request or requests, attachments, dependencies and inputs", study)
    require(("request" in props) != ("requests" in props),
            "Give one certificate request or named scientific requests", study)
    use = _text(props["use"])
    require(bool(use.strip()), "Describe the intended use", props["use"])
    # With no local originals this is the unchanged source prefix. Otherwise
    # keep both digest identities and the source locations for diagnostics.
    references, raw = resolve(module, study, asset)
    request = requests = inputs = None
    if "request" in props:
        request = encoded(literal(props["request"], references.bindings))
    else:
        requests = {k: encoded(literal(v, references.bindings)) for k, v in _record(props["requests"]).items()}
        require(requests, "Name at least one verification target", props["requests"])
    if "inputs" in props:
        inputs = {k: decode_value(literal(v)) for k, v in _record(props["inputs"]).items()}
    originals = _files(props, "attachments", asset)
    by_digest = {raw_digest(v): v for v in originals}
    require(len(by_digest) == len(originals), "Duplicate original evidence", props.get("attachments", study))
    require(not by_digest.keys() & references.bodies.keys(),
            "A bound original cannot also be listed as an attachment", props.get("attachments", study))
    by_digest.update(references.bodies)
    dependencies = _files(props, "dependencies", asset)
    require(len(by_digest) + len(dependencies) <= COUNT_LIMIT
            and sum(map(len, by_digest.values())) + sum(map(len, dependencies)) <= TOTAL_LIMIT,
            "Study originals exceed the total evidence budget", study)
    result = run_workflow(raw, dependencies=dependencies, inputs=inputs, proof_backend=proof_backend,
                          binding=_text(props["binding"]) if "binding" in props else None,
                          request=request, requests=requests, attachments=by_digest)
    from ..research_record import note_result
    note_result(result, "nested-workflow")
    rc = workflow_exit(result)
    if rc == 2 or result["status"] == "EXECUTION_FAILED":
        _diagnostic(result, study, references)
    require(result["profile"] != "exact-computation/1",
            "A scientific workflow must include claims or validation", study)
    # A failed replay must never authorize a decision, even if a prior stage refuted the model.
    if result["layers"]["replay"]["status"] != "REPLAYED":
        _diagnostic(result, study, references)
    review = dict(profile=PROFILE, use=use, status={0: "SUPPORTED", 1: "REFUTED", 3: "INCONCLUSIVE"}[rc],
                  workflow=result, verified_source_sha256=raw_digest(raw),
                  request_origin="declared_in_study", independent_request_established=False)
    if references.bindings:
        review.update(original_bindings=references.bindings, authored_prefix_sha256=raw_digest(references.source))
    return review


def describe(result, name, fmt):
    workflow = result["workflow"]
    lines = [result["use"]]
    for binding, original in result.get("original_bindings", {}).items():
        target = original.get("path", original.get("function"))
        lines.append(f'  {name}:{original["line"]}  {binding} from {target}  {original["sha256"]}')
    for key in ("author", "admit", "compile", "execute", "verify", "replay"):
        stage = workflow["layers"][key]
        lines.append(f'  {key}  {stage["status"]}  {stage["verdict"]}')
    verified = workflow["evidence"].get("verification") or {}
    for key, row in verified.get("results", {}).items():
        location = result["source_lines"].get(key, 1)
        lines.append(f'  {row.get("status", "CHECKED")}  {name}:{location}  {key}')
        if _application_detail is not None:
            lines.extend(_application_detail(row, fmt))
    lines.append("  Requirements come from this study. Independent adoption and field qualification remain open.")
    return lines
