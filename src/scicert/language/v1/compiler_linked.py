"""Native linking of original, externally locked immutable SciCert modules."""
from dataclasses import asdict
from pathlib import Path
import re

from . import compiler_native as native
from .modules import _artifact_document, has_selective_imports, source_digest, validate_lock
from .parser import parse

PROFILE = "canonical-locked-pure-module-bindings/1"
MODULE = "SciCert.Language.V1.CompilerLinked"
METHODS = [MODULE + "." + name for name in ("namespace_guard_rejection", "rename_preserves", "scoped_lookup", "lower_preserves", "graph_preserves")]
INPUTS = [native.INPUT_NAMESPACE + "." + name for name in (
    "original_files", "selected_imports", "selected_exports", "typed_ir_translation", "source_replay",
    "ir_replay", "meaning_preservation", "conclusion")]


def _require(condition, code, message):
    if not condition:
        raise native._native_error(code, message)


def _source_names(term, typed, raw):
    if term["k"] == "name":
        start, end = typed["s"]
        token = raw[start:end]
        _require(re.fullmatch(rb"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*", token),
                 "NATIVE_LINK_REFERENCE", "Expected a lexical name or an original qualified module reference")
        term["v"] = token.decode("ascii")
        return
    for key in ("a", "l", "r", "c", "t", "o"):
        if isinstance(term.get(key), dict):
            _source_names(term[key], typed[key], raw)


def _file_prefix(file):
    prefix = native._encode_module({"k": "lets", "declarations": []}, file["name"], file["version"])
    for edge in file["edges"]:
        alias = f' as {edge["alias"]}' if edge["alias"] is not None else ""
        prefix += f'import {edge["name"]} version "{edge["version"]}"{alias};\n'.encode("ascii")
    return prefix


def prepare(source, dependencies, module_lock, compilation, limits, inputs=None, input_request=None):
    _require(type(module_lock) is bytes and module_lock, "NATIVE_MODULE_LOCK_REQUIRED",
             "Supply the independently selected original module lock for every imported compilation")
    _require(type(source) is bytes and all(type(b) is bytes for b in dependencies), "NATIVE_LINK_SOURCE",
             "The root and all dependencies must be original source bytes")
    _require(all(len(raw) <= native.MAX_SOURCE_BYTES and raw.isascii() for raw in (source, *dependencies)),
             "NATIVE_LINK_SOURCE", "Each module must satisfy the closed native source byte limits")
    lock = validate_lock(source, module_lock, dependencies)
    _require(not any("package_interface_sha256" in edge for row in lock["modules"] for edge in row["imports"]),
             "NATIVE_UNSUPPORTED_MODULE", "The native pure-module profile requires source-backed imports")
    # The Lean input for the adopted tables comes from the independent file.
    # validate_lock above checks every remaining lock field against the sources.
    adopted = _artifact_document(module_lock)
    compiled = (native.compile_source(source, dependencies) if compilation is None
                else native.validate_compilation(source, compilation, dependencies))
    _require("questions" not in compiled, "NATIVE_UNSUPPORTED_MODULE",
             "Linked execution cannot certify question obligations")
    _require("typed_ir_types" not in compiled, "NATIVE_UNSUPPORTED_MODULE",
             "The native linked profile does not yet admit indexed expression types")
    from . import compiler_records, compiler_record_module_execution
    if compiler_records.requested(compiled):
        return compiler_record_module_execution.prepare(source, dependencies, module_lock, compiled,
                                                        limits, inputs, input_request)
    if has_selective_imports(lock):
        from . import compiler_modules
        _require(input_request is None,
                 "NATIVE_SELECTIVE_IMPORT_UNSUPPORTED",
                 "Selective linking requires canonical pure modules and exact value inputs")
        _require(compiled['inputs'] or not inputs, "NATIVE_INPUT_UNUSED", "The selected graph declares no inputs")
        return compiler_modules.prepare(source, dependencies, module_lock, compiled, limits, inputs)
    if input_request is not None:
        raise native._native_error('NATIVE_INPUT_BYTES_UNSUPPORTED','Original request bytes require concrete-record input declarations')
    if compiled['inputs']:
        from . import compiler_module_inputs
        return compiler_module_inputs.prepare(source,dependencies,module_lock,compiled,limits,inputs)
    if inputs:
        raise native._native_error('NATIVE_INPUT_UNUSED','The original module graph declares no inputs')
    from . import compiler_calls, compiler_pipeline, compiler_complex, compiler_arrays, compiler_functions, compiler_globals, compiler_modules
    if (compiler_calls.generic_requested(compiled)
            and not compiler_pipeline.requested(compiled)
            and compiler_calls.requested(compiled)):
        return compiler_calls.prepare(source, dependencies, module_lock, compiled, limits)
    if compiler_modules.requested(compiled):
        return compiler_modules.prepare(source,dependencies,module_lock,compiled,limits)
    if compiler_globals.requested(compiled):
        return compiler_globals.prepare(source,dependencies,module_lock,compiled,limits)
    if compiler_functions.requested(compiled):
        return compiler_functions.prepare(source,dependencies,module_lock,compiled,limits)
    if compiler_arrays.requested(compiled["typed_ir"]):
        return compiler_arrays.prepare(source,dependencies,module_lock,compiled,limits)
    if compiler_complex.requested(compiled["typed_ir"]):
        return compiler_complex.prepare(source,dependencies,module_lock,compiled,limits)
    if compiler_pipeline.requested(compiled):
        return compiler_pipeline.prepare(source, dependencies, module_lock, compiled, limits)
    if compiler_calls.requested(compiled):
        return compiler_calls.prepare(source, dependencies, module_lock, compiled, limits)
    asts = {(a.name, a.version): a for a in map(parse, (source, *dependencies))}
    _require(not compiled["inputs"] and 1 <= len(compiled["typed_ir"]) <= 32, "NATIVE_UNSUPPORTED_MODULE",
             "The native immutable binding profile requires at most 32 closed declarations")
    files, typed_rows, previous, counter = [], [], set(), [0]
    for row in lock["modules"]:
        ast = asts[row["name"], row["version"]]
        raw = ast.source
        file = {"name": ast.name, "version": ast.version, "source_sha256": ast.source_sha256,
                "source_utf8": raw.decode("ascii"), "edges": [], "declarations": []}
        for decl in ast.declarations:
            if decl.kind == "import":
                _require(not file["declarations"], "NATIVE_LINK_IMPORT_ORDER", "Imports must precede local declarations")
                target = asts[decl["name"], decl["version"]]
                file["edges"].append({"name": target.name, "version": target.version,
                                      "source_sha256": target.source_sha256, "alias": decl["alias"]})
                continue
            _require(decl.kind == "let", "NATIVE_UNSUPPORTED_MODULE", "Only immutable exports and local bindings have native linking semantics")
            index = len(typed_rows)
            ir, symbol = compiled["typed_ir"][index], lock["symbols"][index]
            fields = ir["fields"]
            linked = fields["name"]
            _require(ir["kind"] == "let" and symbol["source_sha256"] == ast.source_sha256
                     and symbol["original_name"] == decl["name"] and symbol["linked_name"] == linked
                     and linked not in previous, "NATIVE_LINK_SYMBOL", "The compiled binding must select the original export")
            natural = (decl["name"] if ast.source == source else
                       "__scl_import_" + ast.source_sha256[7:] + "_" + decl["name"])
            _require(linked == natural, "NATIVE_LINK_COLLISION",
                     "A generated export name collides with another original identifier")
            rhs, typed = native._expression(fields["value"], counter, previous)
            _source_names(rhs, typed, raw)
            source_row = {"name": decl["name"], "rhs": rhs}
            ir_row = {"name": linked, "s": native._span(ir), "rhs": typed}
            if fields["type"] is not None:
                annotation = native._annotation(fields["type"])
                source_row["annotation"] = annotation
                ir_row["annotation"] = {"syntax": annotation, "s": native._span(fields["type"]),
                                        "y": native._type(compiled["bindings"][linked])}
            previous.add(linked)
            file["declarations"].append(source_row)
            typed_rows.append(ir_row)
        _require(file["declarations"], "NATIVE_LINK_EMPTY", "Every admitted module must declare an immutable value")
        spellings = [b"let " + native._name_bytes(d["name"]) + native._annotation_bytes(d.get("annotation"))
                     + b" = " + native._encode_expression(d["rhs"]) + b";" for d in file["declarations"]]
        _require(raw == _file_prefix(file) + b"\n".join(spellings), "NATIVE_NONCANONICAL_SOURCE",
                 "Original module bytes differ from the canonical native spelling")
        files.append(file)
    _require(typed_rows[-1]["name"] == "result" and set(compiled["bindings"]) == previous,
             "NATIVE_UNSUPPORTED_MODULE", "The root must end with its own immutable result")
    execution_limits = native._limits(limits)
    receipt = native.run_source(source, dependencies=dependencies, limits=execution_limits)
    # Branch events carry a file-local start offset in the host trace. Refuse
    # an ambiguity rather than guess the source extent of an observed branch.
    if any(e["event"] == "branch" for e in receipt["trace"]):
        locations = {}
        for row in typed_rows:
            spans = {}
            native._collect_ir_spans(row["rhs"], spans)
            for start, value in spans.items():
                locations.setdefault(start, set()).add(tuple(value))
        _require(all(len(locations[e["source_start"]]) == 1 for e in receipt["trace"] if e["event"] == "branch"),
                 "NATIVE_LINK_TRACE", "The host branch trace does not uniquely determine a file-local span")
    return {
        "format": native.EVIDENCE_FORMAT, "profile": PROFILE, "source_sha256": compiled["source_sha256"],
        "module_lock_sha256": native.digest(lock), "adopted_lock_bytes_sha256": source_digest(module_lock),
        "typed_ir_sha256": native.digest(compiled["typed_ir"]),
        "execution_plan_sha256": native.digest(compiled["execution_plan"]), "compilation_identity": compiled["identity"],
        "source_map": "original-module-and-utf8-byte-spans/1", "compilation": compiled,
        "adopted_tables": {key: adopted[key] for key in ("root", "modules", "symbols")},
        "native_source": {"k": "module_graph", "files": files},
        "native_typed_ir": {"k": "lets", "declarations": typed_rows},
        "limits": asdict(execution_limits), "execution": native._outcome(
            receipt, typed_rows, origins={row["linked_name"]: row["source_sha256"] for row in adopted["symbols"]}),
    }


def _bytes(text):
    return str(list(text.encode("ascii")))


def _id(row):
    return f'⟨{_bytes(row["name"])}, {_bytes(row["version"])}, {_bytes(row["source_sha256"][7:])}⟩'


def _file(row):
    edges = []
    for edge in row["edges"]:
        alias = "none" if edge["alias"] is None else "some " + _bytes(edge["alias"])
        edges.append(f"⟨{_id(edge)}, {alias}⟩")
    ds = ", ".join(native._lean_declaration(d, typed=False) for d in row["declarations"])
    return f'⟨{_id(row)}, [{", ".join(edges)}], [{ds}]⟩'


def render(evidence, original_source):
    files = evidence["native_source"]["files"]
    lock = evidence["adopted_tables"]
    originals = [list(f["source_utf8"].encode("ascii")) for f in files]
    if original_source is not None:
        originals[-1] = list(original_source)
    declarations = evidence["native_typed_ir"]["declarations"]
    edges = ["[" + ", ".join(f'({_bytes(e["namespace"])}, {_id(e)})' for e in f["imports"]) + "]"
             for f in lock["modules"]]
    exports = []
    for symbol in lock["symbols"]:
        owner = _id({**symbol, "name": symbol["module"]})
        span = native._lean_span([symbol["span"]["start"], symbol["span"]["end"]])
        exports.append(f'⟨{owner}, {_bytes(symbol["original_name"])}, {_bytes(symbol["linked_name"])}, {span}⟩')
    return f"""import {MODULE}
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace {native.INPUT_NAMESPACE}
open SciCert.Language.V1.CompilerNative SciCert.Language.V1.CompilerLinked
def originals : List Bytes := {originals}
def adopted : List Id := [{', '.join(_id(f) for f in lock['modules'])}]
def adoptedEdges : List (List (Bytes × Id)) := [{', '.join(edges)}]
def adoptedExports : List Export := [{', '.join(exports)}]
def rootId : Id := {_id(lock['root'])}
def graph : List File := [{', '.join(_file(f) for f in files)}]
def typed : List IRDecl := [{', '.join(native._lean_declaration(d,typed=True) for d in declarations)}]
def rows := plan rootId graph
def limits : Limits := {native._lean_limits(evidence['limits'])}
def expected : Outcome := {native._lean_outcome(evidence['execution'])}
theorem original_files : graph.map File.bytes = originals := by decide +kernel
theorem selected_imports : graph.map File.id = adopted ∧ graph.map File.selections = adoptedEdges ∧
    rows.isSome := by decide +kernel
theorem selected_exports : rows.map (List.map Slot.exported) = some adoptedExports := by decide +kernel
theorem typed_ir_translation : rows.bind (lower []) = some typed := by decide +kernel
theorem source_replay : rows.map (fun rs => declOutcome (run limits [] rs)) = some expected := by decide +kernel
theorem ir_replay : declOutcome (evalIRDecls limits [] typed) = expected := by decide +kernel
theorem meaning_preservation : rows.map (fun rs => declOutcome (run limits [] rs)) =
    some (declOutcome (evalIRDecls limits [] typed)) := graph_preserves rootId graph limits typed typed_ir_translation
theorem conclusion : graph.map File.bytes = originals ∧ graph.map File.id = adopted ∧
    graph.map File.selections = adoptedEdges ∧ rows.map (List.map Slot.exported) = some adoptedExports ∧
    rows.bind (lower []) = some typed ∧ rows.map (fun rs => declOutcome (run limits [] rs)) =
      some (declOutcome (evalIRDecls limits [] typed)) :=
  ⟨original_files, selected_imports.1, selected_imports.2.1, selected_exports, typed_ir_translation, meaning_preservation⟩
{chr(10).join('#print axioms ' + n for n in INPUTS)}
end {native.INPUT_NAMESPACE}
"""


def prove(source, evidence, installation, proof_path, budget):
    has_points = any(native._uses_point(d["rhs"]) for f in evidence["native_source"]["files"]
                     for d in f["declarations"])
    modules = [*native.AFFINE_MODULES, MODULE] if has_points else [native.MODULE, MODULE]
    methods = [*native.METHOD_AUDITS, *METHODS, *(native.AFFINE_AUDITS if has_points else ())]
    report = native.check_owned_source(
        installation, modules, methods, INPUTS,
        render(evidence, source), proof_path, budget, helpers=[*native._helpers(), Path(__file__)],
    )
    native.require(report.get("accepted") and report.get("kernel_checked") and report.get("per_input_kernel_proof"),
                   "NATIVE_KERNEL_NOT_ESTABLISHED")
    return report
