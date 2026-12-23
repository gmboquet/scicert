"""Source-bound typed translation for closed direct calls and immutable local bodies."""
from dataclasses import asdict
from pathlib import Path

from . import compiler_native as native, compiler_linked as linked
from .modules import _artifact_document, resolve, validate_lock, source_digest
from .parser import parse
from .types import unit_info

PROFILE = "canonical-pure-direct-function-call/1"
MODULE = "SciCert.Language.V1.CompilerCalls"
METHODS = [MODULE + "." + n for n in ("typed_preserves","local_preserves","body_preserves")]
INPUTS = [native.INPUT_NAMESPACE + "." + name for name in (
    "original_files", "adopted_imports", "adopted_exports", "function_translation", "call_translation",
    "source_replay", "ir_replay", "meaning_preservation", "conclusion")]
require = linked._require


def requested(compiled):
    rows = compiled["typed_ir"]
    return bool(rows and rows[-1]["kind"] == "let" and rows[-1]["fields"]["value"]["kind"] == "call"
                and any(d["kind"] == "function" for d in rows))


def generic_requested(compiled):
    """Keep main's generic direct/pipeline specialization ahead of monomorphic graphs."""
    def visit(value):
        if isinstance(value, dict):
            return (value.get("kind") == "call" and
                    value.get("fields", {}).get("callee", {}).get("type", {}).get("name") == "GenericFunction"
                    ) or any(visit(child) for child in value.values())
        return isinstance(value, (list, tuple)) and any(visit(child) for child in value)
    return any(visit(row) for row in compiled["typed_ir"] if row["kind"] == "let")


def _signature(node):
    require(node["name"] == "Function" and len(node["arguments"]) == 4,
            "NATIVE_CALL_SIGNATURE", "Expected typed function IR")
    args, ret, effects, names = node["arguments"]
    require(effects == ["pure"] and len(names) == len(args), "NATIVE_CALL_EFFECT", "Only pure named signatures are admitted")
    return [[name, native._type(arg)] for name, arg in zip(names, args, strict=True)], native._type(ret)


def _generic_signature(node, scope, binder):
    """Admit the checked signature of an identity or two-parameter projection."""
    require(type(node) is dict and node.get("name") == "GenericFunction" and len(node.get("arguments", [])) == 2,
            "NATIVE_CALL_SIGNATURE", "Expected a generic typed function signature")
    signature, variables = node["arguments"]
    variable = {"name":"$TypeVariable", "arguments":[scope, binder]}
    require(variables == [variable] and type(signature) is dict and signature.get("name") == "Function"
            and len(signature.get("arguments", [])) == 4,
            "NATIVE_CALL_SIGNATURE", "Expected one scoped generic type parameter")
    args, ret, effects, names = signature["arguments"]
    require(1 <= len(args) <= 2 and args == [variable] * len(args) and ret == variable
            and effects == ["pure"] and len(names) == len(args),
            "NATIVE_CALL_SIGNATURE", "Only pure generic identity and two-parameter projection signatures are admitted")
    return names


def _annotation(node):
    return native._annotation(node)


def _variable_annotation(node, binder):
    require(node.get("kind") == "type" and node.get("fields") == {"name":binder, "args":[]},
            "NATIVE_CALL_TYPE", "Generic projection annotations must use their declared type parameter")
    return {"variable":binder}


def _expression(node, count, visible):
    return native._expression(node, count, visible)


def uses_affine(evidence):
    """Select the shared affine meaning audits from actual source/IR features."""
    def visit(value):
        if isinstance(value,dict):
            return (value.get('k')=='affine' or set(value)=={'unit','origin'}
                    or set(value)=={'AffinePoint'} or any(visit(v) for v in value.values()))
        if isinstance(value,(list,tuple)):
            return any(visit(v) for v in value)
        return False
    return visit(evidence['native_source']) or visit(evidence['native_typed_ir'])


def proof_requirements(evidence):
    modules=[native.MODULE,linked.MODULE,MODULE]
    methods=[*native.METHOD_AUDITS,*linked.METHODS,*METHODS]
    if uses_affine(evidence):
        modules=list(dict.fromkeys([*native.AFFINE_MODULES,*modules]))
        methods.extend(native.AFFINE_AUDITS)
    return modules,methods


def _function(node, name, signature, count, specialization=None):
    f = node["fields"]
    require(not f["limit"] and f["effects"] in ([],["pure"]) and
            f["body"] and f["body"][-1]["kind"] == "return" and all(d["kind"]=="let" for d in f["body"][:-1]),
            "NATIVE_UNSUPPORTED_MODULE", "Use a pure, nonrecursive function with immutable locals and one final return")
    if f["generics"]:
        require(len(f["generics"]) == 1 and len(f["body"]) == 1 and specialization == "Integer",
                "NATIVE_UNSUPPORTED_MODULE", "Only direct Integer identity and projection specializations are admitted")
        parameter=f["generics"][0]
        require(parameter["kind"] == "parameter" and parameter["fields"]["type"]["fields"] == {"name":"Type", "args":[]},
                "NATIVE_CALL_TYPE", "The generic projection parameter must have the Type bound")
        binder=parameter["fields"]["name"]
        native._name_bytes(binder)
        formals=_generic_signature(signature,f["name"],binder)
        require(len(f["parameters"]) == len(formals) and
                all(p["fields"]["name"] == formal for p,formal in zip(f["parameters"],formals,strict=True)),
                "NATIVE_CALL_SIGNATURE", "The generic parameter list must agree with the callable type")
        params=[]; actual=[]
        for p,formal in zip(f["parameters"],formals,strict=True):
            variable=_variable_annotation(p["fields"]["type"],binder)
            params.append({"name":formal,"ann":variable})
            actual.append({"name":formal,"ann":"Integer","s":native._span(p),
                           "ann_s":native._span(p["fields"]["type"]),"y":"Integer"})
        result=_variable_annotation(f["result"],binder)
        statement=f["body"][-1]; value=statement["fields"]["value"]
        require(value["kind"] == "name" and value["fields"].get("name") in formals
                and set(value["fields"]) == {"name"},
                "NATIVE_UNSUPPORTED_MODULE", "The generic body must directly return one declared parameter")
        selected=value["fields"]["name"]
        count[0]+=1
        require(count[0] <= native.MAX_EXPRESSION_NODES,"NATIVE_RESOURCE_LIMIT","native expression node limit exceeded")
        source={"name":name,"generic":binder,"params":params,
                "result":result,"locals":[],"ret":{"k":"name","v":selected}}
        ir={"name":f["name"],"s":native._span(node),"params":actual,
            "result":"Integer","result_s":native._span(f["result"]),"y":"Integer","locals":[],
            "ret":{"k":"name","s":native._span(value),"y":"Integer","v":selected},"ret_s":native._span(statement)}
        return source,ir
    sig, result = _signature(signature)
    params, actual = [], []
    for p,(formal,ty) in zip(f["parameters"],sig,strict=True):
        v=p["fields"]
        require(v["name"] == formal, "NATIVE_CALL_SIGNATURE", "The parameter list must agree with the callable type")
        a=_annotation(v["type"])
        params.append({"name":formal,"ann":a})
        actual.append({"name":formal,"ann":a,"s":native._span(p),"ann_s":native._span(v["type"]),"y":ty})
    source = {"name":name,"params":params,"result":_annotation(f["result"]),"locals":[]}
    ir = {"name":f["name"],"s":native._span(node),"params":actual,"result":source["result"],
          "result_s":native._span(f["result"]),"y":result,"locals":[]}
    visible={p["name"] for p in params}
    for d in f["body"][:-1]:
        df=d["fields"]; key=df["name"]
        require(key not in visible, "NATIVE_CALL_SCOPE", "Parameter and local names must be unique")
        expr, term=_expression(df["value"],count,visible)
        sr={"name":key,"rhs":expr}; tr={"name":key,"rhs":term,"s":native._span(d)}
        if df["type"] is not None:
            a=_annotation(df["type"]);sr["annotation"]=a
            if isinstance(a,dict) and 'origin' in a:
                from .affine import point_chart
                bound={'AffinePoint':[list(point_chart(a['unit'])[0]),a['origin']]}
            else:
                bound={"Quantity":list(unit_info(a["unit"])[0])} if isinstance(a,dict) else a
            tr["annotation"]={"syntax":a,"s":native._span(df["type"]),"y":bound}
        visible.add(key);source["locals"].append(sr);ir["locals"].append(tr)
    statement=f["body"][-1]
    source["ret"],ir["ret"]=_expression(statement["fields"]["value"],count,visible)
    ir["ret_s"]=native._span(statement)
    return source,ir


def _entry(node, raw, count, *, binding_name="result", previous=()):
    f=node["fields"]
    require(f["name"]==binding_name and f["type"] is None and f["value"]["kind"]=="call",
            "NATIVE_CALL_ENTRY", "The root must end with an unannotated direct result call")
    call=f["value"]; op=call["fields"]["callee"]
    require(op["kind"]=="name", "NATIVE_CALL_ENTRY", "The callee must resolve to a named source function")
    signature=op.get('type')
    require(type(signature) is dict and signature.get('name') in {'Function','GenericFunction'},
            'NATIVE_CALL_ENTRY','The native entry must call a declared source function')
    if signature["name"]=='GenericFunction':
        variables=signature.get("arguments",[None,[]])[1]
        require(type(variables) is list and len(variables)==1 and
                type(variables[0]) is dict and len(variables[0].get("arguments",[]))==2,
                'NATIVE_CALL_SIGNATURE','Expected one scoped generic type parameter')
        binder=variables[0]["arguments"][1]
        formals=_generic_signature(signature,op["fields"]["name"],binder)
        _ret=native._type(call["type"])
        require(_ret=="Integer","NATIVE_CALL_RESULT","Only Integer generic identity and projection specializations are admitted")
        sig=[[formal,"Integer"] for formal in formals]
    else:
        sig,_ret=_signature(signature)
        require(_ret==native._type(call["type"]), "NATIVE_CALL_RESULT", "The call return type must match its function")
    a,b=native._span(op); name=raw[a:b].decode("ascii")
    native._reference_bytes(name)
    sc={"callee":name,"args":[]}
    ir={"callee":op["fields"]["name"],"callee_s":[a,b],"invoke_s":native._span(call),"s":native._span(node),
        "params":sig,"y":_ret,"args":[]}
    for arg in call["fields"]["arguments"]:
        label=arg["fields"]["name"]
        expr,term=_expression(arg["fields"]["value"],count,set(previous))
        sc["args"].append({"label":label,"rhs":expr})
        ir["args"].append({"label":label,"rhs":term,"s":native._span(arg)})
    return sc,ir


def _spelling(f):
    def annotation(a):
        if type(a) is dict and set(a)=={"variable"}:
            return native._name_bytes(a["variable"])
        return native._annotation_bytes(a)[2:]
    params=b", ".join(native._name_bytes(p["name"])+b": "+annotation(p["ann"]) for p in f["params"])
    generic=b"" if f.get("generic") is None else b"<"+native._name_bytes(f["generic"])+b": Type>"
    head=b"fn "+native._name_bytes(f["name"])+generic+b"("+params+b") -> "+annotation(f["result"])+b" { "
    locals_=b"".join(b"let "+native._name_bytes(d["name"])+native._annotation_bytes(d.get("annotation"))
                     +b" = "+native._encode_expression(d["rhs"])+b"; " for d in f["locals"])
    return head+locals_+b"return "+native._encode_expression(f["ret"])+b"; }"


def _trace(receipt, funcs, call):
    spans={}
    def add(span):
        spans.setdefault(span[0],set()).add(tuple(span))
    def expr(node):
        if node["k"]=="if": add(node["s"])
        for value in node.values():
            if isinstance(value,dict) and "k" in value: expr(value)
    for f in funcs:
        expr(f["ret"])
        for d in f["locals"]: expr(d["rhs"])
    for a in call["args"]: expr(a["rhs"])
    trace=[]
    for e in receipt["trace"]:
        event,start=e["event"],e["source_start"]
        if event in ("call","return","call_failed"):
            require(call["callee"]==e["function"] and start==call["invoke_s"][0],"NATIVE_CALL_TRACE","Unbound function event")
            row={"event":event,"span":call["invoke_s"],"function":e["function"]}
            if event=="call_failed": row["reason"]=e["reason"]
        elif event=="binding" and start==call["s"][0] and e["name"]=="result":
            row={"event":event,"span":call["s"]}
        elif event=="branch" and len(spans.get(start,()))==1:
            row={"event":event,"span":list(next(iter(spans[start]))),"selected":e["selected"]=="then"}
        else:
            raise native._native_error("NATIVE_CALL_TRACE","The host event must identify an unambiguous source span")
        trace.append(row)
    diag=receipt["diagnostic"]
    return {"status":receipt["outcome"],"code":diag["code"] if diag else None,"value":receipt["value"],
            "steps":receipt["steps"],"trace":trace,
            "failure_span":[diag["span"]["start"],diag["span"]["end"]] if diag else None}


def prepare(source, dependencies, module_lock, compilation, limits):
    require(all(type(b) is bytes and len(b)<=native.MAX_SOURCE_BYTES and b.isascii() for b in (source,*dependencies)),
            "NATIVE_CALL_SOURCE", "Use the existing native ASCII source bounds")
    if dependencies:
        require(type(module_lock) is bytes and module_lock,"NATIVE_MODULE_LOCK_REQUIRED","Supply the independently selected module lock")
        validate_lock(source,module_lock,dependencies)
        adopted=_artifact_document(module_lock)
    else:
        require(module_lock is None,"NATIVE_MODULE_LOCK_UNUSED","A closed root has no imported dependency lock")
        adopted=resolve(source).lock
    compiled=native.compile_source(source,dependencies) if compilation is None else native.validate_compilation(source,compilation,dependencies)
    require(not compiled["inputs"] and 1<len(compiled["typed_ir"])<=32,"NATIVE_CALL_MODULE","Expected closed function declarations and a result call")
    parsed={m.source_sha256:m for m in map(parse,(source,*dependencies))}
    root_call=compiled["typed_ir"][-1]["fields"]["value"]
    root_signature=root_call["fields"]["callee"].get("type",{})
    selected_name=root_call["fields"]["callee"]["fields"]["name"]
    specialization=(native._type(root_call["type"]) if root_signature.get("name")=="GenericFunction" else None)
    files=[]; funcs=[]; call=None; count=[0]; index=0
    for selected in adopted["modules"]:
        m=parsed[selected["source_sha256"]]; raw=m.source
        file={"name":m.name,"version":m.version,"source_sha256":m.source_sha256,"source_utf8":raw.decode("ascii"),
              "edges":[],"functions":[],"entry":None}
        spellings=[]
        for decl in m.declarations:
            if decl.kind=="import":
                require(raw==source and not spellings,"NATIVE_CALL_IMPORTS","Only direct imports before the root declarations are admitted")
                e=next(e for e in selected["imports"] if e["namespace"]==(decl["alias"] or decl["name"]))
                file["edges"].append({**e,"alias":decl["alias"]});continue
            node=compiled["typed_ir"][index]; symbol=adopted["symbols"][index];index+=1
            require(node["kind"]==decl.kind and symbol["source_sha256"]==m.source_sha256 and
                    symbol["original_name"]==decl["name"] and symbol["linked_name"]==node["fields"]["name"],
                    "NATIVE_CALL_SYMBOL","The IR definition does not identify the original declaration")
            if decl.kind=="function":
                require(call is None,"NATIVE_CALL_ORDER","The entry must follow every function")
                selected_specialization=specialization if node["fields"]["name"]==selected_name else None
                s,i=_function(node,decl["name"],compiled["bindings"][symbol["linked_name"]],count,
                              specialization=selected_specialization)
                file["functions"].append(s);funcs.append(i);spellings.append(_spelling(s))
            else:
                require(decl.kind=="let" and raw==source and call is None,"NATIVE_CALL_MODULE","Expected a function or the root result call")
                s,call=_entry(node,raw,count);file["entry"]=s
                args=b", ".join((native._name_bytes(a["label"])+b"=" if a["label"] else b"")+native._encode_expression(a["rhs"]) for a in s["args"])
                spellings.append(b"let result = "+native._reference_bytes(s["callee"])+b"("+args+b");")
        require(raw==linked._file_prefix(file)+b"\n".join(spellings),"NATIVE_NONCANONICAL_SOURCE","Original bytes differ from the admitted function spelling")
        files.append(file)
    require(call is not None and funcs and call["callee"] in {d["name"] for d in funcs},
            "NATIVE_CALL_ENTRY","The root must call one declared pure function")
    execution_limits=native._limits(limits);receipt=native.run_source(source,dependencies=dependencies,limits=execution_limits)
    return {"format":native.EVIDENCE_FORMAT,"profile":PROFILE,"source_sha256":compiled["source_sha256"],
            "module_lock_sha256":native.digest(compiled["lock"]),
            "adopted_lock_bytes_sha256":source_digest(module_lock) if module_lock else None,
            "adopted_tables":{k:adopted[k] for k in ("root","modules","symbols")},
            "typed_ir_sha256":native.digest(compiled["typed_ir"]),"execution_plan_sha256":native.digest(compiled["execution_plan"]),
            "compilation_identity":compiled["identity"],"source_map":"original-module-and-utf8-byte-spans/1",
            "compilation":compiled,"native_source":{"k":"function_graph","files":files},
            "native_typed_ir":{"functions":funcs,"call":call},"limits":asdict(execution_limits),
            "execution":_trace(receipt,funcs,call)}


def _list(values): return "["+", ".join(values)+"]"
def _record(*values): return "⟨"+", ".join(values)+"⟩"
def _label(value): return "none" if value is None else "some "+linked._bytes(value)
b=linked._bytes
span=native._lean_span
ann=native._lean_annotation
ty=native._lean_type_value

def _src_ann(a):
    if type(a) is dict and set(a)=={"variable"}:
        return f"(.variable {b(a['variable'])})"
    return f"(.concrete {ann(a)})"


def _src_fn(f):
    generic=_label(f.get("generic"))
    return _record(b(f["name"]),generic,_list(_record(b(p["name"]),_src_ann(p["ann"])) for p in f["params"]),
                   _src_ann(f["result"]),_list(native._lean_declaration(d,typed=False) for d in f["locals"]),
                   native._lean_source(f["ret"]))
def _ir_fn(f):
    params=_list(_record(b(p["name"]),span(p["s"]),span(p["ann_s"]),ann(p["ann"]),ty(p["y"])) for p in f["params"])
    return _record(b(f["name"]),span(f["s"]),params,span(f["result_s"]),ann(f["result"]),ty(f["y"]),
                   _list(native._lean_declaration(d,typed=True) for d in f["locals"]),span(f["ret_s"]),native._lean_ir(f["ret"]))
def _file(f):
    edges=_list(_record(linked._id(e),_label(e["alias"])) for e in f["edges"])
    c=f["entry"]
    entry="none" if c is None else "some "+_record(b(c["callee"]),_list(_record(_label(a["label"]),native._lean_source(a["rhs"])) for a in c["args"]))
    return _record(linked._id(f),edges,_list(map(_src_fn,f["functions"])),entry)
def _ir_call(c):
    params=_list("("+b(n)+", "+ty(t)+")" for n,t in c["params"])
    args=_list(_record(_label(a["label"]),span(a["s"]),native._lean_ir(a["rhs"])) for a in c["args"])
    return _record(span(c["s"]),span(c["invoke_s"]),span(c["callee_s"]),b(c["callee"]),params,ty(c["y"]),args)


def render(evidence, original_source):
    files=evidence["native_source"]["files"]; originals=[list(f["source_utf8"].encode("ascii")) for f in files]
    if original_source is not None: originals[-1]=list(original_source)
    adopted=evidence["adopted_tables"]
    ir=evidence["native_typed_ir"]
    edges=_list(_list("("+b(e["namespace"])+", "+linked._id(e)+")" for e in m["imports"]) for m in adopted["modules"])
    exports = []
    for symbol in adopted["symbols"]:
        owner=linked._id({**symbol,"name":symbol["module"]})
        extent=span([symbol["span"]["start"],symbol["span"]["end"]])
        exports.append(_record(owner,b(symbol["original_name"]),b(symbol["linked_name"]),extent))
    affine_import=f'\nimport {native.AFFINE_MODULE}' if uses_affine(evidence) else ''
    return f"""import {MODULE}{affine_import}
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace {native.INPUT_NAMESPACE}
open SciCert.Language.V1.CompilerNative SciCert.Language.V1.CompilerLinked SciCert.Language.V1.CompilerCalls
def files : List UnitFile := {_list(map(_file,files))}
def originals : List Bytes := {originals}
def selectedIds : List Id := {_list(map(linked._id,adopted["modules"]))}
def rootId : Id := {linked._id(adopted["root"])}
def edges : List (List (Bytes × Id)) := {edges}
def exports : List Export := {_list(exports)}
def functions : List IRFn := {_list(map(_ir_fn,ir["functions"]))}
def call : IRCall := {_ir_call(ir["call"])}
def p := prepare files
def limits : Limits := {native._lean_limits(evidence["limits"])}
def expected : Outcome := {native._lean_outcome(evidence["execution"])}
theorem original_files : files.map UnitFile.bytes = originals := by decide +kernel
theorem adopted_imports : files.map UnitFile.id = selectedIds ∧ selectedIds.getLast? = some rootId ∧
    files.map (fun f => f.edges.map (fun e => (e.scope,e.target))) = edges := by decide +kernel
theorem adopted_exports : files.flatMap (fun f => f.exports rootId) = exports := by decide +kernel
theorem function_translation : p.map Ready.functions = some functions := by decide +kernel
theorem call_translation : p.map Ready.invocation = some call := by decide +kernel
theorem source_replay : p.map (fun x => declOutcome (fromSource limits x)) = some expected := by decide +kernel
theorem ir_replay : fromIR limits functions call = some expected := by decide +kernel
theorem meaning_preservation : p.map (fun x => declOutcome (fromSource limits x)) = fromIR limits functions call :=
  source_replay.trans ir_replay.symm
theorem conclusion : files.map UnitFile.bytes = originals ∧ p.map Ready.functions = some functions ∧
    p.map Ready.invocation = some call ∧ p.map (fun x => declOutcome (fromSource limits x)) = fromIR limits functions call :=
  ⟨original_files,function_translation,call_translation,meaning_preservation⟩
{chr(10).join('#print axioms '+n for n in INPUTS)}
end {native.INPUT_NAMESPACE}
"""


def prove(source, evidence, installation, proof_path, budget):
    modules,methods=proof_requirements(evidence)
    return native.check_owned_source(installation,modules,methods,
        INPUTS,render(evidence,source),proof_path,budget,helpers=[*native._helpers(),Path(linked.__file__),Path(__file__)])
