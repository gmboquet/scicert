"""Original-byte translation validation for sequential pure function pipelines."""
from dataclasses import asdict
from pathlib import Path

from . import compiler_native as native, compiler_calls as calls, compiler_linked as linked
from .modules import _artifact_document, resolve, validate_lock, source_digest
from .parser import parse

PROFILE = 'canonical-pure-function-pipeline/1'
MODULE = 'SciCert.Language.V1.CompilerPipeline'
METHODS = [MODULE+'.sequence_preserves']
INPUTS = [native.INPUT_NAMESPACE+'.'+name for name in (
    'original_files','adopted_imports','adopted_exports','function_translation','pipeline_translation',
    'source_replay','ir_replay','meaning_preservation','conclusion')]
require = linked._require


def requested(compiled):
    return (any(row['kind']=='function' for row in compiled['typed_ir']) and
            sum(row['kind']=='let' for row in compiled['typed_ir']) > 1)


def proof_requirements(evidence):
    modules,methods=calls.proof_requirements(evidence)
    return [*modules,MODULE],[*methods,*METHODS]


def _binding_bytes(binding):
    c=binding['call']
    args=b', '.join((native._name_bytes(a['label'])+b'=' if a['label'] else b'')+
                   native._encode_expression(a['rhs']) for a in c['args'])
    return b'let '+native._name_bytes(binding['name'])+b' = '+native._reference_bytes(c['callee'])+b'('+args+b');'


def _trace(receipt,functions,stages):
    def branches(expressions):
        found={}
        def visit(node):
            if node['k']=='if':found.setdefault(node['s'][0],set()).add(tuple(node['s']))
            for child in node.values():
                if isinstance(child,dict) and 'k' in child:visit(child)
        for expression in expressions:visit(expression)
        return found
    bodies={f['name']:branches([f['ret'],*[d['rhs'] for d in f['locals']]]) for f in functions}
    root=branches([a['rhs'] for stage in stages for a in stage['args']])
    invocations={s['invoke_s'][0]:s for s in stages}
    bindings={s['s'][0]:s for s in stages}
    active=None
    trace=[]
    for event in receipt['trace']:
        kind,start=event['event'],event['source_start']
        if kind in {'call','return','call_failed'}:
            stage=invocations.get(start)
            require(stage is not None and stage['callee']==event['function'],
                    'NATIVE_PIPELINE_TRACE','Function event does not identify its source invocation')
            if kind=='call':
                require(active is None,'NATIVE_PIPELINE_TRACE','Nested user function calls are outside this profile')
                active=event['function']
            else:
                require(active==event['function'],'NATIVE_PIPELINE_TRACE','Return/failure has no active function')
                active=None
            row={'event':kind,'span':stage['invoke_s'],'function':event['function']}
            if kind=='call_failed':row['reason']=event['reason']
        elif kind=='binding':
            stage=bindings.get(start)
            require(stage is not None and event['name']==stage['binding'] and active is None,
                    'NATIVE_PIPELINE_TRACE','Binding event does not identify a completed pipeline stage')
            row={'event':kind,'span':stage['s']}
        elif kind=='branch':
            candidates=(bodies[active] if active is not None else root).get(start,())
            require(len(candidates)==1,'NATIVE_PIPELINE_TRACE','A branch must identify its active source body')
            row={'event':kind,'span':list(next(iter(candidates))),'selected':event['selected']=='then'}
        else:
            raise native._native_error('NATIVE_PIPELINE_TRACE','Unsupported pipeline execution event')
        trace.append(row)
    diag=receipt['diagnostic']
    return {'status':receipt['outcome'],'code':diag['code'] if diag else None,'value':receipt['value'],
            'steps':receipt['steps'],'trace':trace,
            'failure_span':[diag['span']['start'],diag['span']['end']] if diag else None}


def prepare(source,dependencies,module_lock,compilation,limits):
    require(all(type(raw) is bytes and raw.isascii() and len(raw)<=native.MAX_SOURCE_BYTES
                for raw in (source,*dependencies)),'NATIVE_PIPELINE_SOURCE','Use bounded original ASCII source files')
    if dependencies:
        require(type(module_lock) is bytes and module_lock,'NATIVE_MODULE_LOCK_REQUIRED','Select an independent original module lock')
        validate_lock(source,module_lock,dependencies)
        adopted=_artifact_document(module_lock)
    else:
        require(module_lock is None,'NATIVE_MODULE_LOCK_UNUSED','A closed pipeline has no dependency lock')
        adopted=resolve(source).lock
    compiled=native.compile_source(source,dependencies) if compilation is None else native.validate_compilation(source,compilation,dependencies)
    require("investigation" not in compiled and "questions" not in compiled, "NATIVE_UNSUPPORTED_MODULE",
            "A pure pipeline proof cannot certify question obligations")
    require(not compiled['inputs'] and 2<len(compiled['typed_ir'])<=32,
            'NATIVE_PIPELINE_MODULE','Use at most 32 closed pure functions and call bindings')
    parsed={m.source_sha256:m for m in map(parse,(source,*dependencies))}
    files,functions,stages=[],[],[]
    previous=set();counter=[0];index=0
    for selected in adopted['modules']:
        m=parsed[selected['source_sha256']];raw=m.source
        file={'name':m.name,'version':m.version,'source_sha256':m.source_sha256,'source_utf8':raw.decode('ascii'),
              'edges':[],'functions':[],'bindings':[]}
        spellings=[]
        for declaration in m.declarations:
            if declaration.kind=='import':
                require(raw==source and not spellings,'NATIVE_PIPELINE_IMPORTS','Only direct imports before declarations are admitted')
                edge=next(e for e in selected['imports']if e['namespace']==(declaration['alias']or declaration['name']))
                file['edges'].append({**edge,'alias':declaration['alias']});continue
            node=compiled['typed_ir'][index];symbol=adopted['symbols'][index];index+=1
            require(node['kind']==declaration.kind and symbol['source_sha256']==m.source_sha256 and
                    symbol['original_name']==declaration['name'] and symbol['linked_name']==node['fields']['name'],
                    'NATIVE_PIPELINE_SYMBOL','Typed IR must select the original source declaration')
            if declaration.kind=='function':
                require(not stages,'NATIVE_PIPELINE_ORDER','Declare functions before all pipeline stages')
                src,ir=calls._function(node,declaration['name'],compiled['bindings'][symbol['linked_name']],counter)
                file['functions'].append(src);functions.append(ir);spellings.append(calls._spelling(src))
            else:
                name=declaration['name']
                require(declaration.kind=='let' and raw==source and name not in previous,
                        'NATIVE_PIPELINE_MODULE','Only root immutable call bindings are admitted')
                native._name_bytes(name)
                src,ir=calls._entry(node,raw,counter,binding_name=name,previous=previous)
                binding={'name':name,'call':src};ir['binding']=name
                file['bindings'].append(binding);stages.append(ir);previous.add(name);spellings.append(_binding_bytes(binding))
        require(raw==linked._file_prefix(file)+b'\n'.join(spellings),
                'NATIVE_NONCANONICAL_SOURCE','Original bytes differ from the admitted pipeline spelling')
        files.append(file)
    require(len(stages)>1 and stages[-1]['binding']=='result' and all(s['binding']!='result' for s in stages[:-1]) and
            functions and all(s['callee'] in {f['name']for f in functions}for s in stages),
            'NATIVE_PIPELINE_RESULT','End the pipeline with a result binding to a declared pure function')
    execution_limits=native._limits(limits)
    receipt=native.run_source(source,dependencies=dependencies,limits=execution_limits)
    return {'format':native.EVIDENCE_FORMAT,'profile':PROFILE,'source_sha256':compiled['source_sha256'],
            'module_lock_sha256':native.digest(compiled['lock']),
            'adopted_lock_bytes_sha256':source_digest(module_lock)if module_lock else None,
            'adopted_tables':{k:adopted[k]for k in ('root','modules','symbols')},
            'typed_ir_sha256':native.digest(compiled['typed_ir']),'execution_plan_sha256':native.digest(compiled['execution_plan']),
            'compilation_identity':compiled['identity'],'source_map':'original-module-and-utf8-byte-spans/1',
            'compilation':compiled,'native_source':{'k':'function_pipeline','files':files},
            'native_typed_ir':{'functions':functions,'stages':stages},'limits':asdict(execution_limits),
            'execution':_trace(receipt,functions,stages)}


def _file(f):
    edges=calls._list(calls._record(linked._id(e),calls._label(e['alias']))for e in f['edges'])
    bindings=[]
    for binding in f['bindings']:
        call=binding['call']
        args=calls._list(calls._record(calls._label(a['label']),native._lean_source(a['rhs']))for a in call['args'])
        bindings.append(calls._record(calls.b(binding['name']),calls._record(calls.b(call['callee']),args)))
    return calls._record(linked._id(f),edges,calls._list(map(calls._src_fn,f['functions'])),calls._list(bindings))


def render(evidence,original_source):
    files=evidence['native_source']['files'];adopted=evidence['adopted_tables'];ir=evidence['native_typed_ir']
    originals=[list(f['source_utf8'].encode('ascii'))for f in files]
    if original_source is not None:originals[-1]=list(original_source)
    edges=calls._list(calls._list('('+calls.b(e['namespace'])+', '+linked._id(e)+')'for e in m['imports'])for m in adopted['modules'])
    exports=[]
    for symbol in adopted['symbols']:
        owner=linked._id({**symbol,'name':symbol['module']})
        exports.append(calls._record(owner,calls.b(symbol['original_name']),calls.b(symbol['linked_name']),
                                     calls.span([symbol['span']['start'],symbol['span']['end']])))
    affine_import=f'\nimport {native.AFFINE_MODULE}'if calls.uses_affine(evidence)else ''
    stages=calls._list(calls._record(calls.b(s['binding']),calls._ir_call(s))for s in ir['stages'])
    return f'''import {MODULE}{affine_import}
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace {native.INPUT_NAMESPACE}
open SciCert.Language.V1.CompilerNative SciCert.Language.V1.CompilerLinked SciCert.Language.V1.CompilerCalls
open SciCert.Language.V1.CompilerPipeline

def files : List PipelineFile := {calls._list(map(_file,files))}
def originals : List Bytes := {originals}
def selectedIds : List Id := {calls._list(map(linked._id,adopted['modules']))}
def rootId : Id := {linked._id(adopted['root'])}
def edges : List (List (Bytes × Id)) := {edges}
def exports : List Export := {calls._list(exports)}
def functions : List IRFn := {calls._list(map(calls._ir_fn,ir['functions']))}
def stages : List IRStage := {stages}
def p := SciCert.Language.V1.CompilerPipeline.prepare files
def limits : Limits := {native._lean_limits(evidence['limits'])}
def expected : Outcome := {native._lean_outcome(evidence['execution'])}

theorem original_files : files.map PipelineFile.bytes = originals := by decide +kernel
theorem adopted_imports : files.map PipelineFile.id = selectedIds ∧ selectedIds.getLast? = some rootId ∧
    files.map (fun f => f.edges.map (fun e => (e.scope,e.target))) = edges := by decide +kernel
theorem adopted_exports : files.flatMap (fun f => f.exports rootId) = exports := by decide +kernel
theorem function_translation : p.map Prepared.functions = some functions := by decide +kernel
theorem pipeline_translation : p.map (fun p => p.stages.map Stage.lower) = some stages := by decide +kernel
theorem source_replay : p.map (SciCert.Language.V1.CompilerPipeline.fromSource limits) = some expected := by decide +kernel
theorem ir_replay : SciCert.Language.V1.CompilerPipeline.fromIR limits functions stages = expected := by decide +kernel
theorem meaning_preservation : p.map (SciCert.Language.V1.CompilerPipeline.fromSource limits) =
    some (SciCert.Language.V1.CompilerPipeline.fromIR limits functions stages) :=
  source_replay.trans (congrArg some ir_replay.symm)
theorem conclusion : files.map PipelineFile.bytes = originals ∧ p.map Prepared.functions = some functions ∧
    p.map (fun p => p.stages.map Stage.lower) = some stages ∧
    p.map (SciCert.Language.V1.CompilerPipeline.fromSource limits) =
      some (SciCert.Language.V1.CompilerPipeline.fromIR limits functions stages) :=
  ⟨original_files,function_translation,pipeline_translation,meaning_preservation⟩
{chr(10).join('#print axioms '+name for name in INPUTS)}
end {native.INPUT_NAMESPACE}
'''


def prove(source,evidence,installation,proof_path,budget):
    modules,methods=proof_requirements(evidence)
    return native.check_owned_source(installation,modules,methods,INPUTS,render(evidence,source),proof_path,budget,
                                    helpers=[*native._helpers(),Path(__file__),Path(calls.__file__),Path(linked.__file__)])
