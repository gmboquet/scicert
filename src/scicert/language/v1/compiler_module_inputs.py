"""Original-file module input requests and independently resolved source addresses."""
from copy import deepcopy
from pathlib import Path

from . import compiler_modules as modules,compiler_inputs as requests
from .compiler_modules import native,gl,graph,arrays,complex_compiler
from .compiler import encode_value

PROFILE='canonical-locked-pure-module-input-request/1'
MODULE='SciCert.Language.V1.CompilerModuleInputs'
INPUTS=[native.INPUT_NAMESPACE+'.'+name for name in ['source_files','adopted_imports','adopted_exports',
    'typed_translation','input_request','source_replay','ir_replay','validator_fuel','serialized_values',
    'original_positions','meaning_preservation','conclusion']]


def prepare(source,dependencies,module_lock,compiled,limits,inputs):
    return modules.prepare(source,dependencies,module_lock,compiled,limits,inputs)


def requirements():
    owned,methods=modules.requirements()
    return [*owned,MODULE],[*methods,requests.MODULE+'.mismatched_request_never_admitted',
        requests.MODULE+'.seeded_input_never_initializes',MODULE+'.input_modules_are_not_closed']


def wire_request(encoded):
    return '['+','.join('('+str(list(native._reference_bytes(name)))+',('+arrays.wire(value)+'))'
        for name,value in encoded.items())+']'


def render(e,original_source,original_inputs=None):
    src=e['native_source'];program=e['native_typed_ir'];lock=e['adopted_lock'];files=src['files']
    actual={f['id']['source_sha256']:f for f in e['original_files']};originals=[]
    for m in lock['modules']:
        owner={k:m[k]for k in ['name','version','source_sha256']}
        raw=original_source if owner==lock['root']and original_source is not None else actual[owner['source_sha256']]['source_utf8'].encode('ascii')
        originals.append('('+modules.id_term(owner)+','+str(list(raw))+')')
    adopted_exports=[{'owner':{'name':x['module'],'version':x['version'],'source_sha256':x['source_sha256']},
        'name':x['original_name'],'linked':x['linked_name'],'function':x['kind']=='function','input':x['kind']=='input',
        'span':[x['span']['start'],x['span']['end']]}for x in lock['symbols']]
    adopted=[]
    for m in lock['modules']:
        owner={k:m[k]for k in ['name','version','source_sha256']}
        choices='['+','.join('('+str(list(modules.ident(x['namespace'])))+','+modules.id_term({k:x[k]for k in ['name','version','source_sha256']})+')'for x in m['imports'])+']'
        adopted.append('('+modules.id_term(owner)+','+choices+')')
    indices={f['id']['source_sha256']:i for i,f in enumerate(files)};expected=deepcopy(e)
    for row in expected['execution']['trace']:
        sha=row.pop('source_sha256');row['span']=[n+indices[sha]*modules.STRIDE for n in row['span']]
    if expected['execution']['failure_span']is not None:
        sha=expected['execution']['failure_source_sha256'];expected['execution']['failure_span']=[n+indices[sha]*modules.STRIDE for n in expected['execution']['failure_span']]
    outcome=arrays.expected(expected);outcome='⟨true,'+outcome[1:]
    wire='none'if e['execution']['value']is None else 'some ('+arrays.wire(e['execution']['value'])+')'
    wire_trace=[]
    for row in e['execution']['trace']:
        event={k:v for k,v in row.items()if k!='source_sha256'}
        wire_trace.append('⟨'+str(list(row['source_sha256'].removeprefix('sha256:').encode()))+','+native._lean_event(event)+'⟩')
    failed=e['execution']['failure_span'];wire_failure='none'if failed is None else 'some ('+str(list(e['execution']['failure_source_sha256'].removeprefix('sha256:').encode()))+','+native._lean_span(failed)+')'
    independent=e['inputs']if original_inputs is None else {name:encode_value(value)for name,value in original_inputs.items()}
    props=[
        '(CompilerModules.originalSites files originalFiles = true)',
        '(root = adoptedRoot ∧ files.map (fun f => (f.id,f.edges.map (fun edge => (edge.scope,edge.target)))) = adoptedImports ∧ files.map (fun f => f.selections) = adoptedSelections)',
        '(exports = adoptedExports ∧ CompilerModules.exportPositions originalFiles exports = some adoptedPositions)',
        '(CompilerModuleInputs.lowerProgram root files exports globalTypes = some (inputProgram,program))',
        '(CompilerModuleInputs.checkedRequest executionLimits root files exports requestValues = some requestValues ∧ CompilerModuleInputs.requestMatches root files exports originalRequest requestValues = true ∧ CompilerModuleInputs.requestMatches root files exports recordedRequest requestValues = true)',
        '(CompilerGlobals.outcome (CompilerModuleInputs.sourceProgram executionLimits root files exports requestValues globalTypes) = expected)',
        '(CompilerGlobals.outcome (CompilerModuleInputs.irProgram executionLimits root files exports requestValues program) = expected)',
        '(expected.validatorValid = true)',
        '(CompilerArrays.serialized expected.value = expectedWire)',
        '(CompilerModules.originalTrace files expected.trace = some expectedTrace ∧ CompilerModules.originalFailure files expected.failureSpan = some expectedFailure)',
    ]
    checks='decide '+props[-1]
    for prop in reversed(props[:-1]):checks='decide '+prop+' && ('+checks+')'
    conjunction=' ∧\n    '.join(props)
    pick=lambda i:'checked'+'.2'*i+('.1'if i<len(props)-1 else '')
    names=['source_files','adopted_imports','adopted_exports','typed_translation','input_request','source_replay','ir_replay','validator_checked','serialized_values','original_positions']
    theorems='\n'.join('theorem '+name+' : '+prop+' := '+pick(i)for i,(name,prop)in enumerate(zip(names,props,strict=True)))
    return f'''import {MODULE}
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option pp.maxSteps 2000
namespace {native.INPUT_NAMESPACE}
open SciCert.Language.V1.CompilerNative
open SciCert.Language.V1.CompilerModuleInputs

def root : CompilerLinked.Id := {modules.id_term(src['root'])}
def adoptedRoot : CompilerLinked.Id := {modules.id_term(lock['root'])}
def files : List CompilerModules.File := [{','.join(modules.file_term(f)for f in files)}]
def originalFiles : List (CompilerLinked.Id × List UInt8) := [{','.join(originals)}]
def exports : List CompilerModules.Export := [{','.join(modules.export_term(x)for x in src['exports'])}]
def adoptedExports : List CompilerModules.Export := [{','.join(modules.export_term(x)for x in adopted_exports)}]
def adoptedImports : List (CompilerLinked.Id × List (List UInt8 × CompilerLinked.Id)) := [{','.join(adopted)}]
def adoptedPositions : List (Nat × Nat) := [{','.join("("+str(s["span"]["line"])+","+str(s["span"]["column"])+")" for s in lock["symbols"])}]
def adoptedSelections : List (List (List UInt8 × List (List UInt8))) := {modules.lock_selections(lock)}
def inputProgram : List CompilerInputs.IRInput := [{','.join(requests.input_term(i,True)for i in program['inputs'])}]
def program : CompilerFunctions.Program := ⟨[{','.join(modules.fn_term(x,True)for x in program['functions'])}],[{','.join(modules.decl(x,True)for x in program['declarations'])}]⟩
def globalTypes := program.declarations.map (fun d => (d.name,d.type))
def requestValues : CompilerFunctions.Env := [{','.join('('+str(list(native._name_bytes(v['name'])))+',⟨'+arrays.ty(v['y'])+',('+arrays.payload(v['value'])+')⟩)'for v in e['request_values'])}]
def originalRequest : List (List UInt8 × CompilerArrays.Wire) := {wire_request(independent)}
def recordedRequest : List (List UInt8 × CompilerArrays.Wire) := {wire_request(e['inputs'])}
def executionLimits : Limits := {native._lean_limits(e['limits'])}
def expected : CompilerGlobals.Outcome := {outcome}
def expectedWire : Option CompilerArrays.Wire := {wire}
def expectedTrace : List CompilerModules.WireEvent := [{','.join(wire_trace)}]
def expectedFailure : Option (List UInt8 × Span) := {wire_failure}
def checks : Bool :=
    {checks}
theorem checked :
    {conjunction} := by
  have passed : checks = true := by
    first
    | decide +kernel
    | fail "Native modular input request validation rejected"
  simpa only [checks, Bool.and_eq_true_iff, decide_eq_true_eq] using passed
{theorems}
theorem validator_fuel :
    (CompilerGlobals.outcome (CompilerModuleInputs.sourceProgram executionLimits root files exports requestValues globalTypes)).validatorValid = true ∧
    (CompilerGlobals.outcome (CompilerModuleInputs.irProgram executionLimits root files exports requestValues program)).validatorValid = true := by
  rw [source_replay,ir_replay]
  exact ⟨validator_checked,validator_checked⟩
theorem meaning_preservation :
    CompilerGlobals.outcome (CompilerModuleInputs.sourceProgram executionLimits root files exports requestValues globalTypes) =
    CompilerGlobals.outcome (CompilerModuleInputs.irProgram executionLimits root files exports requestValues program) := source_replay.trans ir_replay.symm
theorem conclusion :
    {conjunction} := checked
{chr(10).join('#print axioms '+name for name in INPUTS)}
end {native.INPUT_NAMESPACE}
'''


def prove(source,evidence,installation,proof_path,budget,original_inputs):
    owned,methods=requirements()
    return native.check_owned_source(installation,owned,methods,INPUTS,render(evidence,source,original_inputs),proof_path,budget,
        helpers=[*native._helpers(),Path(__file__),Path(modules.__file__),Path(requests.__file__),Path(gl.__file__),
            Path(graph.__file__),Path(arrays.__file__),Path(complex_compiler.__file__),
            Path(complex_compiler.calls.__file__),Path(complex_compiler.linked.__file__),Path(__file__).with_name('complex.py')])
