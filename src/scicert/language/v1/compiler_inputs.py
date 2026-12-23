"""Request-bound exact inputs for original-byte pure function/global programs."""
from collections.abc import Mapping
from dataclasses import asdict
from pathlib import Path

from . import compiler_globals as gl
from .compiler_globals import graph,arrays,native,complex_compiler
from .compiler import encode_value,decode_value

PROFILE='canonical-pure-exact-input-request/1'
MODULE='SciCert.Language.V1.CompilerInputs'
require=gl.require
INPUTS=[native.INPUT_NAMESPACE+'.'+name for name in ['source_bytes','typed_translation','input_request',
    'source_replay','ir_replay','validator_fuel','serialized_values','meaning_preservation','conclusion']]


def snapshot(inputs):
    if inputs is None:return None
    require(isinstance(inputs,Mapping),'NATIVE_INPUT_REQUEST','Inputs must map declared names to exact values')
    encoded={name:encode_value(value)for name,value in inputs.items()}
    require(all(type(name)is str for name in encoded),'NATIVE_INPUT_REQUEST','Input names must be strings')
    require(len(native.canonical(encoded))<=16384,'NATIVE_INPUT_RESOURCE','The exact request exceeds 16384 canonical bytes')
    return {name:decode_value(value)for name,value in encoded.items()}


def input_bytes(row):return b'input '+native._name_bytes(row['name'])+arrays.annotation_bytes(row['annotation'])+b';'


def prepare(source,compiled,inputs,limits):
    rows=compiled['typed_ir'];source_inputs=[];ir_inputs=[];started=False
    require(type(source)is bytes and source.isascii()and len(source)<=8192 and 1<=len(rows)<=32,
        'NATIVE_INPUT_SOURCE','Use bounded canonical ASCII exact input/function/global declarations')
    for row in rows:
        if row['kind']=='input':
            require(not started,'NATIVE_INPUT_ORDER','Put input declarations before functions and globals')
            f=row['fields'];a=arrays.annotation(f['type']);name=f['name'];source_inputs.append({'name':name,'annotation':a})
            ir_inputs.append({'name':name,'s':native._span(row),'ann_s':native._span(f['type']),
                'annotation':a,'y':arrays.type_value(compiled['inputs'][name])})
        else:started=True
    require(1<=len(source_inputs)<=16 and all(row['kind']in {'input','function','let'}for row in rows),
        'NATIVE_INPUT_SOURCE','Use one to sixteen exact inputs and pure functions/immutable globals')
    defs=[r for r in rows if r['kind']=='function'];ds=[r for r in rows if r['kind']=='let']
    require(any(d['fields']['name']=='result'for d in ds),'NATIVE_INPUT_RESULT','Declare an immutable result')
    globals={r['fields']['name']:arrays.type_value(compiled['bindings'][r['fields']['name']])for r in ds}
    globals.update({r['name']:r['y']for r in ir_inputs})
    functions={r['fields']['name']:graph.signature(r['fields']['name'],compiled['bindings'][r['fields']['name']])for r in defs}
    fs=[];irs_f=[];count=[0]
    for row in defs:
        a,b=gl.fn(row,functions[row['fields']['name']],count,functions,globals);fs.append(a);irs_f.append(b)
    decls=[];irs_d=[]
    for row in ds:
        a,b=gl.binding(row,count,{},functions,globals,globals[row['fields']['name']]);decls.append(a);irs_d.append(b)
    grouped=gl.groups(fs,decls)
    for f in irs_f:f['group'],f['recursive']=grouped[f['name']]
    order=[r['kind']=='function'for r in rows if r['kind']!='input'];fi=iter(fs);di=iter(decls)
    raw=complex_compiler.module_prefix(compiled['module'],compiled['version'])+b''.join(input_bytes(i)+b'\n'for i in source_inputs)
    raw+=b'\n'.join(gl.fn_bytes(next(fi))if f else gl.binding_bytes(next(di))for f in order)
    require(raw==source,'NATIVE_NONCANONICAL_SOURCE','Original input program bytes differ from the canonical spelling')
    execution_limits=native._limits(limits);receipt=native.run_source(source,inputs=inputs,limits=execution_limits)
    diag=receipt['diagnostic']
    require(not diag or not diag['code'].startswith('INPUT_')and diag['span']is not None and not(
        diag['code']=='RESOURCE_LIMIT'and receipt['steps']==0),'NATIVE_INPUT_REQUEST',
        'Supply every declared input with an exact matching value whose normalization fits the execution limits')
    request=[{'name':r['name'],'y':r['y'],'value':receipt['inputs'][r['name']]}for r in ir_inputs]
    return {'format':native.EVIDENCE_FORMAT,'profile':PROFILE,'source_sha256':compiled['source_sha256'],
        'module_lock_sha256':native.digest(compiled['lock']),'typed_ir_sha256':native.digest(compiled['typed_ir']),
        'execution_plan_sha256':native.digest(compiled['execution_plan']),'compilation_identity':compiled['identity'],
        'source_map':'original-module-and-utf8-byte-spans/1','compilation':compiled,
        'inputs':receipt['inputs'],'input_request_sha256':native.digest(receipt['inputs']),
        'native_source':{'inputs':source_inputs,'functions':fs,'declarations':decls,'order':order},
        'native_typed_ir':{'inputs':ir_inputs,'functions':irs_f,'declarations':irs_d},'request_values':request,
        'limits':asdict(execution_limits),'execution':gl.trace(receipt,irs_f,irs_d)}


def requirements():
    modules,methods=gl.requirements()
    return [*modules,MODULE],[*methods,MODULE+'.mismatched_request_never_admitted',MODULE+'.seeded_input_never_initializes']


def input_term(row,typed=False):
    name=str(list(native._name_bytes(row['name'])))
    if not typed:return '⟨'+name+','+arrays.ann(row['annotation'])+'⟩'
    return '⟨'+name+','+native._lean_span(row['s'])+','+native._lean_span(row['ann_s'])+','+arrays.ann(row['annotation'])+','+arrays.ty(row['y'])+'⟩'


def wire_request(encoded,names):
    require(type(encoded)is dict and set(encoded)==set(names),'NATIVE_INPUT_REQUEST','Input names differ from original declarations')
    return '['+','.join('('+str(list(native._name_bytes(name)))+',('+arrays.wire(encoded[name])+'))'for name in names)+']'


def render(e,original_source,original_inputs=None):
    c=e['compilation'];src=e['native_source'];ir=e['native_typed_ir'];names=[r['name']for r in src['inputs']]
    fi=iter(src['functions']);di=iter(src['declarations'])
    raw=original_source if original_source is not None else complex_compiler.module_prefix(c['module'],c['version'])+b''.join(input_bytes(i)+b'\n'for i in src['inputs'])+b'\n'.join(gl.fn_bytes(next(fi))if f else gl.binding_bytes(next(di))for f in src['order'])
    independent=e['inputs']if original_inputs is None else {name:encode_value(value)for name,value in original_inputs.items()}
    expected=arrays.expected(e);expected='⟨true,'+expected[1:]
    wire='none'if e['execution']['value']is None else 'some ('+arrays.wire(e['execution']['value'])+')'
    props=[
        '((sourceHeader nameBytes versionBytes = true ∧ namedModulePrefix nameBytes versionBytes ++ CompilerInputs.inputPrefix inputs ++ (CompilerGlobals.bytes sourceOrder functions declarations).getD [] = originalBytes))',
        '(CompilerInputs.lowerInputs (namedModulePrefix nameBytes versionBytes).length inputs = some inputProgram ∧ CompilerInputs.lowerProgram start inputs sourceOrder functions declarations globalTypes = some program)',
        '(CompilerInputs.checkedRequest executionLimits inputs requestValues = some requestValues ∧ CompilerInputs.serializedRequest requestValues = some originalRequest ∧ recordedRequest = originalRequest)',
        '(CompilerGlobals.outcome (CompilerInputs.sourceProgram executionLimits start inputs requestValues sourceOrder functions declarations globalTypes) = expected)',
        '(CompilerGlobals.outcome (CompilerInputs.irProgram executionLimits inputs requestValues program) = expected)',
        '(expected.validatorValid = true)',
        '(CompilerArrays.serialized expected.value = expectedWire)',
    ]
    checks='decide '+props[-1]
    for prop in reversed(props[:-1]):checks='decide '+prop+' && ('+checks+')'
    conjunction=' ∧\n    '.join(props)
    pick=lambda i:'checked'+'.2'*i+('.1'if i<len(props)-1 else '')
    names_=['source_bytes','typed_translation','input_request','source_replay','ir_replay','validator_checked','serialized_values']
    theorems='\n'.join('theorem '+name+' : '+prop+' := '+pick(i)for i,(name,prop)in enumerate(zip(names_,props,strict=True)))
    return f'''import {MODULE}
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option pp.maxSteps 2000
namespace {native.INPUT_NAMESPACE}
open SciCert.Language.V1.CompilerNative
open SciCert.Language.V1.CompilerInputs

def nameBytes : List UInt8 := {list(c['module'].encode())}
def versionBytes : List UInt8 := {list(c['version'].encode())}
def originalBytes : List UInt8 := {list(raw)}
def inputs : List CompilerInputs.Input := [{','.join(input_term(i)for i in src['inputs'])}]
def inputProgram : List CompilerInputs.IRInput := [{','.join(input_term(i,True)for i in ir['inputs'])}]
def functions : List CompilerFunctions.Fn := [{','.join(gl.fn_term(f)for f in src['functions'])}]
def declarations : List CompilerFunctions.Decl := [{','.join(gl.decl(d)for d in src['declarations'])}]
def program : CompilerFunctions.Program := ⟨[{','.join(gl.fn_term(f,True)for f in ir['functions'])}],[{','.join(gl.decl(d,True)for d in ir['declarations'])}]⟩
def sourceOrder : List Bool := [{','.join('true'if x else 'false'for x in src['order'])}]
def globalTypes := program.declarations.map (fun d => (d.name,d.type))
def requestValues : CompilerFunctions.Env := [{','.join('('+str(list(native._name_bytes(v['name'])))+',⟨'+arrays.ty(v['y'])+',('+arrays.payload(v['value'])+')⟩)'for v in e['request_values'])}]
def originalRequest : List (List UInt8 × CompilerArrays.Wire) := {wire_request(independent,names)}
def recordedRequest : List (List UInt8 × CompilerArrays.Wire) := {wire_request(e['inputs'],names)}
def start : Nat := (namedModulePrefix nameBytes versionBytes ++ CompilerInputs.inputPrefix inputs).length
def executionLimits : Limits := {native._lean_limits(e['limits'])}
def expected : CompilerGlobals.Outcome := {expected}
def expectedWire : Option CompilerArrays.Wire := {wire}
def checks : Bool :=
    {checks}
theorem checked :
    {conjunction} := by
  have passed : checks = true := by
    first
    | decide +kernel
    | fail "Native exact input request validation rejected"
  simpa only [checks, Bool.and_eq_true_iff, decide_eq_true_eq] using passed
{theorems}
theorem validator_fuel :
    (CompilerGlobals.outcome (CompilerInputs.sourceProgram executionLimits start inputs requestValues sourceOrder functions declarations globalTypes)).validatorValid = true ∧
    (CompilerGlobals.outcome (CompilerInputs.irProgram executionLimits inputs requestValues program)).validatorValid = true := by
  rw [source_replay,ir_replay]
  exact ⟨validator_checked,validator_checked⟩
theorem meaning_preservation :
    CompilerGlobals.outcome (CompilerInputs.sourceProgram executionLimits start inputs requestValues sourceOrder functions declarations globalTypes) =
    CompilerGlobals.outcome (CompilerInputs.irProgram executionLimits inputs requestValues program) := source_replay.trans ir_replay.symm
theorem conclusion :
    {conjunction} := checked
{chr(10).join('#print axioms '+name for name in INPUTS)}
end {native.INPUT_NAMESPACE}
'''


def prove(source,evidence,installation,proof_path,budget,original_inputs):
    modules,methods=requirements()
    return native.check_owned_source(installation,modules,methods,INPUTS,render(evidence,source,original_inputs),proof_path,budget,
        helpers=[*native._helpers(),Path(__file__),Path(gl.__file__),Path(graph.__file__),Path(arrays.__file__),
                 Path(complex_compiler.__file__),Path(complex_compiler.calls.__file__),Path(complex_compiler.linked.__file__),
                 Path(__file__).with_name('complex.py')])
