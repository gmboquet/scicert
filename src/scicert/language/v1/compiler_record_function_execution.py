"""Original-source pure record function graphs with exact external inputs."""
from dataclasses import asdict
from pathlib import Path
from hashlib import sha256

from . import compiler_record_functions as syntax,compiler_record_inputs as requests
records=syntax.records
native=syntax.native
PROFILE='canonical-concrete-record-function-graphs/1'
MODULE='SciCert.Language.V1.CompilerRecordFunctionExecution'
INPUTS=['RecordFunctionTranslation.'+n for n in ['translation_checked','request_normalization','input_request','serialized_values','source_replay','ir_replay','validator_fuel','meaning_preservation']]


def prepare(source,inputs=None,limits=None,original_request=None,*,compilation=None):
    e=syntax.prepare_translation(source,compilation);values,packet=requests.request_packet(inputs,original_request)
    lim=native._limits(limits);receipt=native.run_source(source,inputs=values,limits=lim);diag=receipt['diagnostic']
    syntax.require(not diag or not diag['code'].startswith('INPUT_')and diag['span']is not None and not(diag['code']=='RESOURCE_LIMIT'and receipt['steps']==0),'NATIVE_RECORD_FUNCTION_INPUT','Supply the exact declared inputs within normalization limits')
    c=e['compilation'];e.pop('execution_preservation_established')
    e.update(format=native.EVIDENCE_FORMAT,profile=PROFILE,source_sha256=c['source_sha256'],
        module_lock_sha256=native.digest(c['lock']),typed_ir_sha256=native.digest(c['typed_ir']),
        execution_plan_sha256=native.digest(c['execution_plan']),compilation_identity=c['identity'],
        source_map='original-module-and-utf8-byte-spans/1')
    e['inputs']=receipt['inputs']or {};e['input_request_bytes']=packet.decode('ascii')
    e['input_request_sha256']=native.digest(e['inputs'])
    e['input_request_bytes_sha256']='sha256:'+sha256(packet).hexdigest()
    e['request_values']=[{'name':i['name'],'y':i['y'],'value':e['inputs'][i['name']]}for i in e['target']['inputs']]
    e['limits']=asdict(lim);e['execution']=syntax.functions.trace(receipt,e['target']['functions'],e['target']['declarations'])
    return e


def requirements():
    modules,methods=syntax.requirements();functions='SciCert.Language.V1.CompilerFunctions'
    return [*modules,functions,MODULE],[*methods,functions+'.validator_exhaustion_is_distinct',functions+'.active_group_cannot_renew',MODULE+'.validator_exhaustion_is_distinct']


def render(e,source,original_inputs=None,original_request=None):
    _,packet=requests.request_packet(original_inputs,original_request)
    # Independent caller bytes are used when supplied, never inferred from a saved result.
    if original_inputs is None and original_request is None:packet=e['input_request_bytes'].encode()
    if source is None:
        src=e['source'];c=e['compilation']
        source=syntax.arrays.complex_compiler.module_prefix(c['module'],c['version'])+b'\n'.join([*[records.schema_bytes(s)for s in src['schemas']],*[requests.input_bytes(i)for i in src['inputs']],*[syntax.fn_bytes(f)for f in src['functions']],*[syntax.binding_bytes(d)for d in src['declarations']]])
    base=syntax.render_translation(e,source);base=base[:base.index('theorem checked :')].replace('import '+syntax.MODULE,'import '+MODULE+'\nimport Lean').replace('def checks : Bool','def translationChecks : Bool').replace('maxRecDepth 20000','maxRecDepth 65536')
    table=requests.schema_table({'compilation':e['compilation'],'native_source':e['source'],'native_typed_ir':e['target']});names=[i['name']for i in e['source']['inputs']]
    request='['+','.join('('+records.bytes_term(v['name'])+',⟨'+records.ty(v['y'])+',('+records.logical_payload(v['value'],v['y'],table)+')⟩)'for v in e['request_values'])+']'
    recorded=e['input_request_bytes'].encode('ascii')
    recorded_term='originalRequestBytes'if recorded==packet else str(list(recorded))
    expected='⟨true,'+records.expected(e,table)[1:]
    wire='none'if e['execution']['value']is None else 'some ('+records.wire(e['execution']['value'],table)+')'
    source_run='CompilerRecordFunctionExecution.outcome (CompilerRecordFunctionExecution.sourceProgram schemas executionLimits functionStart inputs requestValues functions declarations)'
    ir_run='CompilerRecordFunctionExecution.outcome (CompilerRecordFunctionExecution.irProgram schemas executionLimits inputs requestValues translation.program)'
    props=['(translationChecks = true)',
      '(CompilerRecordInputs.checkedRequest schemas executionLimits inputs requestValues = some requestValues)',
      '(CompilerRecordInputs.decodeRequestBytes schemas executionLimits inputs originalRequestBytes = some requestValues ∧ originalRequestBytes = recordedRequestBytes ∧ CompilerRecordInputs.serializedRequest schemas requestValues = some recordedWireRequest)',
      '(CompilerRecords.serialized schemas expected.value = expectedWire)',
      '('+source_run+' = expected)','('+ir_run+' = expected)','(expected.validatorValid = true)']
    conjunction=' ∧\n    '.join(props);checks=' &&\n    '.join('decide '+p for p in props)
    pick=lambda i:'checked'+'.2'*i+('.1'if i<len(props)-1 else '')
    theorems='\n'.join('theorem '+n+' : '+p+' := '+pick(i)for i,(n,p)in enumerate(zip(['translation_checked','request_normalization','input_request','serialized_values','source_replay','ir_replay','validator_fuel'],props,strict=True)))
    return base+f'''
def functionStart : Nat := start+(schemas.map (fun s => s.bytes.length+1)).sum+(CompilerRecordInputs.inputPrefix inputs).length
def executionLimits : Limits := {native._lean_limits(e['limits'])}
def requestValues : CompilerRecords.Env := {request}
def originalRequestBytes : List UInt8 := {list(packet)}
def recordedRequestBytes : List UInt8 := {recorded_term}
def recordedWireRequest : List (List UInt8 × CompilerRecords.Wire) := {requests.wire_request(e['inputs'],names,table)}
def expected : CompilerRecordFunctionExecution.Outcome := {expected}
def expectedWire : Option CompilerRecords.Wire := {wire}
def checks : Bool := {checks}
theorem checked :
    {conjunction} := by
  run_tac
    let value ← unsafe Lean.Meta.evalExpr Bool (Lean.mkConst ``Bool) (Lean.mkConst ``checks)
    unless value do throwError "Concrete record function execution rejected"
  have passed : checks = true := by decide +kernel
  simpa only [checks, Bool.and_eq_true_iff, decide_eq_true_eq, and_assoc] using passed
{theorems}
theorem meaning_preservation : {source_run} = {ir_run} := source_replay.trans ir_replay.symm
{chr(10).join('#print axioms '+n for n in INPUTS)}
end RecordFunctionTranslation
'''


def prove(source,evidence,installation,proof_path,budget,original_inputs=None,original_request=None):
    modules,methods=requirements()
    return native.check_owned_source(installation,modules,methods,INPUTS,render(evidence,source,original_inputs,original_request),proof_path,budget,
        helpers=[*native._helpers(),Path(__file__),Path(syntax.__file__),Path(records.__file__),Path(requests.__file__),Path(syntax.functions.__file__)])
