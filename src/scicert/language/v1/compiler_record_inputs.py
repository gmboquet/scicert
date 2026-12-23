"""Original JSON request bytes for source-owned concrete record inputs."""
from copy import deepcopy
from dataclasses import asdict
from pathlib import Path
from hashlib import sha256

from . import compiler_records as records,compiler_inputs as inputs_compiler
from .compiler import canonical,decode_json,decode_value,encode_value

native=records.native
require=records.require
PROFILE='canonical-concrete-record-input-request/1'
MODULE='SciCert.Language.V1.CompilerRecordInputs'
INPUTS=[native.INPUT_NAMESPACE+'.'+n for n in ['source_bytes','typed_translation','request_normalization',
    'input_request','serialized_values','source_replay','ir_replay','meaning_preservation','conclusion']]


def request_packet(inputs,raw=None):
    """Snapshot the supplied exact values once; preserve independent raw bytes."""
    values=inputs_compiler.snapshot(inputs)
    if raw is not None:
        require(type(raw)is bytes and raw.isascii()and 0<len(raw)<=16384,'NATIVE_RECORD_INPUT_PACKET',
                'Use at most 16384 original ASCII JSON request bytes')
        document=decode_json(raw)
        require(type(document)is dict,'NATIVE_RECORD_INPUT_PACKET','The input request must map declared names to tagged exact values')
        supplied={n:decode_value(v)for n,v in document.items()}
        encoded={n:encode_value(v)for n,v in supplied.items()}
        require(canonical(document)==canonical(encoded),'NATIVE_RECORD_INPUT_PACKET',
                'Use canonical tagged exact values from encode_value; JSON key order and whitespace may vary')
        if values is None:values=inputs_compiler.snapshot(supplied)
        else:require(canonical(encoded)==canonical({n:encode_value(v)for n,v in values.items()}),
                     'NATIVE_RECORD_INPUT_PACKET','Supplied values differ from the original request bytes')
    # The independent strict JSON grammar accepts printable ASCII strings.
    # Reject out-of-profile values before generating evidence or decoding bytes.
    def check_strings(item):
        if type(item) is dict:
            for child in item.values():
                check_strings(child)
        elif type(item) is list:
            for child in item:
                check_strings(child)
        elif type(item) is str:
            require(all(32 <= ord(c) <= 126 for c in item), 'NATIVE_RECORD_STRING',
                    'Use printable ASCII strings in the strict native request')

    encoded = {n: encode_value(v) for n, v in (values or {}).items()}
    check_strings(encoded)
    if raw is None:
        raw = canonical(encoded)
    require(len(raw)<=16384,'NATIVE_INPUT_RESOURCE','The exact request exceeds 16384 canonical bytes')
    return values,raw


def input_bytes(row):return b'input '+native._name_bytes(row['name'])+b': '+records.ann_bytes(row['annotation'])+b';'


def prepare(source,compiled,inputs,limits,original_request=None):
    inputs,raw_request=request_packet(inputs,original_request)
    rows=compiled['typed_ir'];phase=0;source_inputs=[];ir_inputs=[]
    names={r['fields']['name']for r in rows if r['kind']=='record'}
    require(all(r['kind']in {'record','input','let'}for r in rows),'NATIVE_RECORD_INPUT_SOURCE',
            'Use concrete record schemas, exact inputs and sequential immutable bindings')
    for row in rows:
        kind=row['kind'];f=row['fields'];current={'record':0,'input':1,'let':2}[kind]
        require(current>=phase,'NATIVE_RECORD_INPUT_ORDER','Put record schemas before exact inputs and immutable bindings')
        phase=current
        if kind!='input':continue
        name=f['name'];ann=records.annotation(f['type'],names);ty=records.type_value(compiled['inputs'][name],names)
        source_inputs.append({'name':name,'annotation':ann})
        ir_inputs.append({'name':name,'s':native._span(row),'ann_s':native._span(f['type']),'annotation':ann,'y':ty})
    require(1<=len(source_inputs)<=16,'NATIVE_RECORD_INPUT_SOURCE','Declare one to sixteen exact inputs')
    seed={r['name']:r['y']for r in ir_inputs}
    ss,irs,ds,irds=records.program_parts(source,compiled,seed)
    raw=records.arrays.complex_compiler.module_prefix(compiled['module'],compiled['version'])+b'\n'.join(
        [*[records.schema_bytes(s)for s in ss],*[input_bytes(i)for i in source_inputs],*[records.binding_bytes(d)for d in ds]])
    require(raw==source,'NATIVE_NONCANONICAL_SOURCE','Original record-input source bytes differ from canonical spelling')
    lim=native._limits(limits);receipt=native.run_source(source,inputs=inputs,limits=lim);diag=receipt['diagnostic']
    require(not diag or not diag['code'].startswith('INPUT_')and diag['span']is not None and not(
        diag['code']=='RESOURCE_LIMIT'and receipt['steps']==0),'NATIVE_RECORD_INPUT_REQUEST',
        'Supply every declared input with exactly matching nominal types, fields, kinds and shapes within normalization limits')
    encoded=receipt['inputs']
    return {'format':native.EVIDENCE_FORMAT,'profile':PROFILE,'source_sha256':compiled['source_sha256'],
        'module_lock_sha256':native.digest(compiled['lock']),'typed_ir_sha256':native.digest(compiled['typed_ir']),
        'execution_plan_sha256':native.digest(compiled['execution_plan']),'compilation_identity':compiled['identity'],
        'source_map':'original-module-and-utf8-byte-spans/1','compilation':compiled,
        'inputs':encoded,'input_request_sha256':native.digest(encoded),'input_request_bytes':raw_request.decode('ascii'),
        'input_request_bytes_sha256':'sha256:'+sha256(raw_request).hexdigest(),
        'native_source':deepcopy({'schemas':ss,'inputs':source_inputs,'declarations':ds}),
        'native_typed_ir':deepcopy({'schemas':irs,'inputs':ir_inputs,'declarations':irds}),
        'request_values':[{'name':i['name'],'y':i['y'],'value':encoded[i['name']]}for i in ir_inputs],
        'limits':asdict(lim),'execution':records.arrays.trace(receipt,irds)}


def requirements():
    modules,methods=records.requirements()
    wire=['SciCert.Wire.'+n for n in ['StrictJson','FormalGrammar','RationalText','GrammarLemmas','ParserSoundness','RecursiveSoundness','ResourceSoundness','Fields']]
    return list(dict.fromkeys([*wire,*modules,MODULE])),[*methods,MODULE+'.mismatched_request_never_admitted',MODULE+'.original_request_document_sound',
        'SciCert.Wire.Fields.rational_has_text_meaning','SciCert.Wire.Fields.decodeBytes_sound']


def schema_table(e):
    c=e['compilation'];src=e['native_source'];ir=e['native_typed_ir'];names={s['name']for s in src['schemas']};table={}
    for index,s in enumerate(src['schemas']):
        fields=records.signature(c['bindings'][s['name']],names)['fields']if s['name']in c['bindings']else[(f['name'],f['y'])for f in ir['schemas'][index]['fields']]
        table[s['name']]={'name':s['name'],'fields':[{'name':f['name'],'y':ty}for f,(_,ty)in zip(s['fields'],fields,strict=True)]}
    return table


def input_term(i,typed=False):
    name=records.bytes_term(i['name']);ann=records.ann(i['annotation'])
    if not typed:return '⟨'+name+','+ann+'⟩'
    return '⟨'+name+','+native._lean_span(i['s'])+','+native._lean_span(i['ann_s'])+','+ann+','+records.ty(i['y'])+'⟩'


def wire_request(values,names,table):
    require(type(values)is dict and set(values)==set(names),'NATIVE_RECORD_INPUT_REQUEST','Input names differ from original declarations')
    return '['+','.join('('+records.bytes_term(n)+',('+records.wire(values[n],table)+'))'for n in names)+']'


def render(e,original_source,original_inputs=None,original_request=None):
    c=e['compilation'];src=e['native_source'];ir=e['native_typed_ir'];table=schema_table(e);names=[i['name']for i in src['inputs']]
    raw=original_source if original_source is not None else records.arrays.complex_compiler.module_prefix(c['module'],c['version'])+b'\n'.join(
        [*[records.schema_bytes(s)for s in src['schemas']],*[input_bytes(i)for i in src['inputs']],*[records.binding_bytes(d)for d in src['declarations']]])
    if original_inputs is None and original_request is None:
        independent=e['input_request_bytes'].encode('ascii')
    else:_,independent=request_packet(original_inputs,original_request)
    expected_wire='none'if e['execution']['value']is None else 'some ('+records.wire(e['execution']['value'],table)+')'
    props=[
      '(sourceHeader nameBytes versionBytes = true ∧ namedModulePrefix nameBytes versionBytes ++ List.flatten (((schemas.map CompilerRecords.Schema.bytes) ++ (inputs.map CompilerRecordInputs.Input.bytes) ++ (declarations.map CompilerRecords.Decl.bytes)).intersperse [10]) = originalBytes)',
      '(CompilerRecordInputs.lowerProgram start schemas inputs declarations = some (schemaIR,inputProgram,instructions))',
      '(CompilerRecordInputs.checkedRequest schemas executionLimits inputs requestValues = some requestValues)',
      '(CompilerRecordInputs.decodeRequestBytes schemas executionLimits inputs originalRequestBytes = some requestValues ∧ recordedRequestBytes = originalRequestBytes ∧ CompilerRecordInputs.serializedRequest schemas requestValues = some recordedWireRequest)',
      '(CompilerRecords.serialized schemas expected.value = expectedWire)',
      '(CompilerRecords.outcome (CompilerRecordInputs.sourceProgram schemas executionLimits bindingStart inputs requestValues declarations) = expected)',
      '(CompilerRecords.outcome (CompilerRecordInputs.irProgram schemas executionLimits inputs requestValues instructions) = expected)',
    ]
    conjunction=' ∧\n    '.join(props);checks=' &&\n    '.join('decide '+p for p in props)
    pick=lambda i:'checked'+'.2'*i+('.1'if i<len(props)-1 else '')
    theorem_names=['source_bytes','typed_translation','request_normalization','input_request','serialized_values','source_replay','ir_replay']
    thms='\n'.join('theorem '+n+' : '+p+' := '+pick(i)for i,(n,p)in enumerate(zip(theorem_names,props,strict=True)))
    request='['+','.join('('+records.bytes_term(v['name'])+',⟨'+records.ty(v['y'])+',('+records.logical_payload(v['value'],v['y'],table)+')⟩)'for v in e['request_values'])+']'
    return f'''import {MODULE}
import Lean
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
namespace {native.INPUT_NAMESPACE}
open SciCert.Language.V1
open CompilerNative

def nameBytes : List UInt8 := {list(c['module'].encode())}
def versionBytes : List UInt8 := {list(c['version'].encode())}
def originalBytes : List UInt8 := {list(raw)}
def schemas : List CompilerRecords.Schema := [{','.join(records.schema_term(s)for s in src['schemas'])}]
def schemaIR : List CompilerRecords.IRSchema := [{','.join(records.schema_term(s,True)for s in ir['schemas'])}]
def inputs : List CompilerRecordInputs.Input := [{','.join(input_term(i)for i in src['inputs'])}]
def inputProgram : List CompilerRecordInputs.IRInput := [{','.join(input_term(i,True)for i in ir['inputs'])}]
def declarations : List CompilerRecords.Decl := [{','.join(records.decl_term(d)for d in src['declarations'])}]
def instructions : List CompilerRecords.IRDecl := [{','.join(records.decl_term(d,True)for d in ir['declarations'])}]
def start : Nat := (namedModulePrefix nameBytes versionBytes).length
def bindingStart : Nat := start+(schemas.map (fun s => s.bytes.length+1)).sum+(CompilerRecordInputs.inputPrefix inputs).length
def executionLimits : Limits := {native._lean_limits(e['limits'])}
def requestValues : CompilerRecords.Env := {request}
def originalRequestBytes : List UInt8 := {list(independent)}
def recordedRequestBytes : List UInt8 := {list(e['input_request_bytes'].encode('ascii'))}
def recordedWireRequest : List (List UInt8 × CompilerRecords.Wire) := {wire_request(e['inputs'],names,table)}
def expected : CompilerRecords.Outcome := {records.expected(e,table)}
def expectedWire : Option CompilerRecords.Wire := {expected_wire}

def checks : Bool :=
    {checks}
theorem checked :
    {conjunction} := by
  run_tac
    let value ← unsafe Lean.Meta.evalExpr Bool (Lean.mkConst ``Bool) (Lean.mkConst ``checks)
    unless value do
      throwError "Native original record input request validation rejected"
  have passed : checks = true := by decide +kernel
  simpa only [checks, Bool.and_eq_true_iff, decide_eq_true_eq, and_assoc] using passed
{thms}
theorem meaning_preservation : CompilerRecords.outcome (CompilerRecordInputs.sourceProgram schemas executionLimits bindingStart inputs requestValues declarations) = CompilerRecords.outcome (CompilerRecordInputs.irProgram schemas executionLimits inputs requestValues instructions) := source_replay.trans ir_replay.symm
theorem conclusion :
    {conjunction} := checked
{chr(10).join('#print axioms '+n for n in INPUTS)}
end {native.INPUT_NAMESPACE}
'''


def prove(source,evidence,installation,proof_path,budget,original_inputs=None,original_request=None):
    modules,methods=requirements()
    return native.check_owned_source(installation,modules,methods,INPUTS,
        render(evidence,source,original_inputs,original_request),proof_path,budget,
        helpers=[*native._helpers(),Path(__file__),Path(records.__file__),Path(inputs_compiler.__file__),
                 Path(records.arrays.__file__),Path(records.arrays.complex_compiler.__file__)])
