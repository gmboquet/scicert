"""Source-owned lazy nominal globals and lexical function captures."""
from dataclasses import asdict
from pathlib import Path
from copy import deepcopy
from . import compiler_record_functions as syntax,compiler_record_function_execution as execution
from . import compiler_globals as globals_compiler
records=syntax.records
requests=syntax.record_inputs
native=syntax.native
require=syntax.require
MODULE='SciCert.Language.V1.CompilerRecordGlobals'
INPUTS=['RecordGlobalExecution.'+n for n in ['source_bytes','typed_translation','request_normalization','input_request','serialized_values','source_replay','ir_replay','validator_fuel','meaning_preservation']]


def expression(node,count,visible,names,schemas,callables,globals):
    return syntax.expression(node,count,{**globals,**visible},names,schemas,callables)


def binding(row,count,visible,names,schemas,callables,globals,bound=None):
    f=row['fields'];name=f['name'];native._name_bytes(name)
    syntax.require(name not in visible,'NATIVE_RECORD_GLOBAL_SCOPE','Parameters and local declarations must be unique')
    a,b=expression(f['value'],count,visible,names,schemas,callables,globals)
    ty=bound if bound is not None else records.type_value(f['value']['type'],names)
    src={'name':name,'rhs':a};ir={'name':name,'s':native._span(row),'y':ty,'rhs':b}
    if f['type']is not None:
        ann=records.annotation(f['type'],names);src['annotation']=ann;ir['annotation']={'syntax':ann,'s':native._span(f['type']),'y':ty}
    visible[name]=ty
    return src,ir


def fn(node,sig,count,callables,names,schemas,globals):
    f=node['fields']
    require(not f['generics']and f['effects']in ([],['pure'])and f['body']and f['body'][-1]['kind']=='return'
            and all(row['kind']=='let'for row in f['body'][:-1]),'NATIVE_GRAPH_BODY','Use monomorphic pure functions with immutable locals and a final return')
    name=f['name'];native._name_bytes(name);src={'name':name,'params':[],'result':records.annotation(f['result'],names),'locals':[],'limit':None}
    ir={'name':name,'s':native._span(node),'params':[],'result':src['result'],'result_s':native._span(f['result']),
        'y':sig['result'],'locals':[],'limit':None}
    if f['limit']is not None:
        lim=f['limit'];text=lim['fields'].get('text')
        require(lim['kind']=='number'and type(text)is str and text.isascii()and text.isdecimal()and len(text)<=5
                and 0<=int(text)<=65536,'NATIVE_GRAPH_LIMIT','Native recursive fuel uses a bounded nonnegative literal')
        src['limit']=int(text);ir['limit']={'s':native._span(lim),'n':int(text)}
    visible={}
    for p,(formal,ty)in zip(f['parameters'],sig['params'],strict=True):
        pf=p['fields'];require(pf['name']==formal,'NATIVE_GRAPH_SIGNATURE','Parameter names differ from the callable signature')
        a=records.annotation(pf['type'],names);src['params'].append({'name':formal,'ann':a})
        ir['params'].append({'name':formal,'ann':a,'s':native._span(p),'ann_s':native._span(pf['type']),'y':ty});visible[formal]=ty
    for row in f['body'][:-1]:
        ann=records.annotation(row['fields']['type'],names)if row['fields']['type']is not None else None
        bound=syntax.annotation_type(ann,schemas)if ann is not None else None
        a,b=binding(row,count,visible,names,schemas,callables,globals,bound);src['locals'].append(a);ir['locals'].append(b)
    ret=f['body'][-1];src['ret'],ir['ret']=expression(ret['fields']['value'],count,visible,names,schemas,callables,globals);ir['ret_s']=native._span(ret)
    return src,ir


def prepare(source,inputs=None,limits=None,original_request=None):
    c=syntax.compile_source(source);rows=c['typed_ir'];names={r['fields']['name']for r in rows if r['kind']=='record'}
    syntax.require(type(source)is bytes and source.isascii()and len(source)<=8192 and all(r['kind']in {'record','input','function','let'}for r in rows),'NATIVE_RECORD_GLOBAL_SOURCE','Use bounded standalone concrete schemas, inputs, pure functions and immutable globals')
    ss,irs=records.schema_parts(source,c);schemas={s['name']:s for s in ss}
    defs=[r for r in rows if r['kind']=='function'];ds=[r for r in rows if r['kind']=='let']
    syntax.require(len(defs)<=16 and 1<=len(ds)<=32,'NATIVE_RECORD_GLOBAL_SOURCE','Use at most sixteen pure functions and thirty-two immutable globals')
    globaltypes={r['fields']['name']:records.type_value(c['bindings'][r['fields']['name']],names)for r in ds}
    callables={r['fields']['name']:syntax.signature(r['fields']['name'],c['bindings'][r['fields']['name']],names)for r in defs}
    ins=[];irins=[];inputtypes={};count=[0]
    for r in rows:
        if r['kind']!='input':continue
        f=r['fields'];name=f['name'];a=records.annotation(f['type'],names);t=records.type_value(c['inputs'][name],names)
        ins.append({'name':name,'annotation':a});irins.append({'name':name,'annotation':a,'s':native._span(r),'ann_s':native._span(f['type']),'y':t});inputtypes[name]=t
    syntax.require(len(ins)<=16,'NATIVE_RECORD_GLOBAL_SOURCE','Use at most sixteen exact inputs')
    scope={**inputtypes,**globaltypes};fs=[];irfs=[];declarations=[];irds=[]
    for r in defs:
        a,b=fn(r,callables[r['fields']['name']],count,callables,names,schemas,scope);fs.append(a);irfs.append(b)
    for r in ds:
        a,b=binding(r,count,{},names,schemas,callables,scope,globaltypes[r['fields']['name']]);declarations.append(a);irds.append(b)
    grouped=globals_compiler.groups(fs,declarations)
    for f in irfs:f['group'],f['recursive']=grouped[f['name']]
    order=[{'record':'schema','input':'input','function':'function','let':'binding'}[r['kind']]for r in rows]
    iters={kind:iter(xs)for kind,xs in [('schema',ss),('input',ins),('function',fs),('binding',declarations)]}
    enc={'schema':records.schema_bytes,'input':requests.input_bytes,'function':syntax.fn_bytes,'binding':syntax.binding_bytes}
    original=syntax.arrays.complex_compiler.module_prefix(c['module'],c['version'])+b'\n'.join(enc[kind](next(iters[kind]))for kind in order)
    syntax.require(original==source,'NATIVE_NONCANONICAL_SOURCE','Original global declaration bytes differ from canonical source')
    vals,packet=requests.request_packet(inputs,original_request);lim=native._limits(limits);receipt=native.run_source(source,inputs=vals,limits=lim);diag=receipt['diagnostic']
    syntax.require(not diag or not diag['code'].startswith('INPUT_')and diag['span']is not None and not(diag['code']=='RESOURCE_LIMIT'and receipt['steps']==0),'NATIVE_RECORD_GLOBAL_INPUT','Supply all exact typed inputs within normalization bounds')
    src={'schemas':ss,'inputs':ins,'functions':fs,'declarations':declarations,'order':order}
    target={'schemas':irs,'inputs':irins,'functions':irfs,'declarations':irds}
    return {'format':'scicert-record-global-execution/1','compilation':c,'source':deepcopy(src),'target':deepcopy(target),
        'global_types':[[n,t]for n,t in globaltypes.items()],'inputs':receipt['inputs']or {},'input_request_bytes':packet.decode(),
        'request_values':[{'name':i['name'],'y':i['y'],'value':receipt['inputs'][i['name']]}for i in irins],
        'limits':asdict(lim),'execution':globals_compiler.trace(receipt,irfs,irds),'public_execution_admitted':False}


def requirements():
    modules,methods=execution.requirements();base='SciCert.Language.V1.CompilerGlobals'
    laws=['cyclic_globals_never_lower','cached_global_never_reinitializes','validator_exhaustion_is_distinct','active_group_cannot_renew']
    return [*modules,base,MODULE],[*methods,*[m+'.'+n for m in [base,MODULE]for n in laws]]


def render(e,source,original_inputs=None,original_request=None):
    _,packet=requests.request_packet(original_inputs,original_request)
    # Independent caller bytes are used when supplied, never inferred from a saved result.
    if original_inputs is None and original_request is None:packet=e['input_request_bytes'].encode()
    base=syntax.render_translation(e,source);base=base[:base.index('def checks : Bool')].replace('import '+syntax.MODULE,'import '+MODULE+'\nimport Lean').replace('def checks : Bool','def translationChecks : Bool').replace('maxRecDepth 20000','maxRecDepth 65536')
    table=requests.schema_table({'compilation':e['compilation'],'native_source':e['source'],'native_typed_ir':e['target']});names=[i['name']for i in e['source']['inputs']]
    request='['+','.join('('+records.bytes_term(v['name'])+',⟨'+records.ty(v['y'])+',('+records.logical_payload(v['value'],v['y'],table)+')⟩)'for v in e['request_values'])+']'
    recorded=e['input_request_bytes'].encode('ascii')
    recorded_term='originalRequestBytes'if recorded==packet else str(list(recorded))
    expected='⟨true,'+records.expected(e,table)[1:]
    wire='none'if e['execution']['value']is None else 'some ('+records.wire(e['execution']['value'],table)+')'
    source_run='CompilerRecordGlobals.outcome (CompilerRecordGlobals.sourceProgram schemas executionLimits start order inputs requestValues functions declarations globalTypes)'
    ir_run='CompilerRecordGlobals.outcome (CompilerRecordGlobals.irProgram schemas executionLimits inputs requestValues translation.program)'
    props=[
      '(sourceHeader nameBytes versionBytes = true ∧ (CompilerRecordGlobals.bytes order schemas inputs functions declarations).isSome = true ∧ namedModulePrefix nameBytes versionBytes ++ (CompilerRecordGlobals.bytes order schemas inputs functions declarations).getD [] = originalBytes)',
      '(CompilerRecordGlobals.lowerProgram start order schemas inputs functions declarations globalTypes = some translation)',
      '(CompilerRecordInputs.checkedRequest schemas executionLimits inputs requestValues = some requestValues)',
      '(CompilerRecordInputs.decodeRequestBytes schemas executionLimits inputs originalRequestBytes = some requestValues ∧ originalRequestBytes = recordedRequestBytes ∧ CompilerRecordInputs.serializedRequest schemas requestValues = some recordedWireRequest)',
      '(CompilerRecords.serialized schemas expected.value = expectedWire)',
      '('+source_run+' = expected)','('+ir_run+' = expected)','(expected.validatorValid = true)']
    conjunction=' ∧\n    '.join(props);checks=' &&\n    '.join('decide '+p for p in props)
    pick=lambda i:'checked'+'.2'*i+('.1'if i<len(props)-1 else '')
    theorems='\n'.join('theorem '+n+' : '+p+' := '+pick(i)for i,(n,p)in enumerate(zip(['source_bytes','typed_translation','request_normalization','input_request','serialized_values','source_replay','ir_replay','validator_fuel'],props,strict=True)))
    order='['+','.join('.'+r for r in e['source']['order'])+']'
    return base.replace('namespace RecordFunctionTranslation','namespace RecordGlobalExecution')+f'''
def order : List CompilerRecordGlobals.Row := {order}
def globalTypes : List (List UInt8 × CompilerRecords.Ty) := {records.fields_term(e["global_types"])}
def executionLimits : Limits := {native._lean_limits(e['limits'])}
def requestValues : CompilerRecords.Env := {request}
def originalRequestBytes : List UInt8 := {list(packet)}
def recordedRequestBytes : List UInt8 := {recorded_term}
def recordedWireRequest : List (List UInt8 × CompilerRecords.Wire) := {requests.wire_request(e['inputs'],names,table)}
def expected : CompilerRecordGlobals.Outcome := {expected}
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
end RecordGlobalExecution
'''


def prove(source,evidence,installation,proof_path,budget,original_inputs=None,original_request=None):
    modules,methods=requirements()
    return native.check_owned_source(installation,modules,methods,INPUTS,render(evidence,source,original_inputs,original_request),proof_path,budget,
        helpers=[*native._helpers(),Path(__file__),Path(syntax.__file__),Path(records.__file__),Path(requests.__file__),Path(globals_compiler.__file__)])
