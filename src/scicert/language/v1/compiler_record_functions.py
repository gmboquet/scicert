"""Source-bound concrete-record function translation (execution not admitted yet)."""
from copy import deepcopy
from pathlib import Path

from . import compiler_records as records,compiler_record_inputs as record_inputs
from . import compiler_functions as functions
from .compiler import compile_source

native=records.native
arrays=records.arrays
require=records.require
MODULE='SciCert.Language.V1.CompilerRecordFunctions'
FORMAT='scicert-concrete-record-function-translation/1'
INPUTS=['RecordFunctionTranslation.'+n for n in ['source_bytes','typed_translation']]


def signature(name,value,names):
    sig=records.signature(value,names)
    require(sig['effects']==['pure'],'NATIVE_RECORD_FUNCTION_EFFECT','Use monomorphic pure function signatures')
    return {'name':name,'params':sig['fields'],'result':sig['result']}


def encode(e):
    k=e['k']
    if k=='base':return arrays.encode(e['a'])
    if k=='name':return native._name_bytes(e['v'])
    if k=='invoke':return native._name_bytes(e['callee'])+b'('+b', '.join((native._name_bytes(n)+b'='if n is not None else b'')+encode(a)for n,a in zip(e['labels'],e['args'],strict=True))+b')'
    if k=='construct':return native._name_bytes(e['name'])+b'('+b', '.join((native._name_bytes(n)+b'='if n is not None else b'')+encode(a)for n,a in zip(e['labels'],e['args'],strict=True))+b')'
    if k=='field':return encode(e['a'])+b'.'+native._name_bytes(e['name'])
    if k=='affine':return e['op'].encode()+b'('+encode(e['a'])+b', "'+e['chart'].encode()+b'"'+(b', "'+e['origin'].encode()+b'"'if e['op']=='affine_point'else b'')+b')'
    if k=='array':return b'['+b', '.join(encode(x)for x in e['items'])+b']'
    if k=='index':return encode(e['a'])+b'['+b', '.join(encode(x)for x in e['indices'])+b']'
    if k=='builtin':return e['op'].encode()+b'('+b', '.join(encode(x)for x in e['args'])+b')'
    if k=='un':return b'('+e['op'].encode()+(b' 'if e['op']=='not'else b'')+encode(e['a'])+b')'
    if k=='bin':
        op=e['op'].encode();op=b' '+op+b' 'if e['op']in {'and','or'}else op
        return b'('+encode(e['l'])+op+encode(e['r'])+b')'
    return b'(if '+encode(e['c'])+b' then '+encode(e['t'])+b' else '+encode(e['o'])+b')'


def expression(node,count,visible,names,schemas,callables):
    previous=set(visible);base_names={n for n,t in visible.items()if 'base'in t};atom_names={n for n in base_names if 'atom'in visible[n]['base']};scalar_names={n for n in atom_names if 'scalar'in visible[n]['base']['atom']}
    k,f=node['kind'],node['fields']
    if k in {'number','bool','quantity'}:
        source,ir=arrays.expression(node,count,base_names,atom_names,scalar_names)
        return {'k':'base','a':source},{'k':'base','s':native._span(node),'y':records.type_value(node['type'],names),'a':ir}
    count[0]+=1;require(count[0]<=native.MAX_EXPRESSION_NODES,'NATIVE_RESOURCE_LIMIT','Record expression budget exhausted')
    s=native._span(node);ty=records.type_value(node['type'],names)
    def pair(tag,**items):return {'k':tag,**items},{'k':tag,'s':s,'y':ty,**items}
    def child(x):return expression(x,count,visible,names,schemas,callables)
    if k=='name':
        require(f['name']in previous,'NATIVE_NAME_SCOPE','Use preceding immutable record/base bindings')
        return pair('name',v=f['name'])
    if k=='field':
        a,b=child(f['value']);owner=records.type_value(f['value']['type'],names)
        require('record'in owner,'NATIVE_RECORD_FIELD','Field access requires a source-owned concrete record')
        fields=schemas[owner['record']]['fields'];index=next(i for i,v in enumerate(fields)if v['name']==f['name'])
        return {'k':'field','name':f['name'],'a':a},{'k':'field','s':s,'y':ty,'name':f['name'],'index':index,'a':b}
    if k=='call':
        callee=f['callee'];name=callee['fields'].get('name');args=f['arguments']
        require(callee['kind']=='name','NATIVE_RECORD_CALL','Use direct concrete constructors or exact intrinsics')
        if name in callables:
            require(name not in visible,'NATIVE_RECORD_FUNCTION_SCOPE','Use an unshadowed direct source function')
            sig=signature(name,callee['type'],names);labels=[a['fields']['name']for a in args]
            for label in labels:
                if label is not None:native._name_bytes(label)
            pairs=[child(a['fields']['value'])for a in args]
            return {'k':'invoke','callee':name,'labels':labels,'args':[a for a,_ in pairs]}, {'k':'invoke','s':s,'y':ty,'signature':sig,'labels':labels,'callee_s':native._span(callee),'arg_s':[native._span(a)for a in args],'args':[b for _,b in pairs]}
        if name in names:
            sig=records.signature(callee['type'],names);labels=[a['fields']['name']for a in args]
            params=[n for n,_ in sig['fields']];positions=[params.index(label)if label is not None else i for i,label in enumerate(labels)]
            pairs=[child(a['fields']['value'])for a in args]
            return {'k':'construct','name':name,'labels':labels,'args':[a for a,_ in pairs]}, {'k':'construct','s':s,'y':ty,'name':name,'labels':labels,'args':[b for _,b in pairs],'callee_s':native._span(callee),'argument_spans':[native._span(a)for a in args],'positions':positions,'signature':sig}
        require(all(a['fields']['name']is None for a in args),'NATIVE_RECORD_CALL','Intrinsics use positional arguments')
        if name in {'affine_point','point_coordinate'}:
            arity=3 if name=='affine_point'else 2;require(len(args)==arity,'NATIVE_RECORD_CALL','Invalid point intrinsic arity')
            literals=[a['fields']['value']for a in args[1:]]
            require(all(v['kind']=='string'for v in literals),'NATIVE_RECORD_CALL','Point chart/origin arguments must be literal strings')
            meta={'op':name,'chart':literals[0]['fields']['value']};native._lean_chart(meta['chart'])
            if name=='affine_point':meta['origin']=literals[1]['fields']['value'];native._origin_bytes(meta['origin'])
            a,b=child(args[0]['fields']['value'])
            return {'k':'affine','a':a,**meta},{'k':'affine','s':s,'y':ty,'a':b,'sites':[native._span(callee),*[native._span(v)for v in literals]],**meta}
        require(name in arrays.OPS|arrays.complex_compiler.OPS.keys(),'NATIVE_RECORD_CALL','Unsupported record call')
        pairs=[child(a['fields']['value'])for a in args]
        return {'k':'builtin','op':name,'args':[a for a,_ in pairs]},{'k':'builtin','s':s,'y':ty,'op':name,'callee_s':native._span(callee),'args':[b for _,b in pairs]}
    if k=='array':
        pairs=[child(x)for x in f['items']]
        return {'k':'array','items':[a for a,_ in pairs]},{'k':'array','s':s,'y':ty,'items':[b for _,b in pairs]}
    if k=='index':
        a,b=child(f['value']);pairs=[child(x)for x in f['indices']]
        return {'k':'index','a':a,'indices':[x for x,_ in pairs]},{'k':'index','s':s,'y':ty,'a':b,'indices':[x for _,x in pairs]}
    fields={'unary':['operand'],'binary':['left','right'],'conditional':['condition','then','otherwise']}.get(k)
    require(fields is not None,'NATIVE_RECORD_EXPRESSION','Use concrete record construction, fields and admitted exact expressions')
    keys={'unary':['a'],'binary':['l','r'],'conditional':['c','t','o']}[k];src,ir=pair({'unary':'un','binary':'bin','conditional':'if'}[k])
    if k!='conditional':src['op']=ir['op']=f['op']
    for key,field in zip(keys,fields,strict=True):src[key],ir[key]=child(f[field])
    return src,ir


def annotation_type(a,schemas):
    if a == {'string': True}: return {'string': True}
    if 'record'in a:
        name=a['record']
        return {'record':name,'fields':[[f['name'],annotation_type(f['annotation'],schemas)]for f in schemas[name]['fields']]}
    if 'record_array'in a:
        v=a['record_array'];return {'record_array':{'element':annotation_type(v['element'],schemas),'shape':v['shape']or None}}
    return {'base':functions.annotation_type(a['base'])}


def binding(row,count,visible,names,schemas,callables,bound=None):
    f=row['fields'];name=f['name'];native._name_bytes(name)
    require(name not in visible,'NATIVE_RECORD_FUNCTION_SCOPE','Parameters and immutable locals must be unique')
    a,b=expression(f['value'],count,visible,names,schemas,callables)
    ty=bound if bound is not None else records.type_value(f['value']['type'],names)
    src={'name':name,'rhs':a};ir={'name':name,'s':native._span(row),'y':ty,'rhs':b}
    if f['type']is not None:
        ann=records.annotation(f['type'],names);src['annotation']=ann;ir['annotation']={'syntax':ann,'s':native._span(f['type']),'y':ty}
    visible[name]=ty
    return src,ir


def fn(node,sig,count,callables,names,schemas):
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
        bound=annotation_type(ann,schemas)if ann is not None else None
        a,b=binding(row,count,visible,names,schemas,callables,bound);src['locals'].append(a);ir['locals'].append(b)
    ret=f['body'][-1];src['ret'],ir['ret']=expression(ret['fields']['value'],count,visible,names,schemas,callables);ir['ret_s']=native._span(ret)
    return src,ir


def binding_bytes(d):return b'let '+native._name_bytes(d['name'])+(b': '+records.ann_bytes(d['annotation'])if 'annotation'in d else b'')+b' = '+encode(d['rhs'])+b';'


def fn_bytes(f):
    params=b', '.join(native._name_bytes(p['name'])+b': '+records.ann_bytes(p['ann'])for p in f['params'])
    limit=b''if f['limit']is None else b' limit('+str(f['limit']).encode()+b')'
    return b'fn '+native._name_bytes(f['name'])+b'('+params+b') -> '+records.ann_bytes(f['result'])+limit+b' { '+b''.join(binding_bytes(d)+b' 'for d in f['locals'])+b'return '+encode(f['ret'])+b'; }'


def prepare_translation(source,compiled=None):
    """Internal development evidence, with no execution or certificate authority."""
    compiled=compile_source(source)if compiled is None else compiled
    require(type(source)is bytes and source.isascii()and len(source)<=native.MAX_SOURCE_BYTES,
            'NATIVE_RECORD_FUNCTION_SOURCE','Use bounded original ASCII source')
    rows=compiled['typed_ir'];names={r['fields']['name']for r in rows if r['kind']=='record'}
    phase=0
    for row in rows:
        require(row['kind']in {'record','input','function','let'},'NATIVE_RECORD_FUNCTION_SOURCE','Use concrete records, optional inputs, pure functions and immutable globals')
        current={'record':0,'input':1,'function':2,'let':3}[row['kind']]
        require(current>=phase,'NATIVE_RECORD_FUNCTION_ORDER','Put schemas before inputs, functions and global bindings');phase=current
    ss,irs=records.schema_parts(source,compiled);schemas={s['name']:s for s in ss}
    defs=[r for r in rows if r['kind']=='function'];globals_=[r for r in rows if r['kind']=='let']
    require(1<=len(defs)<=16 and 1<=len(globals_)<=32,'NATIVE_RECORD_FUNCTION_SOURCE','Use at most sixteen functions and thirty-two global bindings')
    callables={r['fields']['name']:signature(r['fields']['name'],compiled['bindings'][r['fields']['name']],names)for r in defs}
    ins=[];irins=[];visible={};count=[0]
    for row in rows:
        if row['kind']!='input':continue
        f=row['fields'];name=f['name'];ann=records.annotation(f['type'],names);ty=records.type_value(compiled['inputs'][name],names)
        ins.append({'name':name,'annotation':ann});irins.append({'name':name,'annotation':ann,'s':native._span(row),'ann_s':native._span(f['type']),'y':ty});visible[name]=ty
    require(len(ins)<=16,'NATIVE_RECORD_FUNCTION_SOURCE','Use at most sixteen exact inputs')
    srcfs=[];irfs=[]
    for row in defs:
        a,b=fn(row,callables[row['fields']['name']],count,callables,names,schemas);srcfs.append(a);irfs.append(b)
    for f in irfs:f['group'],f['recursive']=functions.groups(srcfs)[f['name']]
    srcds=[];irds=[]
    for row in globals_:
        a,b=binding(row,count,visible,names,schemas,callables,records.type_value(compiled['bindings'][row['fields']['name']],names));srcds.append(a);irds.append(b)
    require(srcds[-1]['name']=='result'and all(d['name']!='result'for d in srcds[:-1]),'NATIVE_RECORD_FUNCTION_RESULT','End with an immutable result binding')
    raw=arrays.complex_compiler.module_prefix(compiled['module'],compiled['version'])+b'\n'.join([*[records.schema_bytes(s)for s in ss],*[record_inputs.input_bytes(i)for i in ins],*[fn_bytes(f)for f in srcfs],*[binding_bytes(d)for d in srcds]])
    require(raw==source,'NATIVE_NONCANONICAL_SOURCE','Original bytes differ from canonical record function spelling')
    return {'format':FORMAT,'compilation':compiled,'source':deepcopy({'schemas':ss,'inputs':ins,'functions':srcfs,'declarations':srcds}),'target':deepcopy({'schemas':irs,'inputs':irins,'functions':irfs,'declarations':irds}),'execution_preservation_established':False}


def sig_term(sig):
    return '⟨'+records.bytes_term(sig['name'])+','+records.fields_term(sig['params'])+','+records.ty(sig['result'])+'⟩'


def term(e,typed=False):
    k=e['k'];recur=lambda x:'('+term(x,typed)+')'
    if not typed:
        if k=='invoke':return '.invoke '+records.bytes_term(e['callee'])+' '+records.labels_term(e['labels'])+' ['+','.join(recur(x)for x in e['args'])+']'
        if k=='base':return '.base ('+arrays.term(e['a'])+')'
        if k=='name':return '.name '+records.bytes_term(e['v'])
        if k=='construct':return '.construct '+records.bytes_term(e['name'])+' '+records.labels_term(e['labels'])+' ['+','.join(recur(x)for x in e['args'])+']'
        if k=='field':return '.field '+recur(e['a'])+' '+records.bytes_term(e['name'])
        if k=='affine':return '.affine '+native._point_op(e)+' '+recur(e['a'])
        if k=='array':return '.array ['+','.join(recur(x)for x in e['items'])+']'
        if k=='index':return '.index '+recur(e['a'])+' ['+','.join(recur(x)for x in e['indices'])+']'
        if k=='builtin':return '.builtin '+arrays.op(e['op'])+' ['+','.join(recur(x)for x in e['args'])+']'
        if k=='un':return '.unary '+arrays.complex_compiler.unary_op(e['op'])+' '+recur(e['a'])
        if k=='bin':return '.binary '+arrays.complex_compiler.binary_op(e['op'])+' '+recur(e['l'])+' '+recur(e['r'])
        return '.conditional '+recur(e['c'])+' '+recur(e['t'])+' '+recur(e['o'])
    children=[]
    if k=='invoke':op='.invoke '+native._lean_span(e['callee_s'])+' ('+sig_term(e['signature'])+') '+records.labels_term(e['labels'])+' ['+','.join(native._lean_span(s)for s in e['arg_s'])+']';children=e['args']
    elif k=='base':op='.base ('+arrays.term(e['a'],True)+')'
    elif k=='name':op='.name '+records.bytes_term(e['v'])
    elif k=='construct':
        sig=e['signature'];op='.construct '+records.bytes_term(e['name'])+' '+native._lean_span(e['callee_s'])+' '+records.labels_term(e['labels'])+' ['+','.join(native._lean_span(v)for v in e['argument_spans'])+'] '+str(e['positions'])+' '+records.fields_term(sig['fields'])+' '+records.ty(sig['result'])+' '+records.effects_term(sig['effects']);children=e['args']
    elif k=='field':op='.field '+records.bytes_term(e['name'])+' '+str(e['index']);children=[e['a']]
    elif k=='affine':
        callee,*strings=[native._lean_span(v)for v in e['sites']];op='.affine '+native._point_op(e)+' ⟨'+callee+',['+','.join(strings)+']⟩';children=[e['a']]
    elif k=='array':op='.array';children=e['items']
    elif k=='index':op='.index';children=[e['a'],*e['indices']]
    elif k=='builtin':op='.builtin '+arrays.op(e['op'])+' '+native._lean_span(e['callee_s']);children=e['args']
    elif k=='un':op='.unary '+arrays.complex_compiler.unary_op(e['op']);children=[e['a']]
    elif k=='bin':op='.binary '+arrays.complex_compiler.binary_op(e['op']);children=[e['l'],e['r']]
    else:op='.conditional';children=[e['c'],e['t'],e['o']]
    return '.node '+native._lean_span(e['s'])+' '+records.ty(e['y'])+' ('+op+') ['+','.join(recur(x)for x in children)+']'


def decl_term(d,typed=False):
    name=str(list(native._name_bytes(d['name'])))
    if not typed:return f"⟨{name},({term(d['rhs'])}),"+('some '+records.ann(d['annotation'])if 'annotation'in d else 'none')+'⟩'
    a=d.get('annotation');mark='none'if a is None else f"some ({native._lean_span(a['s'])},{records.ann(a['syntax'])},{records.ty(a['y'])})"
    return f"⟨{name},{native._lean_span(d['s'])},{records.ty(d['y'])},({term(d['rhs'],True)}),{mark}⟩"


def fn_term(f,typed=False):
    name=str(list(native._name_bytes(f['name'])))
    if not typed:
        params='['+','.join('⟨'+str(list(native._name_bytes(p['name'])))+','+records.ann(p['ann'])+'⟩'for p in f['params'])+']'
        lim='none'if f['limit']is None else 'some '+str(f['limit'])
        return f"⟨{name},{params},{records.ann(f['result'])},{lim},[{','.join(decl_term(d)for d in f['locals'])}],({term(f['ret'])})⟩"
    params='['+','.join('⟨'+str(list(native._name_bytes(p['name'])))+','+native._lean_span(p['s'])+','+native._lean_span(p['ann_s'])+','+records.ann(p['ann'])+','+records.ty(p['y'])+'⟩'for p in f['params'])+']'
    lim='none'if f['limit']is None else 'some ('+native._lean_span(f['limit']['s'])+','+str(f['limit']['n'])+')'
    group='['+','.join(str(list(native._name_bytes(n)))for n in f['group'])+']'
    return (f"⟨{name},{native._lean_span(f['s'])},{params},{native._lean_span(f['result_s'])},{records.ann(f['result'])},"
            f"{records.ty(f['y'])},{lim},[{','.join(decl_term(d,True)for d in f['locals'])}],{native._lean_span(f['ret_s'])},"
            f"({term(f['ret'],True)}),{group},{str(f['recursive']).lower()}⟩")


def requirements():
    modules,methods=record_inputs.requirements()
    return [*modules,MODULE],[*methods,MODULE+'.shadowed_function_never_lowers',MODULE+'.unknown_function_never_lowers']


def render_translation(e,original_source):
    """Check both original bytes and complete typed translation independently."""
    c=e['compilation'];src=e['source'];ir=e['target']
    return f'''import {MODULE}
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
namespace RecordFunctionTranslation
open SciCert.Language.V1
open CompilerNative
open CompilerRecordFunctions

def nameBytes : List UInt8 := {list(c['module'].encode())}
def versionBytes : List UInt8 := {list(c['version'].encode())}
def originalBytes : List UInt8 := {list(original_source)}
def schemas : List CompilerRecords.Schema := [{','.join(records.schema_term(s)for s in src['schemas'])}]
def inputs : List CompilerRecordInputs.Input := [{','.join(record_inputs.input_term(i)for i in src['inputs'])}]
def functions : List CompilerRecordFunctions.Fn := [{','.join(fn_term(f)for f in src['functions'])}]
def declarations : List CompilerRecordFunctions.Decl := [{','.join(decl_term(d)for d in src['declarations'])}]
def translation : CompilerRecordFunctions.Translation := ⟨[{','.join(records.schema_term(s,True)for s in ir['schemas'])}],[{','.join(record_inputs.input_term(i,True)for i in ir['inputs'])}],⟨[{','.join(fn_term(f,True)for f in ir['functions'])}],[{','.join(decl_term(d,True)for d in ir['declarations'])}]⟩⟩
def start : Nat := (namedModulePrefix nameBytes versionBytes).length
def checks : Bool := decide (sourceHeader nameBytes versionBytes = true ∧
    namedModulePrefix nameBytes versionBytes ++ List.flatten (((schemas.map CompilerRecords.Schema.bytes) ++
    (inputs.map CompilerRecordInputs.Input.bytes) ++ (functions.map CompilerRecordFunctions.Fn.bytes) ++
    (declarations.map CompilerRecordFunctions.Decl.bytes)).intersperse [10]) = originalBytes) &&
    decide (CompilerRecordFunctions.lowerProgram start schemas inputs functions declarations = some translation)

theorem checked :
    (sourceHeader nameBytes versionBytes = true ∧ namedModulePrefix nameBytes versionBytes ++
    List.flatten (((schemas.map CompilerRecords.Schema.bytes) ++ (inputs.map CompilerRecordInputs.Input.bytes) ++
    (functions.map CompilerRecordFunctions.Fn.bytes) ++ (declarations.map CompilerRecordFunctions.Decl.bytes)).intersperse [10]) = originalBytes) ∧
    CompilerRecordFunctions.lowerProgram start schemas inputs functions declarations = some translation := by
  run_tac
    let value ← unsafe Lean.Meta.evalExpr Bool (Lean.mkConst ``Bool) (Lean.mkConst ``checks)
    unless value do throwError "Concrete record function translation rejected"
  have passed : checks = true := by decide +kernel
  simpa only [checks, Bool.and_eq_true_iff, decide_eq_true_eq] using passed

theorem source_bytes : sourceHeader nameBytes versionBytes = true ∧ namedModulePrefix nameBytes versionBytes ++
    List.flatten (((schemas.map CompilerRecords.Schema.bytes) ++ (inputs.map CompilerRecordInputs.Input.bytes) ++
    (functions.map CompilerRecordFunctions.Fn.bytes) ++ (declarations.map CompilerRecordFunctions.Decl.bytes)).intersperse [10]) = originalBytes := checked.1
theorem typed_translation : CompilerRecordFunctions.lowerProgram start schemas inputs functions declarations = some translation := checked.2
{chr(10).join('#print axioms '+n for n in INPUTS)}
end RecordFunctionTranslation
'''


def prove_translation(source,evidence,installation,proof_path,budget):
    modules,methods=requirements()
    return native.check_owned_source(installation,modules,methods,INPUTS,
        render_translation(evidence,source),proof_path,budget,
        helpers=[*native._helpers(),Path(__file__),Path(records.__file__),Path(record_inputs.__file__),
                 Path(functions.__file__),Path(arrays.__file__)])
