"""Original-byte native array shapes, indexing and exact reductions."""
from dataclasses import asdict
from pathlib import Path

from . import compiler_native as native,compiler_complex as complex_compiler

PROFILE='canonical-closed-exact-array-bindings/1'
MODULE='SciCert.Language.V1.CompilerArrays'
MEANING='SciCert.Language.V1.ArrayMeaning'
LAWS=[MEANING+'.'+n for n in ['finite_sum','reference_displacements','affine_mean']]
INPUTS=[native.INPUT_NAMESPACE+'.'+name for name in ['source_bytes','typed_translation','source_replay','ir_replay','serialized_values','meaning_preservation','conclusion']]
OPS={'range','len','sum','mean','min','max','abs'}
require=complex_compiler.require


def requested(value):
    if isinstance(value,dict):return (value.get('name')=='Array' or value.get('kind') in {'array','index'}
            or value.get('kind')=='call' and value.get('fields',{}).get('callee',{}).get('fields',{}).get('name') in OPS
            or any(requested(v)for v in value.values()))
    return isinstance(value,(list,tuple))and any(requested(v)for v in value)


def type_value(t):
    if t.get('name')!='Array':return {'atom':complex_compiler.type_value(t)}
    args=t['arguments'];require(len(args)==2,'NATIVE_ARRAY_TYPE','Expected an element and shape')
    shape=args[1]
    require(shape is None or type(shape)is list and 1<=len(shape)<=64 and all(type(n)is int and 0<=n<=65536 for n in shape),
            'NATIVE_ARRAY_TYPE','Use bounded finite shapes or a one-dimensional dynamic array')
    return {'array':{'element':complex_compiler.type_value(args[0]),'shape':shape}}


def annotation(node):
    f=node['fields']
    if f['name']!='Array':return {'atom':complex_compiler.annotation(node)}
    args=f['args'];shape=args[1]if len(args)==2 and isinstance(args[1],list)else args[1:]
    require(args and isinstance(args[0],dict)and len(args)<=2 and all(type(n)is int and 0<=n<=65536 for n in shape),
                           'NATIVE_ARRAY_TYPE','Use concrete exact array annotations')
    return {'array':{'element':complex_compiler.annotation(args[0]),'shape':shape}}


def annotation_bytes(a):
    if a is None:return b''
    if 'atom'in a:return complex_compiler.annotation_bytes(a['atom'])
    v=a['array'];shape=v['shape']
    sizes=b''.join(b','+str(n).encode()for n in shape)if len(shape)<=1 else b',['+b','.join(str(n).encode()for n in shape)+b']'
    return b': Array<'+complex_compiler.annotation_bytes(v['element'])[2:]+sizes+b'>'


def expression(node,count,previous,atom_names,scalar_names):
    if not requested(node):
        source,ir=complex_compiler.expression(node,count,atom_names,scalar_names)
        return {'k':'base','a':source},{'k':'base','a':ir}
    count[0]+=1;require(count[0]<=native.MAX_EXPRESSION_NODES,'NATIVE_RESOURCE_LIMIT','Array expression budget exhausted')
    k,f=node['kind'],node['fields'];s=native._span(node);t=type_value(node['type'])
    def child(x):return expression(x,count,previous,atom_names,scalar_names)
    if k=='name':
        require(f['name']in previous,'NATIVE_NAME_SCOPE','Use preceding immutable names')
        return {'k':'name','v':f['name']},{'k':'name','s':s,'y':t,'v':f['name']}
    if k=='array':
        pairs=[child(x)for x in f['items']]
        return {'k':'array','items':[x for x,_ in pairs]},{'k':'array','s':s,'y':t,'items':[x for _,x in pairs]}
    if k=='index':
        a,b=child(f['value']);pairs=[child(x)for x in f['indices']]
        return {'k':'index','a':a,'indices':[x for x,_ in pairs]},{'k':'index','s':s,'y':t,'a':b,'indices':[x for _,x in pairs]}
    if k=='call':
        callee=f['callee'];name=callee['fields'].get('name')
        require(callee['kind']=='name'and name in OPS|complex_compiler.OPS.keys(),'NATIVE_ARRAY_CALL','Use admitted exact reduction or complex intrinsics')
        require(all(a['fields']['name']is None for a in f['arguments']),'NATIVE_ARRAY_CALL','Use positional intrinsic arguments')
        pairs=[child(a['fields']['value'])for a in f['arguments']]
        return {'k':'builtin','op':name,'args':[x for x,_ in pairs]},{'k':'builtin','s':s,'y':t,'callee_s':native._span(callee),'op':name,'args':[x for _,x in pairs]}
    fields={'unary':['operand'],'binary':['left','right'],'conditional':['condition','then','otherwise']}.get(k)
    require(fields is not None,'NATIVE_ARRAY_CONSTRUCT','Use immutable array expressions, indexing and exact reductions')
    keys={'unary':['a'],'binary':['l','r'],'conditional':['c','t','o']}[k]
    src={'k':{'unary':'un','binary':'bin','conditional':'if'}[k]};ir={**src,'s':s,'y':t}
    if k!='conditional':src['op']=f['op'];ir['op']=f['op']
    for key,field in zip(keys,fields):src[key],ir[key]=child(f[field])
    return src,ir


def encode(e):
    k=e['k']
    if k=='base':return complex_compiler.encode(e['a'])
    if k=='name':return native._name_bytes(e['v'])
    if k=='array':return b'['+b', '.join(encode(x)for x in e['items'])+b']'
    if k=='index':return encode(e['a'])+b'['+b', '.join(encode(x)for x in e['indices'])+b']'
    if k=='builtin':return e['op'].encode()+b'('+b', '.join(encode(x)for x in e['args'])+b')'
    if k=='un':return b'('+e['op'].encode()+(b' 'if e['op']=='not'else b'')+encode(e['a'])+b')'
    if k=='bin':
        op=e['op'].encode();op=b' '+op+b' 'if e['op']in {'and','or'}else op
        return b'('+encode(e['l'])+op+encode(e['r'])+b')'
    return b'(if '+encode(e['c'])+b' then '+encode(e['t'])+b' else '+encode(e['o'])+b')'


def prepare(source,dependencies,module_lock,compiled,limits):
    require(not dependencies and module_lock is None,'NATIVE_ARRAY_MODULE','Imported/function array graphs need their own preservation proofs')
    require(type(source)is bytes and source.isascii()and len(source)<=native.MAX_SOURCE_BYTES,'NATIVE_RESOURCE_LIMIT','Use bounded ASCII source')
    rows=compiled['typed_ir'];require(not compiled['inputs']and 1<=len(rows)<=32,'NATIVE_ARRAY_MODULE','Use at most 32 closed immutable bindings')
    src,ir,spellings=[],[],[];previous=set();atoms=set();scalars=set();count=[0]
    for row in rows:
        require(row['kind']=='let','NATIVE_ARRAY_MODULE','Native arrays currently admit closed immutable bindings')
        f=row['fields'];name=f['name'];native._name_bytes(name)
        require(name not in previous,'NATIVE_NAME_SCOPE','Duplicate native binding')
        a,b=expression(f['value'],count,previous,atoms,scalars);mark=annotation(f['type'])if f['type']is not None else None
        sr={'name':name,'rhs':a};tr={'name':name,'s':native._span(row),'y':type_value(compiled['bindings'][name]),'rhs':b}
        if mark is not None:sr['annotation']=mark;tr['annotation']={'syntax':mark,'s':native._span(f['type']),'y':tr['y']}
        src.append(sr);ir.append(tr);previous.add(name)
        if 'atom'in tr['y']:
            atoms.add(name)
            if 'scalar'in tr['y']['atom']:scalars.add(name)
        spellings.append(b'let '+native._name_bytes(name)+annotation_bytes(mark)+b' = '+encode(a)+b';')
    require(src[-1]['name']=='result'and all(d['name']!='result'for d in src[:-1]),'NATIVE_ARRAY_RESULT','End with result')
    raw=complex_compiler.module_prefix(compiled['module'],compiled['version'])+b'\n'.join(spellings)
    require(raw==source,'NATIVE_NONCANONICAL_SOURCE','Original bytes differ from the native array spelling')
    execution_limits=native._limits(limits);receipt=native.run_source(source,limits=execution_limits)
    return {'format':native.EVIDENCE_FORMAT,'profile':PROFILE,'source_sha256':compiled['source_sha256'],
            'module_lock_sha256':native.digest(compiled['lock']),'typed_ir_sha256':native.digest(compiled['typed_ir']),
            'execution_plan_sha256':native.digest(compiled['execution_plan']),'compilation_identity':compiled['identity'],
            'source_map':'original-module-and-utf8-byte-spans/1','compilation':compiled,
            'native_source':{'k':'array_bindings','declarations':src},'native_typed_ir':{'declarations':ir},
            'limits':asdict(execution_limits),'execution':trace(receipt,ir)}


def trace(receipt,decls):
    # Array-valued children live in lists, unlike the scalar-only native trees.
    spans={};bindings={}
    def visit(x):
        if isinstance(x,dict):
            if 'k'in x and 's'in x:spans[x['s'][0]]=x['s']
            for v in x.values():visit(v)
        elif isinstance(x,list):
            for v in x:visit(v)
    for d in decls:visit(d['rhs']);bindings[d['name'],d['s'][0]]=d['s']
    events=[]
    for event in receipt['trace']:
        start=event['source_start']
        if event['event']=='binding'and (event['name'],start)in bindings:events.append({'event':'binding','span':bindings[event['name'],start]})
        elif event['event']=='branch'and start in spans:events.append({'event':'branch','span':spans[start],'selected':event['selected']=='then'})
        else:raise native._native_error('NATIVE_ARRAY_TRACE','Unbound array execution event')
    diag=receipt['diagnostic'];require(not diag or diag['code']in native.SUPPORTED_CODES,'NATIVE_ARRAY_FAILURE','Unsupported array failure')
    return {'status':receipt['outcome'],'code':diag['code']if diag else None,'value':receipt['value'],
            'steps':receipt['steps'],'trace':events,'failure_span':[diag['span']['start'],diag['span']['end']]if diag else None}


def ty(t):
    if 'atom'in t:return '(.atom '+complex_compiler.ty(t['atom'])+')'
    a=t['array'];shape='none'if a['shape']is None else '(some '+str(a['shape'])+')'
    return '(.array '+complex_compiler.ty(a['element'])+' '+shape+')'


def ann(a):
    if 'atom'in a:return '(.atom '+complex_compiler.ann(a['atom'])+')'
    a=a['array'];return '(.array '+complex_compiler.ann(a['element'])+' '+str(a['shape'])+')'


def op(name):
    return '.'+name if name in OPS else '(.complex .'+complex_compiler.OPS[name]+')'


def term(e,typed=False):
    k=e['k'];prefix=native._lean_span(e['s'])+' '+ty(e['y'])+' 'if typed and 's'in e else ''
    recur=lambda x:term(x,typed)
    if k=='base':return '.base ('+complex_compiler.term(e['a'],typed)+')'
    if k=='name':return '.name '+prefix+str(list(native._name_bytes(e['v'])))
    if k=='array':return '.array '+prefix+'['+','.join('('+recur(x)+')'for x in e['items'])+']'
    if k=='index':return '.index '+prefix+'('+recur(e['a'])+') ['+','.join('('+recur(x)+')'for x in e['indices'])+']'
    if k=='builtin':return '.builtin '+prefix+(native._lean_span(e['callee_s'])+' 'if typed else '')+op(e['op'])+' ['+','.join('('+recur(x)+')'for x in e['args'])+']'
    if k=='un':return '.unary '+prefix+complex_compiler.unary_op(e['op'])+' ('+recur(e['a'])+')'
    if k=='bin':return '.binary '+prefix+complex_compiler.binary_op(e['op'])+' ('+recur(e['l'])+') ('+recur(e['r'])+')'
    return '.conditional '+prefix+' ('+recur(e['c'])+') ('+recur(e['t'])+') ('+recur(e['o'])+')'


def decl(d,typed=False):
    name=str(list(native._name_bytes(d['name'])))
    if not typed:return f"⟨{name},({term(d['rhs'])}),"+('some '+ann(d['annotation'])if 'annotation'in d else 'none')+'⟩'
    a=d.get('annotation');mark='none'if a is None else f"some ({native._lean_span(a['s'])},{ann(a['syntax'])},{ty(a['y'])})"
    return f"⟨{name},{native._lean_span(d['s'])},{ty(d['y'])},({term(d['rhs'],True)}),{mark}⟩"


def payload(v):
    if v['kind']=='array':return '.array ['+','.join('('+payload(x)+')'for x in v['items'])+']'
    if v['kind']=='complex':return '.atom (.complex '+native._lean_rational(v['real']['value'])+' '+native._lean_rational(v['imag']['value'])+')'
    return '.atom (.scalar ('+native._lean_value(v).removeprefix('some ')+'))'


def wire(v):
    if v['kind']=='array':return '.array ['+','.join('('+wire(x)+')'for x in v['items'])+']'
    if v['kind']=='complex':
        component=native._lean_type_value(native._type(v['component_type']))
        return '.complex '+component+' ('+native._lean_value(v['real']).removeprefix('some ')+') ('+native._lean_value(v['imag']).removeprefix('some ')+')'
    return '.scalar ('+native._lean_value(v).removeprefix('some ')+')'


def expected(e):
    o=e['execution'];status={'SUCCESS':'.success','FAILED':'.failure','RESOURCE_LIMIT':'.resource'}[o['status']]
    value='none'if o['value']is None else 'some ⟨'+ty(type_value(e['compilation']['bindings']['result']))+',('+payload(o['value'])+')⟩'
    failure='none'if o['failure_span']is None else 'some '+native._lean_span(o['failure_span'])
    return f"⟨{status},{native._lean_code(o['code'])},{value},{o['steps']},[{','.join(native._lean_event(x)for x in o['trace'])}],{failure}⟩"


def requirements():
    modules,methods=complex_compiler.requirements()
    return [*modules,MEANING,MODULE],[*methods,*LAWS]


def render(e,original_source):
    c=e['compilation'];src=e['native_source']['declarations'];ir=e['native_typed_ir']['declarations']
    raw=original_source if original_source is not None else complex_compiler.module_prefix(c['module'],c['version'])+b'\n'.join(b'let '+native._name_bytes(d['name'])+annotation_bytes(d.get('annotation'))+b' = '+encode(d['rhs'])+b';'for d in src)
    w='none'if e['execution']['value']is None else 'some ('+wire(e['execution']['value'])+')'
    return f'''import {MODULE}
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace {native.INPUT_NAMESPACE}
open SciCert.Language.V1.CompilerNative
open SciCert.Language.V1.CompilerArrays

def nameBytes : List UInt8 := {list(c['module'].encode())}
def versionBytes : List UInt8 := {list(c['version'].encode())}
def originalBytes : List UInt8 := {list(raw)}
def declarations : List CompilerArrays.Decl := [{','.join(decl(d)for d in src)}]
def instructions : List CompilerArrays.IRDecl := [{','.join(decl(d,True)for d in ir)}]
def start : Nat := (namedModulePrefix nameBytes versionBytes).length
def executionLimits : Limits := {native._lean_limits(e['limits'])}
def expected : CompilerArrays.Outcome := {expected(e)}
def expectedWire : Option CompilerArrays.Wire := {w}
theorem source_bytes : (sourceHeader nameBytes versionBytes = true ∧ namedModulePrefix nameBytes versionBytes ++ List.flatten ((declarations.map CompilerArrays.Decl.bytes).intersperse [10]) = originalBytes) := by decide +kernel
theorem typed_translation : lowerDecls [] start declarations = some instructions := by decide +kernel
theorem source_replay : outcome (sourceDecls [] executionLimits start declarations) = expected := by decide +kernel
theorem ir_replay : outcome (irDecls [] executionLimits instructions) = expected := by decide +kernel
theorem serialized_values : serialized expected.value = expectedWire := by decide +kernel
theorem meaning_preservation : outcome (sourceDecls [] executionLimits start declarations) = outcome (irDecls [] executionLimits instructions) := source_replay.trans ir_replay.symm
theorem conclusion : (sourceHeader nameBytes versionBytes = true ∧ namedModulePrefix nameBytes versionBytes ++ List.flatten ((declarations.map CompilerArrays.Decl.bytes).intersperse [10]) = originalBytes) ∧ lowerDecls [] start declarations = some instructions ∧ outcome (sourceDecls [] executionLimits start declarations) = outcome (irDecls [] executionLimits instructions) ∧ serialized expected.value = expectedWire := ⟨source_bytes,typed_translation,meaning_preservation,serialized_values⟩
{chr(10).join('#print axioms '+n for n in INPUTS)}
end {native.INPUT_NAMESPACE}
'''


def prove(source,evidence,installation,proof_path,budget):
    modules,methods=requirements()
    return native.check_owned_source(installation,modules,methods,INPUTS,render(evidence,source),proof_path,budget,
                                    helpers=[*native._helpers(),Path(__file__),Path(complex_compiler.__file__),
                                             Path(complex_compiler.calls.__file__),Path(complex_compiler.linked.__file__),Path(__file__).with_name('complex.py')])
