"""Original-byte native translation for closed exact complex bindings."""
from dataclasses import asdict
from pathlib import Path

from . import compiler_native as native
from . import compiler_calls as calls, compiler_linked as linked

PROFILE='canonical-closed-exact-complex-bindings/1'
MODULE='SciCert.Language.V1.CompilerComplex'
DENOTATION='SciCert.Language.V1.Complex'
DENOTATION_NS='SciCert.Language.V1.ExactComplex'
LAWS=['addition_denotation','multiplication_denotation','conjugation_denotation','conjugate_involution',
      'conjugate_norm','product_norm','product_conjugate','division_cancels','zero_denominator_rejected',
      'zero_phase_undefined','positive_scaling_preserves_phase']
METHODS=[DENOTATION_NS+'.'+name for name in LAWS]+[MODULE+'.'+name for name in ['product_dimension_agrees','quotient_dimension_agrees']]
INPUTS=[native.INPUT_NAMESPACE+'.'+name for name in ['source_bytes','typed_translation','source_replay','ir_replay','serialized_components','meaning_preservation','conclusion']]
OPS={'complex':'make','conjugate':'conjugate','real_part':'real','imag_part':'imag','norm_squared':'norm','same_phase':'phase'}
require=linked._require


def module_prefix(name,version):
    return native._encode_module({'k':'lets','declarations':[]},name,version)


def unary_op(op):
    return {'+':'.plus','-':'.minus','not':'.not'}[op]


def binary_op(op):
    return {'+':'.add','-':'.sub','*':'.mul','/':'.div','^':'.power','==':'.eq','!=':'.ne',
            '<':'.lt','<=':'.le','>':'.gt','>=':'.ge','and':'.and','or':'.or'}[op]


def requested(value):
    if isinstance(value,dict):return value.get('name')=='Complex' or any(requested(v)for v in value.values())
    return isinstance(value,(list,tuple))and any(requested(v)for v in value)


def type_value(value):
    if value.get('name')=='Complex':
        require(len(value['arguments'])==1,'NATIVE_COMPLEX_TYPE','Complex has one exact scalar component')
        result=native._type(value['arguments'][0])
        require(result in ('Integer','Rational') if type(result)is str else set(result)=={'Quantity'},
                'NATIVE_COMPLEX_TYPE','Native complex components are Integer, Rational or difference quantities')
        return {'complex':result}
    return {'scalar':native._type(value)}


def annotation(node):
    f=node['fields']
    if f['name']=='Complex':
        require(len(f['args'])==1 and isinstance(f['args'][0],dict),'NATIVE_COMPLEX_TYPE','Expected a scalar complex annotation')
        return {'complex':native._annotation(f['args'][0])}
    return {'scalar':native._annotation(node)}


def annotation_bytes(value):
    if value is None:return b''
    if 'complex'in value:return b': Complex<'+native._annotation_bytes(value['complex'])[2:]+b'>'
    return native._annotation_bytes(value['scalar'])


def expression(node,counter,previous,scalar_names):
    if not requested(node):
        source,ir=native._expression(node,counter,scalar_names)
        return {'k':'base','a':source},{'k':'base','a':ir}
    counter[0]+=1
    require(counter[0]<=native.MAX_EXPRESSION_NODES,'NATIVE_RESOURCE_LIMIT','Complex expression budget exhausted')
    k,f=node['kind'],node['fields'];span=native._span(node);ty=type_value(node['type'])
    def pair(kind,**fields):return {'k':kind,**fields},{'k':kind,'s':span,'y':ty,**fields}
    if k=='name':
        require(f['name']in previous,'NATIVE_NAME_SCOPE','Use only preceding immutable bindings')
        return pair('name',v=f['name'])
    if k=='call':
        callee=f['callee'];name=callee['fields'].get('name')
        require(callee['kind']=='name'and name in OPS,'NATIVE_COMPLEX_CONSTRUCT','Only exact complex intrinsics are admitted')
        args=f['arguments'];count=2 if name in {'complex','same_phase'}else 1
        require(len(args)==count and all(a['fields']['name']is None for a in args),'NATIVE_COMPLEX_ARGUMENT','Use positional intrinsic arguments')
        pairs=[expression(a['fields']['value'],counter,previous,scalar_names)for a in args]
        source={'k':'builtin','op':name,'a':pairs[0][0]};ir={'k':'builtin','op':name,'s':span,'y':ty,'callee_s':native._span(callee),'a':pairs[0][1]}
        if count==2:source['b']=pairs[1][0];ir['b']=pairs[1][1]
        return source,ir
    fields={'unary':('operand',),'binary':('left','right'),'conditional':('condition','then','otherwise')}.get(k)
    require(fields is not None,'NATIVE_COMPLEX_CONSTRUCT','Use closed complex arithmetic, names and conditionals')
    pairs=[expression(f[name],counter,previous,scalar_names)for name in fields]
    keys={'unary':['a'],'binary':['l','r'],'conditional':['c','t','o']}[k]
    source={'k':{'unary':'un','binary':'bin','conditional':'if'}[k]}
    ir={**source,'s':span,'y':ty}
    if k!='conditional':source['op']=f['op'];ir['op']=f['op']
    for key,(s,i)in zip(keys,pairs):source[key]=s;ir[key]=i
    return source,ir


def encode(e):
    k=e['k']
    if k=='base':return native._encode_expression(e['a'])
    if k=='name':return native._name_bytes(e['v'])
    if k=='builtin':return e['op'].encode()+b'('+encode(e['a'])+(b', '+encode(e['b'])if 'b'in e else b'')+b')'
    if k=='un':return b'('+e['op'].encode()+(b' 'if e['op']=='not'else b'')+encode(e['a'])+b')'
    if k=='bin':
        op=e['op'].encode();op=b' '+op+b' 'if e['op']in {'and','or'}else op
        return b'('+encode(e['l'])+op+encode(e['r'])+b')'
    return b'(if '+encode(e['c'])+b' then '+encode(e['t'])+b' else '+encode(e['o'])+b')'


def trace(receipt,decls):
    spans={};bindings={}
    def visit(node):
        if 's'in node:spans[node['s'][0]]=node['s']
        for child in node.values():
            if isinstance(child,dict)and 'k'in child:visit(child)
    for d in decls:visit(d['rhs']);bindings[d['name'],d['s'][0]]=d['s']
    events=[]
    for event in receipt['trace']:
        start=event['source_start']
        if event['event']=='branch'and start in spans:
            events.append({'event':'branch','span':spans[start],'selected':event['selected']=='then'})
        elif event['event']=='binding'and (event['name'],start)in bindings:
            events.append({'event':'binding','span':bindings[event['name'],start]})
        else:raise native._native_error('NATIVE_COMPLEX_TRACE','Unbound complex execution event')
    diag=receipt['diagnostic']
    require(not diag or diag['code']in native.SUPPORTED_CODES,'NATIVE_COMPLEX_FAILURE','Unsupported complex failure')
    return {'status':receipt['outcome'],'code':diag['code']if diag else None,'value':receipt['value'],
            'steps':receipt['steps'],'trace':events,'failure_span':[diag['span']['start'],diag['span']['end']]if diag else None}


def prepare(source,dependencies,module_lock,compiled,limits):
    require(not dependencies and module_lock is None,'NATIVE_COMPLEX_MODULE','Complex native imports and function graphs remain outside this fragment')
    require(type(source)is bytes and source.isascii()and len(source)<=native.MAX_SOURCE_BYTES,'NATIVE_RESOURCE_LIMIT','Use bounded ASCII source')
    rows=compiled['typed_ir'];require(not compiled['inputs']and 1<=len(rows)<=32,'NATIVE_COMPLEX_MODULE','Use at most 32 closed immutable bindings')
    src,ir,spellings=[],[],[];previous=set();scalar_names=set();counter=[0]
    for row in rows:
        require(row['kind']=='let','NATIVE_COMPLEX_MODULE','The native complex fragment admits immutable bindings only')
        f=row['fields'];name=f['name'];native._name_bytes(name)
        require(name not in previous,'NATIVE_NAME_SCOPE','Duplicate native binding')
        s,i=expression(f['value'],counter,previous,scalar_names)
        mark=annotation(f['type'])if f['type']is not None else None
        sr={'name':name,'rhs':s};tr={'name':name,'s':native._span(row),'y':type_value(compiled['bindings'][name]),'rhs':i}
        if mark is not None:sr['annotation']=mark;tr['annotation']={'syntax':mark,'s':native._span(f['type']),'y':tr['y']}
        src.append(sr);ir.append(tr);previous.add(name)
        if 'scalar'in tr['y']:scalar_names.add(name)
        spellings.append(b'let '+native._name_bytes(name)+annotation_bytes(mark)+b' = '+encode(s)+b';')
    require(src[-1]['name']=='result'and all(d['name']!='result'for d in src[:-1]),'NATIVE_COMPLEX_RESULT','End with the result binding')
    raw=module_prefix(compiled['module'],compiled['version'])+b'\n'.join(spellings)
    require(raw==source,'NATIVE_NONCANONICAL_SOURCE','Original bytes differ from the native complex spelling')
    execution_limits=native._limits(limits);receipt=native.run_source(source,limits=execution_limits)
    return {'format':native.EVIDENCE_FORMAT,'profile':PROFILE,'source_sha256':compiled['source_sha256'],
            'module_lock_sha256':native.digest(compiled['lock']),'typed_ir_sha256':native.digest(compiled['typed_ir']),
            'execution_plan_sha256':native.digest(compiled['execution_plan']),'compilation_identity':compiled['identity'],
            'source_map':'original-module-and-utf8-byte-spans/1','compilation':compiled,
            'native_source':{'k':'complex_bindings','declarations':src},'native_typed_ir':{'declarations':ir},
            'limits':asdict(execution_limits),'execution':trace(receipt,ir)}


def ty(t):
    key='complex'if 'complex'in t else 'scalar'
    return f'(.{key} {native._lean_type_value(t[key])})'


def ann(a):
    key='complex'if 'complex'in a else 'scalar'
    return f'(.{key} {native._lean_annotation(a[key])})'


def term(e,typed=False):
    k=e['k'];s=native._lean_span(e['s'])if typed and 's'in e else '';t=ty(e['y'])if typed and 'y'in e else ''
    prefix=s+' '+t+' 'if typed else ''
    if k=='base':return '.base ('+(native._lean_ir(e['a'])if typed else native._lean_source(e['a']))+')'
    if k=='name':return '.name '+prefix+str(list(native._name_bytes(e['v'])))
    if k=='builtin':
        tail=' ('+term(e['b'],typed)+')'if 'b'in e else ''
        return '.builtin'+('2'if 'b'in e else '1')+' '+prefix+(native._lean_span(e['callee_s'])+' 'if typed else '')+'.'+OPS[e['op']]+' ('+term(e['a'],typed)+')'+tail
    if k=='un':return '.unary '+prefix+unary_op(e['op'])+' ('+term(e['a'],typed)+')'
    if k=='bin':return '.binary '+prefix+binary_op(e['op'])+' ('+term(e['l'],typed)+') ('+term(e['r'],typed)+')'
    return '.conditional '+prefix+' ('+term(e['c'],typed)+') ('+term(e['t'],typed)+') ('+term(e['o'],typed)+')'


def decl(d,typed=False):
    name=str(list(native._name_bytes(d['name'])))
    if not typed:return f"⟨{name},({term(d['rhs'])}),"+('some '+ann(d['annotation'])if 'annotation'in d else 'none')+'⟩'
    a=d.get('annotation');mark='none'if a is None else f"some ({native._lean_span(a['s'])},{ann(a['syntax'])},{ty(a['y'])})"
    return f"⟨{name},{native._lean_span(d['s'])},{ty(d['y'])},({term(d['rhs'],True)}),{mark}⟩"


def expected(e):
    o=e['execution'];status={'SUCCESS':'.success','FAILED':'.failure','RESOURCE_LIMIT':'.resource'}[o['status']]
    value=o['value'];typed='none'
    if value is not None:
        if value['kind']=='complex':
            t=type_value({'name':'Complex','arguments':[value['component_type']]})
            payload=f".complex {native._lean_rational(value['real']['value'])} {native._lean_rational(value['imag']['value'])}"
        else:
            t=type_value(e['compilation']['bindings']['result']);payload='.scalar ('+native._lean_value(value).removeprefix('some ')+')'
        typed=f'some ⟨{ty(t)},({payload})⟩'
    failure='none'if o['failure_span']is None else 'some '+native._lean_span(o['failure_span'])
    return f"⟨{status},{native._lean_code(o['code'])},{typed},{o['steps']},[{','.join(native._lean_event(x)for x in o['trace'])}],{failure}⟩"


def requirements():
    modules=[*native.AFFINE_MODULES,linked.MODULE,calls.MODULE,DENOTATION,MODULE]
    return modules,[*native.METHOD_AUDITS,*native.AFFINE_AUDITS,*METHODS]


def render(evidence,original_source):
    c=evidence['compilation'];name=list(c['module'].encode('ascii'));version=list(c['version'].encode('ascii'))
    src=evidence['native_source']['declarations'];ir=evidence['native_typed_ir']['declarations']
    raw=original_source if original_source is not None else module_prefix(c['module'],c['version'])+b'\n'.join(b'let '+native._name_bytes(d['name'])+annotation_bytes(d.get('annotation'))+b' = '+encode(d['rhs'])+b';'for d in src)
    value=evidence['execution']['value']
    real=native._lean_value(value['real'])if value is not None and value['kind']=='complex'else 'none'
    imag=native._lean_value(value['imag'])if value is not None and value['kind']=='complex'else 'none'
    return f'''import {MODULE}
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace {native.INPUT_NAMESPACE}
open SciCert.Language.V1.CompilerNative
open SciCert.Language.V1.CompilerComplex

def nameBytes : List UInt8 := {name}
def versionBytes : List UInt8 := {version}
def originalBytes : List UInt8 := {list(raw)}
def declarations : List CompilerComplex.Decl := [{','.join(decl(d)for d in src)}]
def instructions : List CompilerComplex.IRDecl := [{','.join(decl(d,True)for d in ir)}]
def start : Nat := (namedModulePrefix nameBytes versionBytes).length
def executionLimits : Limits := {native._lean_limits(evidence['limits'])}
def expected : CompilerComplex.Outcome := {expected(evidence)}
def realWire : Option CompilerNative.Value := {real}
def imagWire : Option CompilerNative.Value := {imag}
theorem source_bytes : (sourceHeader nameBytes versionBytes = true ∧ namedModulePrefix nameBytes versionBytes ++ List.flatten ((declarations.map CompilerComplex.Decl.bytes).intersperse [10]) = originalBytes) := by decide +kernel
theorem typed_translation : lowerDecls [] start declarations = some instructions := by decide +kernel
theorem source_replay : outcome (sourceDecls [] executionLimits start declarations) = expected := by decide +kernel
theorem ir_replay : outcome (irDecls [] executionLimits instructions) = expected := by decide +kernel
theorem serialized_components : serializedComponents expected.value realWire imagWire = true := by decide +kernel
theorem meaning_preservation : outcome (sourceDecls [] executionLimits start declarations) = outcome (irDecls [] executionLimits instructions) := source_replay.trans ir_replay.symm
theorem conclusion : (sourceHeader nameBytes versionBytes = true ∧ namedModulePrefix nameBytes versionBytes ++ List.flatten ((declarations.map CompilerComplex.Decl.bytes).intersperse [10]) = originalBytes) ∧ lowerDecls [] start declarations = some instructions ∧ outcome (sourceDecls [] executionLimits start declarations) = outcome (irDecls [] executionLimits instructions) ∧ serializedComponents expected.value realWire imagWire = true := ⟨source_bytes,typed_translation,meaning_preservation,serialized_components⟩
{chr(10).join('#print axioms '+name for name in INPUTS)}
end {native.INPUT_NAMESPACE}
'''


def prove(source,evidence,installation,proof_path,budget):
    modules,methods=requirements()
    return native.check_owned_source(installation,modules,methods,INPUTS,render(evidence,source),proof_path,budget,
                                    helpers=[*native._helpers(),Path(__file__),Path(calls.__file__),Path(linked.__file__),Path(__file__).with_name('complex.py')])
