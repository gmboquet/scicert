"""Original-byte pure function graphs and shared recursive group fuel."""
from dataclasses import asdict
from pathlib import Path

from . import compiler_arrays as arrays,compiler_native as native
from . import compiler_complex as complex_compiler
from .types import unit_info
from .affine import point_chart

PROFILE='canonical-closed-pure-function-graphs/1'
MODULE='SciCert.Language.V1.CompilerFunctions'
INPUTS=[native.INPUT_NAMESPACE+'.'+name for name in [
    'source_bytes','typed_translation','source_replay','ir_replay','validator_fuel',
    'serialized_values','meaning_preservation','conclusion']]
require=arrays.require


def user_call(node):
    return (isinstance(node,dict)and node.get('kind')=='call'and
            node['fields']['callee'].get('type',{}).get('name')=='Function')


def has_call(value):
    if isinstance(value,dict):return user_call(value)or any(has_call(v)for v in value.values())
    return isinstance(value,(list,tuple))and any(has_call(v)for v in value)


def requested(compiled):
    fs=[r for r in compiled['typed_ir']if r['kind']=='function']
    if not fs:return False
    return (arrays.requested(compiled['typed_ir'])or complex_compiler.requested(compiled['typed_ir'])
            or any(f['fields']['limit']is not None or has_call(f['fields']['body'])for f in fs)
            or any(r['kind']=='let'and (r['fields']['value']['kind']!='call' or r['fields']['type']is not None
                or not user_call(r['fields']['value']) or has_call(r['fields']['value']['fields']['arguments']))
                   for r in compiled['typed_ir']))


def signature(name,t):
    require(t['name']=='Function'and len(t['arguments'])==4,'NATIVE_GRAPH_SIGNATURE','Use monomorphic exact function signatures')
    args,result,effects,names=t['arguments']
    require(effects==['pure']and len(args)==len(names),'NATIVE_GRAPH_EFFECT','Only pure direct function calls are admitted')
    return {'name':name,'params':[[n,arrays.type_value(t)]for n,t in zip(names,args,strict=True)],'result':arrays.type_value(result)}


def annotation_type(a):
    def component(a):
        key='complex'if 'complex'in a else 'scalar';value=a[key]
        if isinstance(value,dict):
            if 'origin'in value:value={'AffinePoint':[list(point_chart(value['unit'])[0]),value['origin']]}
            else:value={'Quantity':list(unit_info(value['unit'])[0])}
        return {key:value}
    if 'atom'in a:return {'atom':component(a['atom'])}
    a=a['array'];return {'array':{'element':component(a['element']),'shape':a['shape']or None}}


def expression(node,count,visible,functions):
    if not has_call(node):
        atoms={n for n,t in visible.items()if 'atom'in t}
        scalars={n for n in atoms if 'scalar'in visible[n]['atom']}
        a,b=arrays.expression(node,count,set(visible),atoms,scalars)
        return {'k':'base','a':a},{'k':'base','a':b}
    count[0]+=1;require(count[0]<=native.MAX_EXPRESSION_NODES,'NATIVE_RESOURCE_LIMIT','Function graph expression budget exhausted')
    k,f=node['kind'],node['fields'];s=native._span(node);ty=arrays.type_value(node['type'])
    child=lambda x:expression(x,count,visible,functions)
    if k=='call':
        callee=f['callee'];name=callee['fields'].get('name')
        require(callee['kind']=='name','NATIVE_GRAPH_CALL','Use named direct calls')
        args=f['arguments']
        if name in {'affine_point','point_coordinate'}:
            require(len(args)==(3 if name=='affine_point'else 2)and all(a['fields']['name']is None for a in args),
                    'NATIVE_GRAPH_POINT','Use positional point arguments')
            literals=[a['fields']['value']for a in args[1:]]
            require(all(a['kind']=='string'for a in literals),'NATIVE_GRAPH_POINT','Charts and origins must be literal strings')
            chart=literals[0]['fields']['value'];native._lean_chart(chart)
            metadata={'op':name,'chart':chart}
            if name=='affine_point':metadata['origin']=literals[1]['fields']['value'];native._origin_bytes(metadata['origin'])
            a,b=child(args[0]['fields']['value'])
            return {'k':'affine','a':a,**metadata},{'k':'affine','s':s,'y':ty,'sites':[native._span(callee),*[native._span(x)for x in literals]],'a':b,**metadata}
        pairs=[child(a['fields']['value'])for a in args]
        if user_call(node):
            require(name in functions and name not in visible,'NATIVE_GRAPH_CALL','The callee must name an unshadowed source function')
            labels=[a['fields']['name']for a in args]
            for label in labels:
                if label is not None:native._name_bytes(label)
            src={'k':'invoke','callee':name,'labels':labels,'args':[a for a,_ in pairs]}
            ir={'k':'invoke','s':s,'y':ty,'callee_s':native._span(callee),'signature':signature(name,callee['type']),
                'labels':labels,'arg_s':[native._span(a)for a in args],'args':[b for _,b in pairs]}
        else:
            require(name in arrays.OPS|complex_compiler.OPS.keys()and all(a['fields']['name']is None for a in args),
                    'NATIVE_GRAPH_CALL','Use admitted exact intrinsics around function results')
            src={'k':'builtin','op':name,'args':[a for a,_ in pairs]}
            ir={**src,'s':s,'y':ty,'callee_s':native._span(callee),'args':[b for _,b in pairs]}
        return src,ir
    if k=='array':
        pairs=[child(x)for x in f['items']]
        return {'k':'array','items':[a for a,_ in pairs]},{'k':'array','s':s,'y':ty,'items':[b for _,b in pairs]}
    if k=='index':
        a,b=child(f['value']);pairs=[child(x)for x in f['indices']]
        return {'k':'index','a':a,'indices':[x for x,_ in pairs]},{'k':'index','s':s,'y':ty,'a':b,'indices':[x for _,x in pairs]}
    fields={'unary':['operand'],'binary':['left','right'],'conditional':['condition','then','otherwise']}.get(k)
    require(fields is not None,'NATIVE_GRAPH_CONSTRUCT','Use direct pure calls and immutable exact expressions')
    keys={'unary':['a'],'binary':['l','r'],'conditional':['c','t','o']}[k]
    a={'k':{'unary':'un','binary':'bin','conditional':'if'}[k]};b={**a,'s':s,'y':ty}
    if k!='conditional':a['op']=f['op'];b['op']=f['op']
    for key,field in zip(keys,fields):a[key],b[key]=child(f[field])
    return a,b


def encode(e):
    if e['k']=='base':return arrays.encode(e['a'])
    if e['k']=='affine':return e['op'].encode()+b'('+encode(e['a'])+b', \"'+e['chart'].encode()+b'\"'+(b', \"'+native._origin_bytes(e['origin'])+b'\"'if 'origin'in e else b'')+b')'
    if e['k']=='invoke':return native._name_bytes(e['callee'])+b'('+b', '.join((native._name_bytes(label)+b'='if label else b'')+encode(a)for label,a in zip(e['labels'],e['args'],strict=True))+b')'
    if e['k']=='array':return b'['+b', '.join(encode(x)for x in e['items'])+b']'
    if e['k']=='index':return encode(e['a'])+b'['+b', '.join(encode(x)for x in e['indices'])+b']'
    if e['k']=='builtin':return e['op'].encode()+b'('+b', '.join(encode(x)for x in e['args'])+b')'
    if e['k']=='un':return b'('+e['op'].encode()+(b' 'if e['op']=='not'else b'')+encode(e['a'])+b')'
    if e['k']=='bin':
        op=e['op'].encode();op=b' '+op+b' 'if e['op']in {'and','or'}else op
        return b'('+encode(e['l'])+op+encode(e['r'])+b')'
    return b'(if '+encode(e['c'])+b' then '+encode(e['t'])+b' else '+encode(e['o'])+b')'


def binding(row,count,visible,functions,bound=None):
    f=row['fields'];name=f['name'];native._name_bytes(name)
    require(name not in visible,'NATIVE_GRAPH_SCOPE','Parameters and local bindings must be unique')
    a,b=expression(f['value'],count,visible,functions);ann=arrays.annotation(f['type'])if f['type']is not None else None
    ty=bound if bound is not None else annotation_type(ann)if ann is not None else arrays.type_value(f['value']['type'])
    src={'name':name,'rhs':a};ir={'name':name,'s':native._span(row),'y':ty,'rhs':b}
    if ann is not None:src['annotation']=ann;ir['annotation']={'syntax':ann,'s':native._span(f['type']),'y':ty}
    visible[name]=ty
    return src,ir


def fn(node,sig,count,functions):
    f=node['fields']
    require(not f['generics']and f['effects']in ([],['pure'])and f['body']and f['body'][-1]['kind']=='return'
            and all(row['kind']=='let'for row in f['body'][:-1]),'NATIVE_GRAPH_BODY','Use monomorphic pure functions with immutable locals and a final return')
    name=f['name'];native._name_bytes(name);src={'name':name,'params':[],'result':arrays.annotation(f['result']),'locals':[],'limit':None}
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
        a=arrays.annotation(pf['type']);src['params'].append({'name':formal,'ann':a})
        ir['params'].append({'name':formal,'ann':a,'s':native._span(p),'ann_s':native._span(pf['type']),'y':ty});visible[formal]=ty
    for row in f['body'][:-1]:
        a,b=binding(row,count,visible,functions);src['locals'].append(a);ir['locals'].append(b)
    ret=f['body'][-1];src['ret'],ir['ret']=expression(ret['fields']['value'],count,visible,functions);ir['ret_s']=native._span(ret)
    return src,ir


def binding_bytes(d):return b'let '+native._name_bytes(d['name'])+arrays.annotation_bytes(d.get('annotation'))+b' = '+encode(d['rhs'])+b';'


def fn_bytes(f):
    params=b', '.join(native._name_bytes(p['name'])+arrays.annotation_bytes(p['ann'])for p in f['params'])
    limit=b''if f['limit']is None else b' limit('+str(f['limit']).encode()+b')'
    return (b'fn '+native._name_bytes(f['name'])+b'('+params+b') -> '+arrays.annotation_bytes(f['result'])[2:]+limit+
            b' { '+b''.join(binding_bytes(d)+b' 'for d in f['locals'])+b'return '+encode(f['ret'])+b'; }')


def groups(functions):
    def names(x):
        result=[]
        if isinstance(x,dict):
            if x.get('k')=='invoke':result.append(x['callee'])
            for v in x.values():result.extend(names(v))
        elif isinstance(x,list):
            for v in x:result.extend(names(v))
        return result
    edges={f['name']:set(names([f['ret'],*[d['rhs']for d in f['locals']]]))for f in functions}
    def reach(start):
        found=set();pending=list(edges[start])
        while pending:
            n=pending.pop()
            if n not in found:found.add(n);pending.extend(edges[n]-found)
        return found
    reached={name:reach(name)for name in edges}
    return {name:([f['name']for f in functions if f['name']==name or f['name']in reached[name]and name in reached[f['name']]],name in reached[name])for name in edges}


def prepare(source,dependencies,module_lock,compiled,limits):
    require(not dependencies and module_lock is None,'NATIVE_GRAPH_MODULE','The closed function graph profile has no imports or external inputs')
    rows=compiled['typed_ir'];require(type(source)is bytes and source.isascii()and len(source)<=native.MAX_SOURCE_BYTES
        and not compiled['inputs']and 1<=len(rows)<=32,'NATIVE_GRAPH_MODULE','Use bounded closed ASCII source with at most 32 declarations')
    defs=[r for r in rows if r['kind']=='function'];ds=[r for r in rows if r['kind']=='let']
    require(defs and ds and rows==defs+ds,'NATIVE_GRAPH_MODULE','Put the function definitions before the ordered immutable bindings')
    functions={r['fields']['name']:signature(r['fields']['name'],compiled['bindings'][r['fields']['name']])for r in defs}
    srcfs,irfs=[],[];count=[0]
    for row in defs:
        a,b=fn(row,functions[row['fields']['name']],count,functions);srcfs.append(a);irfs.append(b)
    for f in irfs:f['group'],f['recursive']=groups(srcfs)[f['name']]
    srcds,irds=[],[];visible={}
    for row in ds:
        a,b=binding(row,count,visible,functions,arrays.type_value(compiled['bindings'][row['fields']['name']]))
        srcds.append(a);irds.append(b)
    require(srcds[-1]['name']=='result'and all(d['name']!='result'for d in srcds[:-1]),'NATIVE_GRAPH_RESULT','End with result')
    raw=complex_compiler.module_prefix(compiled['module'],compiled['version'])+b'\n'.join([*[fn_bytes(f)for f in srcfs],*[binding_bytes(d)for d in srcds]])
    require(raw==source,'NATIVE_NONCANONICAL_SOURCE','Original bytes differ from the native function graph spelling')
    execution_limits=native._limits(limits);receipt=native.run_source(source,limits=execution_limits)
    return {'format':native.EVIDENCE_FORMAT,'profile':PROFILE,'source_sha256':compiled['source_sha256'],
            'module_lock_sha256':native.digest(compiled['lock']),'typed_ir_sha256':native.digest(compiled['typed_ir']),
            'execution_plan_sha256':native.digest(compiled['execution_plan']),'compilation_identity':compiled['identity'],
            'source_map':'original-module-and-utf8-byte-spans/1','compilation':compiled,
            'native_source':{'functions':srcfs,'declarations':srcds},'native_typed_ir':{'functions':irfs,'declarations':irds},
            'limits':asdict(execution_limits),'execution':trace(receipt,irfs,irds)}


def trace(receipt,functions,decls):
    calls={};branches={};bindings={(d['name'],d['s'][0]):d['s']for d in decls}
    def visit(owner,x):
        if isinstance(x,dict):
            if x.get('k')=='invoke':calls[owner,x['s'][0]]=x
            if x.get('k')=='if'and 's'in x:branches[owner,x['s'][0]]=x['s']
            for v in x.values():visit(owner,v)
        elif isinstance(x,list):
            for v in x:visit(owner,v)
    for f in functions:visit(f['name'],[f['ret'],*[d['rhs']for d in f['locals']]])
    for d in decls:visit(None,d['rhs'])
    stack=[];events=[]
    for event in receipt['trace']:
        kind,start=event['event'],event['source_start'];owner=stack[-1]['signature']['name']if stack else None
        if kind=='call':
            call=calls.get((owner,start));require(call is not None and call['signature']['name']==event['function'],'NATIVE_GRAPH_TRACE','Call trace must identify its caller and original site')
            events.append({'event':'call','span':call['s'],'function':event['function']});stack.append(call)
        elif kind in {'return','call_failed'}:
            require(stack and stack[-1]['s'][0]==start and owner==event['function'],'NATIVE_GRAPH_TRACE','Return/failure must match the active original invocation')
            call=stack.pop();row={'event':kind,'span':call['s'],'function':event['function']}
            if kind=='call_failed':row['reason']=event['reason']
            events.append(row)
        elif kind=='binding':
            require(not stack and (event['name'],start)in bindings,'NATIVE_GRAPH_TRACE','Only completed global bindings emit binding events')
            events.append({'event':'binding','span':bindings[event['name'],start]})
        elif kind=='branch':
            require((owner,start)in branches,'NATIVE_GRAPH_TRACE','Branch trace must identify its active source body')
            events.append({'event':'branch','span':branches[owner,start],'selected':event['selected']=='then'})
        else:raise native._native_error('NATIVE_GRAPH_TRACE','Unsupported graph execution event')
    diag=receipt['diagnostic'];require(not diag or diag['code']in native.SUPPORTED_CODES,'NATIVE_GRAPH_FAILURE','Unsupported graph failure')
    return {'status':receipt['outcome'],'code':diag['code']if diag else None,'value':receipt['value'],
            'steps':receipt['steps'],'trace':events,'failure_span':[diag['span']['start'],diag['span']['end']]if diag else None}


def labels(values):return '['+','.join('none'if v is None else 'some '+str(list(native._name_bytes(v)))for v in values)+']'


def sig_term(sig):
    return '⟨'+str(list(native._name_bytes(sig['name'])))+',['+','.join('('+str(list(native._name_bytes(n)))+','+arrays.ty(t)+')'for n,t in sig['params'])+'],'+arrays.ty(sig['result'])+'⟩'


def term(e,typed=False):
    k=e['k'];prefix=native._lean_span(e['s'])+' '+arrays.ty(e['y'])+' 'if typed and 's'in e else ''
    recur=lambda x:term(x,typed)
    if k=='base':return '.base ('+arrays.term(e['a'],typed)+')'
    if k=='affine':
        sites=''
        if typed:
            callee,*strings=[native._lean_span(s)for s in e['sites']];sites=' ⟨'+callee+',['+','.join(strings)+']⟩'
        return '.affine '+prefix+native._point_op(e)+sites+' ('+recur(e['a'])+')'
    if k=='array':return '.array '+prefix+'['+','.join('('+recur(x)+')'for x in e['items'])+']'
    if k=='index':return '.index '+prefix+'('+recur(e['a'])+') ['+','.join('('+recur(x)+')'for x in e['indices'])+']'
    if k=='builtin':return '.builtin '+prefix+(native._lean_span(e['callee_s'])+' 'if typed else '')+arrays.op(e['op'])+' ['+','.join('('+recur(x)+')'for x in e['args'])+']'
    if k=='invoke':
        extra=native._lean_span(e['callee_s'])+' ('+sig_term(e['signature'])+') 'if typed else str(list(native._name_bytes(e['callee'])))+' '
        sites=' ['+','.join(native._lean_span(s)for s in e['arg_s'])+']'if typed else ''
        return '.invoke '+prefix+extra+labels(e['labels'])+sites+' ['+','.join('('+recur(x)+')'for x in e['args'])+']'
    if k=='un':return '.unary '+prefix+complex_compiler.unary_op(e['op'])+' ('+recur(e['a'])+')'
    if k=='bin':return '.binary '+prefix+complex_compiler.binary_op(e['op'])+' ('+recur(e['l'])+') ('+recur(e['r'])+')'
    return '.conditional '+prefix+' ('+recur(e['c'])+') ('+recur(e['t'])+') ('+recur(e['o'])+')'


def decl(d,typed=False):
    name=str(list(native._name_bytes(d['name'])))
    if not typed:return f"⟨{name},({term(d['rhs'])}),"+('some '+arrays.ann(d['annotation'])if 'annotation'in d else 'none')+'⟩'
    a=d.get('annotation');mark='none'if a is None else f"some ({native._lean_span(a['s'])},{arrays.ann(a['syntax'])},{arrays.ty(a['y'])})"
    return f"⟨{name},{native._lean_span(d['s'])},{arrays.ty(d['y'])},({term(d['rhs'],True)}),{mark}⟩"


def fn_term(f,typed=False):
    name=str(list(native._name_bytes(f['name'])))
    if not typed:
        params='['+','.join('⟨'+str(list(native._name_bytes(p['name'])))+','+arrays.ann(p['ann'])+'⟩'for p in f['params'])+']'
        lim='none'if f['limit']is None else 'some '+str(f['limit'])
        return f"⟨{name},{params},{arrays.ann(f['result'])},{lim},[{','.join(decl(d)for d in f['locals'])}],({term(f['ret'])})⟩"
    params='['+','.join('⟨'+str(list(native._name_bytes(p['name'])))+','+native._lean_span(p['s'])+','+native._lean_span(p['ann_s'])+','+arrays.ann(p['ann'])+','+arrays.ty(p['y'])+'⟩'for p in f['params'])+']'
    lim='none'if f['limit']is None else 'some ('+native._lean_span(f['limit']['s'])+','+str(f['limit']['n'])+')'
    group='['+','.join(str(list(native._name_bytes(n)))for n in f['group'])+']'
    return (f"⟨{name},{native._lean_span(f['s'])},{params},{native._lean_span(f['result_s'])},{arrays.ann(f['result'])},"
            f"{arrays.ty(f['y'])},{lim},[{','.join(decl(d,True)for d in f['locals'])}],{native._lean_span(f['ret_s'])},"
            f"({term(f['ret'],True)}),{group},{str(f['recursive']).lower()}⟩")


def requirements():
    modules,methods=arrays.requirements()
    return [*modules,MODULE],[*methods,MODULE+'.shadowed_delegation_never_lowers',MODULE+'.validator_exhaustion_is_distinct',MODULE+'.active_group_cannot_renew']


def render(e,original_source):
    c=e['compilation'];src=e['native_source'];ir=e['native_typed_ir']
    raw=original_source if original_source is not None else complex_compiler.module_prefix(c['module'],c['version'])+b'\n'.join([*[fn_bytes(f)for f in src['functions']],*[binding_bytes(d)for d in src['declarations']]])
    expected=arrays.expected(e);expected='⟨true,'+expected[1:]
    w='none'if e['execution']['value']is None else 'some ('+arrays.wire(e['execution']['value'])+')'
    return f'''import {MODULE}
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option pp.maxSteps 2000
namespace {native.INPUT_NAMESPACE}
open SciCert.Language.V1.CompilerNative
open SciCert.Language.V1.CompilerFunctions

def nameBytes : List UInt8 := {list(c['module'].encode())}
def versionBytes : List UInt8 := {list(c['version'].encode())}
def originalBytes : List UInt8 := {list(raw)}
def functions : List CompilerFunctions.Fn := [{','.join(fn_term(f)for f in src['functions'])}]
def declarations : List CompilerFunctions.Decl := [{','.join(decl(d)for d in src['declarations'])}]
def program : CompilerFunctions.Program := ⟨[{','.join(fn_term(f,True)for f in ir['functions'])}],[{','.join(decl(d,True)for d in ir['declarations'])}]⟩
def start : Nat := (namedModulePrefix nameBytes versionBytes).length
def executionLimits : Limits := {native._lean_limits(e['limits'])}
def expected : CompilerFunctions.Outcome := {expected}
def expectedWire : Option CompilerArrays.Wire := {w}
def checks : Bool :=
    decide ((sourceHeader nameBytes versionBytes = true ∧ namedModulePrefix nameBytes versionBytes ++ List.flatten (((functions.map CompilerFunctions.Fn.bytes) ++ (declarations.map CompilerFunctions.Decl.bytes)).intersperse [10]) = originalBytes)) &&
    (decide (lowerProgram start functions declarations = some program) &&
    (decide (outcome (sourceProgram executionLimits start functions declarations) = expected) &&
    (decide (outcome (irProgram executionLimits program) = expected) &&
    (decide (CompilerArrays.serialized expected.value = expectedWire) &&
    decide (expected.validatorValid = true)))))

theorem checked :
    ((sourceHeader nameBytes versionBytes = true ∧ namedModulePrefix nameBytes versionBytes ++ List.flatten (((functions.map CompilerFunctions.Fn.bytes) ++ (declarations.map CompilerFunctions.Decl.bytes)).intersperse [10]) = originalBytes)) ∧
    (lowerProgram start functions declarations = some program) ∧
    (outcome (sourceProgram executionLimits start functions declarations) = expected) ∧
    (outcome (irProgram executionLimits program) = expected) ∧
    (CompilerArrays.serialized expected.value = expectedWire) ∧
    expected.validatorValid = true := by
  have passed : checks = true := by
    first
    | decide +kernel
    | fail "Native function graph validation rejected"
  simpa only [checks, Bool.and_eq_true_iff, decide_eq_true_eq] using passed

theorem source_bytes : (sourceHeader nameBytes versionBytes = true ∧ namedModulePrefix nameBytes versionBytes ++ List.flatten (((functions.map CompilerFunctions.Fn.bytes) ++ (declarations.map CompilerFunctions.Decl.bytes)).intersperse [10]) = originalBytes) := checked.1
theorem typed_translation : lowerProgram start functions declarations = some program := checked.2.1
theorem source_replay : outcome (sourceProgram executionLimits start functions declarations) = expected := checked.2.2.1
theorem ir_replay : outcome (irProgram executionLimits program) = expected := checked.2.2.2.1
theorem validator_fuel : (outcome (sourceProgram executionLimits start functions declarations)).validatorValid = true ∧ (outcome (irProgram executionLimits program)).validatorValid = true := by rw [source_replay,ir_replay]; exact ⟨checked.2.2.2.2.2,checked.2.2.2.2.2⟩
theorem serialized_values : CompilerArrays.serialized expected.value = expectedWire := checked.2.2.2.2.1
theorem meaning_preservation : outcome (sourceProgram executionLimits start functions declarations) = outcome (irProgram executionLimits program) := source_replay.trans ir_replay.symm
theorem conclusion : (sourceHeader nameBytes versionBytes = true ∧ namedModulePrefix nameBytes versionBytes ++ List.flatten (((functions.map CompilerFunctions.Fn.bytes) ++ (declarations.map CompilerFunctions.Decl.bytes)).intersperse [10]) = originalBytes) ∧ lowerProgram start functions declarations = some program ∧ outcome (sourceProgram executionLimits start functions declarations) = outcome (irProgram executionLimits program) ∧ CompilerArrays.serialized expected.value = expectedWire ∧ ((outcome (sourceProgram executionLimits start functions declarations)).validatorValid = true ∧ (outcome (irProgram executionLimits program)).validatorValid = true) := ⟨source_bytes,typed_translation,meaning_preservation,serialized_values,validator_fuel⟩
{chr(10).join('#print axioms '+n for n in INPUTS)}
end {native.INPUT_NAMESPACE}
'''


def prove(source,evidence,installation,proof_path,budget):
    modules,methods=requirements()
    return native.check_owned_source(installation,modules,methods,INPUTS,render(evidence,source),proof_path,budget,
                                    helpers=[*native._helpers(),Path(__file__),Path(arrays.__file__),Path(complex_compiler.__file__),
                                             Path(complex_compiler.calls.__file__),Path(complex_compiler.linked.__file__),Path(__file__).with_name('complex.py')])
