"""Original-byte lexical globals, lazy initialization and pure function calls."""
from dataclasses import asdict
from pathlib import Path

from . import compiler_functions as graph
from .compiler_functions import arrays,native,complex_compiler,annotation_type,signature,user_call

PROFILE='canonical-pure-functions-lazy-globals/1'
MODULE='SciCert.Language.V1.CompilerGlobals'
INPUTS=graph.INPUTS
require=graph.require


def has_name(value):
    if isinstance(value,dict):return value.get('kind')=='name'or any(has_name(v)for v in value.values())
    return isinstance(value,(list,tuple))and any(has_name(v)for v in value)


def requested(compiled):
    rows=compiled['typed_ir'];globals={r['fields']['name']for r in rows if r['kind']=='let'}
    if not globals:return False
    declarations=[r for r in rows if r['kind']=='let']
    if 'result'in globals and declarations[-1]['fields']['name']!='result':return True
    def refs(value):
        if isinstance(value,dict):
            return ({value['fields']['name']}if value.get('kind')=='name'else set()).union(*(refs(v)for v in value.values()))
        return set().union(*(refs(v)for v in value))if isinstance(value,(list,tuple))else set()
    prior=set();saw_global=False
    for row in rows:
        f=row['fields']
        if row['kind']=='let':
            if refs(f['value'])&globals-prior:return True
            prior.add(f['name']);saw_global=True
        elif row['kind']=='function':
            if saw_global:return True
            bound={p['fields']['name']for p in f['parameters']}
            for statement in f['body']:
                if refs(statement)&globals-bound:return True
                if statement['kind']in {'let','var'}:bound.add(statement['fields']['name'])
    return False


def expression(node,count,visible,functions,globals):
    if not has_name(node):
        atoms={n for n,t in visible.items()if 'atom'in t}
        scalars={n for n in atoms if 'scalar'in visible[n]['atom']}
        a,b=arrays.expression(node,count,set(visible),atoms,scalars)
        return {'k':'base','a':a},{'k':'base','a':b}
    count[0]+=1;require(count[0]<=native.MAX_EXPRESSION_NODES,'NATIVE_RESOURCE_LIMIT','Function graph expression budget exhausted')
    k,f=node['kind'],node['fields'];s=native._span(node);ty=arrays.type_value(node['type'])
    child=lambda x:expression(x,count,visible,functions,globals)
    if k=='name':
        name=f['name'];require(name in visible or name in globals,'NATIVE_GLOBAL_SCOPE','Name is neither local nor a module global')
        a={'k':'name','v':name};b={**a,'s':s,'y':ty}
        return {'k':'base','a':a},{'k':'base','a':b}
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

def binding(row,count,visible,functions,globals,bound=None):
    f=row['fields'];name=f['name'];native._name_bytes(name)
    require(name not in visible,'NATIVE_GRAPH_SCOPE','Parameters and local bindings must be unique')
    a,b=expression(f['value'],count,visible,functions,globals);ann=arrays.annotation(f['type'])if f['type']is not None else None
    ty=bound if bound is not None else annotation_type(ann)if ann is not None else arrays.type_value(f['value']['type'])
    src={'name':name,'rhs':a};ir={'name':name,'s':native._span(row),'y':ty,'rhs':b}
    if ann is not None:src['annotation']=ann;ir['annotation']={'syntax':ann,'s':native._span(f['type']),'y':ty}
    visible[name]=ty
    return src,ir


def fn(node,sig,count,functions,globals):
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
        a,b=binding(row,count,visible,functions,globals);src['locals'].append(a);ir['locals'].append(b)
    ret=f['body'][-1];src['ret'],ir['ret']=expression(ret['fields']['value'],count,visible,functions,globals);ir['ret_s']=native._span(ret)
    return src,ir


encode=graph.encode
binding_bytes=graph.binding_bytes
fn_bytes=graph.fn_bytes
term=graph.term
decl=graph.decl
fn_term=graph.fn_term


def references(value):
    if isinstance(value,dict):
        out={value['callee']}if value.get('k')=='invoke'else {value['v']}if value.get('k')=='name'else set()
        return out.union(*(references(v)for v in value.values()))
    return set().union(*(references(v)for v in value))if isinstance(value,(list,tuple))else set()


def groups(functions,declarations):
    fs={f['name']:f for f in functions};ds={d['name']:d for d in declarations}
    def expand(name,seen=frozenset()):
        if name in fs:return {name}
        if name in seen or name not in ds:return set()
        return set().union(*(expand(n,seen|{name})for n in references(ds[name]['rhs'])))
    edges={}
    for f in functions:
        bound={p['name']for p in f['params']};names=set()
        for d in f['locals']:
            names|=references(d['rhs'])-bound;bound.add(d['name'])
        names|=references(f['ret'])-bound
        edges[f['name']]=set().union(*(expand(n)for n in names))
    def reach(start):
        found=set();pending=list(edges[start])
        while pending:
            name=pending.pop()
            if name not in found:found.add(name);pending.extend(edges[name]-found)
        return found
    reached={n:reach(n)for n in edges}
    return {n:([f['name']for f in functions if f['name']==n or f['name']in reached[n]and n in reached[f['name']]],n in reached[n])for n in edges}


def prepare(source,dependencies,module_lock,compiled,limits):
    require(not dependencies and module_lock is None,'NATIVE_GLOBAL_MODULE','The lexical global profile is closed')
    rows=compiled['typed_ir'];require(type(source)is bytes and source.isascii()and len(source)<=native.MAX_SOURCE_BYTES
        and not compiled['inputs']and 1<=len(rows)<=32 and all(r['kind']in {'function','let'}for r in rows),
        'NATIVE_GLOBAL_MODULE','Use bounded closed ASCII functions and immutable globals')
    defs=[r for r in rows if r['kind']=='function'];ds=[r for r in rows if r['kind']=='let']
    require(any(d['fields']['name']=='result'for d in ds),'NATIVE_GLOBAL_RESULT','Declare an immutable result')
    globals={r['fields']['name']:arrays.type_value(compiled['bindings'][r['fields']['name']])for r in ds}
    functions={r['fields']['name']:signature(r['fields']['name'],compiled['bindings'][r['fields']['name']])for r in defs}
    srcfs,irfs=[],[];count=[0]
    for row in defs:
        a,b=fn(row,functions[row['fields']['name']],count,functions,globals);srcfs.append(a);irfs.append(b)
    srcds,irds=[],[]
    for row in ds:
        a,b=binding(row,count,{},functions,globals,globals[row['fields']['name']]);srcds.append(a);irds.append(b)
    grouped=groups(srcfs,srcds)
    for f in irfs:f['group'],f['recursive']=grouped[f['name']]
    order=[r['kind']=='function'for r in rows];fi=iter(srcfs);di=iter(srcds)
    raw=complex_compiler.module_prefix(compiled['module'],compiled['version'])+b'\n'.join(fn_bytes(next(fi))if is_fn else binding_bytes(next(di))for is_fn in order)
    require(raw==source,'NATIVE_NONCANONICAL_SOURCE','Original bytes differ from the lexical global spelling')
    execution_limits=native._limits(limits);receipt=native.run_source(source,limits=execution_limits)
    return {'format':native.EVIDENCE_FORMAT,'profile':PROFILE,'source_sha256':compiled['source_sha256'],
        'module_lock_sha256':native.digest(compiled['lock']),'typed_ir_sha256':native.digest(compiled['typed_ir']),
        'execution_plan_sha256':native.digest(compiled['execution_plan']),'compilation_identity':compiled['identity'],
        'source_map':'original-module-and-utf8-byte-spans/1','compilation':compiled,
        'native_source':{'functions':srcfs,'declarations':srcds,'order':order},
        'native_typed_ir':{'functions':irfs,'declarations':irds},'limits':asdict(execution_limits),
        'execution':trace(receipt,irfs,irds)}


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
            call=calls.get((owner,start),calls.get((None,start)));require(call is not None and call['signature']['name']==event['function'],'NATIVE_GRAPH_TRACE','Call trace must identify its caller and original site')
            events.append({'event':'call','span':call['s'],'function':event['function']});stack.append(call)
        elif kind in {'return','call_failed'}:
            require(stack and stack[-1]['s'][0]==start and owner==event['function'],'NATIVE_GRAPH_TRACE','Return/failure must match the active original invocation')
            call=stack.pop();row={'event':kind,'span':call['s'],'function':event['function']}
            if kind=='call_failed':row['reason']=event['reason']
            events.append(row)
        elif kind=='binding':
            require((event['name'],start)in bindings,'NATIVE_GRAPH_TRACE','Only completed global bindings emit binding events')
            events.append({'event':'binding','span':bindings[event['name'],start]})
        elif kind=='branch':
            key=(owner,start)if (owner,start)in branches else (None,start)
            require(key in branches,'NATIVE_GRAPH_TRACE','Branch trace must identify its active source body')
            events.append({'event':'branch','span':branches[key],'selected':event['selected']=='then'})
        else:raise native._native_error('NATIVE_GRAPH_TRACE','Unsupported graph execution event')
    diag=receipt['diagnostic'];require(not diag or diag['code']in native.SUPPORTED_CODES,'NATIVE_GRAPH_FAILURE','Unsupported graph failure')
    return {'status':receipt['outcome'],'code':diag['code']if diag else None,'value':receipt['value'],
            'steps':receipt['steps'],'trace':events,'failure_span':[diag['span']['start'],diag['span']['end']]if diag else None}



def requirements():
    modules,methods=graph.requirements()
    return [*modules,MODULE],[*methods,*[MODULE+'.'+name for name in [
        'cyclic_globals_never_lower','cached_global_never_reinitializes','validator_exhaustion_is_distinct','active_group_cannot_renew']]]


def render(e,original_source):
    c=e['compilation'];src=e['native_source'];ir=e['native_typed_ir']
    fi=iter(src['functions']);di=iter(src['declarations'])
    raw=original_source if original_source is not None else complex_compiler.module_prefix(c['module'],c['version'])+b'\n'.join(fn_bytes(next(fi))if is_fn else binding_bytes(next(di))for is_fn in src['order'])
    expected=arrays.expected(e);expected='⟨true,'+expected[1:]
    w='none'if e['execution']['value']is None else 'some ('+arrays.wire(e['execution']['value'])+')'
    return f'''import {MODULE}
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option pp.maxSteps 2000
namespace {native.INPUT_NAMESPACE}
open SciCert.Language.V1.CompilerNative
open SciCert.Language.V1.CompilerGlobals

def nameBytes : List UInt8 := {list(c['module'].encode())}
def versionBytes : List UInt8 := {list(c['version'].encode())}
def originalBytes : List UInt8 := {list(raw)}
def functions : List CompilerFunctions.Fn := [{','.join(fn_term(f)for f in src['functions'])}]
def declarations : List CompilerFunctions.Decl := [{','.join(decl(d)for d in src['declarations'])}]
def program : CompilerFunctions.Program := ⟨[{','.join(fn_term(f,True)for f in ir['functions'])}],[{','.join(decl(d,True)for d in ir['declarations'])}]⟩
def sourceOrder : List Bool := [{','.join('true'if x else 'false'for x in src['order'])}]
def globalTypes := program.declarations.map (fun d => (d.name,d.type))
def start : Nat := (namedModulePrefix nameBytes versionBytes).length
def executionLimits : Limits := {native._lean_limits(e['limits'])}
def expected : CompilerGlobals.Outcome := {expected}
def expectedWire : Option CompilerArrays.Wire := {w}
def checks : Bool :=
    decide ((sourceHeader nameBytes versionBytes = true ∧ namedModulePrefix nameBytes versionBytes ++ (CompilerGlobals.bytes sourceOrder functions declarations).getD [] = originalBytes)) &&
    (decide (CompilerGlobals.lowerProgram start sourceOrder functions declarations globalTypes = some program) &&
    (decide (outcome (CompilerGlobals.sourceProgram executionLimits start sourceOrder functions declarations globalTypes) = expected) &&
    (decide (outcome (CompilerGlobals.irProgram executionLimits program) = expected) &&
    (decide (CompilerArrays.serialized expected.value = expectedWire) &&
    decide (expected.validatorValid = true)))))

theorem checked :
    ((sourceHeader nameBytes versionBytes = true ∧ namedModulePrefix nameBytes versionBytes ++ (CompilerGlobals.bytes sourceOrder functions declarations).getD [] = originalBytes)) ∧
    (CompilerGlobals.lowerProgram start sourceOrder functions declarations globalTypes = some program) ∧
    (outcome (CompilerGlobals.sourceProgram executionLimits start sourceOrder functions declarations globalTypes) = expected) ∧
    (outcome (CompilerGlobals.irProgram executionLimits program) = expected) ∧
    (CompilerArrays.serialized expected.value = expectedWire) ∧
    expected.validatorValid = true := by
  have passed : checks = true := by
    first
    | decide +kernel
    | fail "Native function graph validation rejected"
  simpa only [checks, Bool.and_eq_true_iff, decide_eq_true_eq] using passed

theorem source_bytes : (sourceHeader nameBytes versionBytes = true ∧ namedModulePrefix nameBytes versionBytes ++ (CompilerGlobals.bytes sourceOrder functions declarations).getD [] = originalBytes) := checked.1
theorem typed_translation : CompilerGlobals.lowerProgram start sourceOrder functions declarations globalTypes = some program := checked.2.1
theorem source_replay : outcome (CompilerGlobals.sourceProgram executionLimits start sourceOrder functions declarations globalTypes) = expected := checked.2.2.1
theorem ir_replay : outcome (CompilerGlobals.irProgram executionLimits program) = expected := checked.2.2.2.1
theorem validator_fuel : (outcome (CompilerGlobals.sourceProgram executionLimits start sourceOrder functions declarations globalTypes)).validatorValid = true ∧ (outcome (CompilerGlobals.irProgram executionLimits program)).validatorValid = true := by rw [source_replay,ir_replay]; exact ⟨checked.2.2.2.2.2,checked.2.2.2.2.2⟩
theorem serialized_values : CompilerArrays.serialized expected.value = expectedWire := checked.2.2.2.2.1
theorem meaning_preservation : outcome (CompilerGlobals.sourceProgram executionLimits start sourceOrder functions declarations globalTypes) = outcome (CompilerGlobals.irProgram executionLimits program) := source_replay.trans ir_replay.symm
theorem conclusion : (sourceHeader nameBytes versionBytes = true ∧ namedModulePrefix nameBytes versionBytes ++ (CompilerGlobals.bytes sourceOrder functions declarations).getD [] = originalBytes) ∧ CompilerGlobals.lowerProgram start sourceOrder functions declarations globalTypes = some program ∧ outcome (CompilerGlobals.sourceProgram executionLimits start sourceOrder functions declarations globalTypes) = outcome (CompilerGlobals.irProgram executionLimits program) ∧ CompilerArrays.serialized expected.value = expectedWire ∧ ((outcome (CompilerGlobals.sourceProgram executionLimits start sourceOrder functions declarations globalTypes)).validatorValid = true ∧ (outcome (CompilerGlobals.irProgram executionLimits program)).validatorValid = true) := ⟨source_bytes,typed_translation,meaning_preservation,serialized_values,validator_fuel⟩
{chr(10).join('#print axioms '+n for n in INPUTS)}
end {native.INPUT_NAMESPACE}
'''



def prove(source,evidence,installation,proof_path,budget):
    modules,methods=requirements()
    return native.check_owned_source(installation,modules,methods,INPUTS,render(evidence,source),proof_path,budget,
        helpers=[*native._helpers(),Path(__file__),Path(graph.__file__),Path(arrays.__file__),Path(complex_compiler.__file__),
                 Path(complex_compiler.calls.__file__),Path(complex_compiler.linked.__file__),Path(__file__).with_name('complex.py')])
