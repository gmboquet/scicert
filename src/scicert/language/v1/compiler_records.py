"""Original-source native translation for closed concrete record bindings."""
from dataclasses import asdict
from copy import deepcopy
from pathlib import Path
from math import prod

from . import compiler_native as native,compiler_arrays as arrays
from .compiler import canonical
from .checker import check
from .parser import parse

PROFILE='canonical-pure-concrete-record-bindings/1'
MODULE='SciCert.Language.V1.CompilerRecords'
INPUTS=arrays.INPUTS
require=arrays.require


def requested(compiled):return any(row['kind']=='record'for row in compiled['typed_ir'])


def type_value(value,names):
    if value == {'name': 'String', 'arguments': []}:
        return {'string': True}
    if value.get('name')in names:
        args=value['arguments']
        require(args, 'UNSUPPORTED_RECURSIVE_TYPE',
                'Native record proofs require acyclic concrete field layouts')
        require(len(args)==1 and isinstance(args[0],list),'NATIVE_RECORD_GENERIC','Concrete records retain their declared field layout')
        return {'record':value['name'],'fields':[[n,type_value(t,names)]for n,t in args[0]]}
    if value.get('name')=='Array'and value['arguments'][0].get('name')in names:
        element,shape=value['arguments']
        require(shape is None or isinstance(shape,list)and 1<=len(shape)<=8 and all(type(n)is int and 0<=n<=65536 for n in shape)and prod(shape)<=65536,'NATIVE_RECORD_ARRAY_SHAPE','Use bounded rectangular record arrays')
        return {'record_array':{'element':type_value(element,names),'shape':shape}}
    return {'base':arrays.type_value(value)}


def annotation(node,names):
    f=node['fields']
    if f['name'] == 'String' and not f['args']:
        return {'string': True}
    if f['name']in names:
        require(f['args']==[],'NATIVE_RECORD_GENERIC','Use concrete record annotations')
        return {'record':f['name']}
    if f['name']=='Array'and f['args']and isinstance(f['args'][0],dict)and f['args'][0]['fields']['name']in names:
        args=f['args'];shape=args[1]if len(args)==2 and isinstance(args[1],list)else args[1:]
        require(len(args)<=2 and all(type(n)is int and 0<=n<=65536 for n in shape),'NATIVE_RECORD_ARRAY_SHAPE','Use literal record-array dimensions')
        return {'record_array':{'element':annotation(args[0],names),'shape':shape}}
    return {'base':arrays.annotation(node)}


def signature(value,names):
    require(value.get('name')=='Function'and len(value['arguments'])==4,'NATIVE_RECORD_SIGNATURE','Expected a concrete constructor signature')
    args,result,effects,labels=value['arguments']
    require(len(args)==len(labels),'NATIVE_RECORD_SIGNATURE','Constructor parameter metadata differs in length')
    return {'fields':[[n,type_value(t,names)]for n,t in zip(labels,args,strict=True)],'result':type_value(result,names),'effects':effects}


def ann_bytes(a):
    if a == {'string': True}: return b'String'
    if 'record'in a:return native._name_bytes(a['record'])
    if 'record_array'in a:
        v=a['record_array'];shape=v['shape']
        sizes=b''.join(b','+str(n).encode()for n in shape)if len(shape)<=1 else b',['+b','.join(str(n).encode()for n in shape)+b']'
        return b'Array<'+ann_bytes(v['element'])+sizes+b'>'
    return arrays.annotation_bytes(a['base'])[2:]
def schema_bytes(s):return b'record '+native._name_bytes(s['name'])+b' { '+b''.join(native._name_bytes(f['name'])+b': '+ann_bytes(f['annotation'])+b'; 'for f in s['fields'])+b'}'
def binding_bytes(d):return b'let '+native._name_bytes(d['name'])+(b': '+ann_bytes(d['annotation'])if 'annotation'in d else b'')+b' = '+encode(d['rhs'])+b';'


def encode(e):
    k=e['k']
    if k=='base':return arrays.encode(e['a'])
    if k=='name':return native._name_bytes(e['v'])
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


def expression(node,count,previous,names,schemas,base_names,atom_names,scalar_names):
    k,f=node['kind'],node['fields']
    if k in {'number','bool','quantity'}:
        source,ir=arrays.expression(node,count,base_names,atom_names,scalar_names)
        return {'k':'base','a':source},{'k':'base','s':native._span(node),'y':type_value(node['type'],names),'a':ir}
    count[0]+=1;require(count[0]<=native.MAX_EXPRESSION_NODES,'NATIVE_RESOURCE_LIMIT','Record expression budget exhausted')
    s=native._span(node);ty=type_value(node['type'],names)
    def pair(tag,**items):return {'k':tag,**items},{'k':tag,'s':s,'y':ty,**items}
    def child(x):return expression(x,count,previous,names,schemas,base_names,atom_names,scalar_names)
    if k=='name':
        require(f['name']in previous,'NATIVE_NAME_SCOPE','Use preceding immutable record/base bindings')
        return pair('name',v=f['name'])
    if k=='field':
        a,b=child(f['value']);owner=type_value(f['value']['type'],names)
        require('record'in owner,'NATIVE_RECORD_FIELD','Field access requires a source-owned concrete record')
        fields=schemas[owner['record']]['fields'];index=next(i for i,v in enumerate(fields)if v['name']==f['name'])
        return {'k':'field','name':f['name'],'a':a},{'k':'field','s':s,'y':ty,'name':f['name'],'index':index,'a':b}
    if k=='call':
        callee=f['callee'];name=callee['fields'].get('name');args=f['arguments']
        require(callee['kind']=='name','NATIVE_RECORD_CALL','Use direct concrete constructors or exact intrinsics')
        if name in names:
            sig=signature(callee['type'],names);labels=[a['fields']['name']for a in args]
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


def schema_parts(source,compiled):
    rows=compiled['typed_ir'];names={r['fields']['name']for r in rows if r['kind']=='record'}
    require(1<=len(names)<=16,'NATIVE_RECORD_MODULE','Use one to sixteen concrete record schemas')
    checked=check(parse(source))
    source_schemas=[];target_schemas=[]
    for row in rows:
        if row['kind']!='record':continue
        f=row['fields'];require(not f['generics']and len(f['members'])<=16,'NATIVE_RECORD_GENERIC','Use at most sixteen concrete fields per schema')
        if f['name']in compiled['bindings']:
            sig=signature(compiled['bindings'][f['name']],names)
        else:
            # Unused constructors have no value binding in the compiler artifact.
            # Their complete checked declaration is retained by the schema table.
            sig={'fields':[[n,type_value(t.export(),names)]for n,t in checked.records[f['name']].args[0]],'result':type_value(checked.records[f['name']].export(),names),'effects':['pure']}
        require(len(sig['fields'])==len(f['members']),'NATIVE_RECORD_SIGNATURE','Schema field count differs from its constructor')
        fields=[];ir_fields=[]
        for member,(label,ty)in zip(f['members'],sig['fields'],strict=True):
            data=member['fields'];mark=annotation(data['type'],names)
            fields.append({'name':data['name'],'annotation':mark})
            ir_fields.append({'name':label,'s':native._span(member),'annotation_s':native._span(data['type']),'annotation':mark,'y':ty})
        source_schemas.append({'name':f['name'],'fields':fields})
        target_schemas.append({'name':f['name'],'s':native._span(row),'fields':ir_fields,'result':sig['result'],'effects':sig['effects']})
    table={s['name']:s for s in source_schemas};done=set()
    def visit(name,active):
        require(name not in active,'NATIVE_RECORD_RECURSIVE','Recursive record schemas need their own preservation proof')
        if name in done:return
        for field in table[name]['fields']:
            mark=field['annotation']
            if 'record'in mark:visit(mark['record'],active|{name})
            elif 'record_array'in mark:visit(mark['record_array']['element']['record'],active|{name})
        done.add(name)
    for name in names:visit(name,set())
    return source_schemas,target_schemas


def program_parts(source,compiled,input_types=None):
    input_types={}if input_types is None else input_types
    rows=compiled['typed_ir'];names={r['fields']['name']for r in rows if r['kind']=='record'}
    require(1<=len(names)<=16 and all(r['kind']in ({'record','input','let'}if input_types else {'record','let'})for r in rows),'NATIVE_RECORD_MODULE','Use closed concrete records followed by immutable bindings')
    seen_binding=False
    for row in rows:
        if row['kind']=='let':seen_binding=True
        if row['kind']=='record':require(not seen_binding,'NATIVE_RECORD_ORDER','Record definitions must precede immutable bindings')
    source_schemas,target_schemas=schema_parts(source,compiled)
    table={s['name']:s for s in source_schemas}
    src=[];ir=[];previous=set(input_types);base_names={n for n,t in input_types.items()if 'base'in t};atom_names={n for n in base_names if 'atom'in input_types[n]['base']};scalar_names={n for n in atom_names if 'scalar'in input_types[n]['base']['atom']};count=[0]
    for row in rows:
        if row['kind']in {'record','input'}:continue
        f=row['fields'];name=f['name'];a,b=expression(f['value'],count,previous,names,table,base_names,atom_names,scalar_names)
        ty=type_value(compiled['bindings'][name],names);d={'name':name,'rhs':a};target={'name':name,'s':native._span(row),'y':ty,'rhs':b}
        if f['type']is not None:
            mark=annotation(f['type'],names);d['annotation']=mark;target['annotation']={'syntax':mark,'s':native._span(f['type']),'y':ty}
        src.append(d);ir.append(target);previous.add(name)
        if 'base'in ty:
            base_names.add(name)
            if 'atom'in ty['base']:
                atom_names.add(name)
                if 'scalar'in ty['base']['atom']:scalar_names.add(name)
    require(1<=len(src)<=32 and src[-1]['name']=='result'and all(d['name']!='result'for d in src[:-1]),'NATIVE_RECORD_RESULT','End with an immutable result binding')
    return source_schemas,target_schemas,src,ir


def prepare(source,compiled,limits):
    require(not compiled['inputs'],'NATIVE_RECORD_INPUT','Use the separate record-input request profile')
    source_schemas,target_schemas,src,ir=program_parts(source,compiled)
    raw=arrays.complex_compiler.module_prefix(compiled['module'],compiled['version'])+b'\n'.join([*[schema_bytes(s)for s in source_schemas],*[binding_bytes(d)for d in src]])
    require(raw==source,'NATIVE_NONCANONICAL_SOURCE','Original record bytes differ from the admitted canonical spelling')
    lim=native._limits(limits);receipt=native.run_source(source,limits=lim)
    return {'format':native.EVIDENCE_FORMAT,'profile':PROFILE,'source_sha256':compiled['source_sha256'],'module_lock_sha256':native.digest(compiled['lock']),'typed_ir_sha256':native.digest(compiled['typed_ir']),'execution_plan_sha256':native.digest(compiled['execution_plan']),'compilation_identity':compiled['identity'],'source_map':'original-module-and-utf8-byte-spans/1','compilation':compiled,'native_source':deepcopy({'k':'record_bindings','schemas':source_schemas,'declarations':src}),'native_typed_ir':deepcopy({'schemas':target_schemas,'declarations':ir}),'limits':asdict(lim),'execution':arrays.trace(receipt,ir)}


def bytes_term(value):return str(list(native._name_bytes(value)))
def shape_term(shape):return 'none'if shape is None else '(some '+str(shape)+')'


def abstract_ty(value):
    if value == {'string': True}: return '.string'
    if 'record'in value:return '(.record '+bytes_term(value['record'])+')'
    if 'record_array'in value:
        v=value['record_array'];return '(.recordArray '+bytes_term(v['element']['record'])+' '+shape_term(v['shape'])+')'
    return '(.base '+arrays.ty(value['base'])+')'


def layout_rows(value,path=()):
    rows=[]
    for name,child in value.get('fields',[]):
        location=(*path,name)
        rows.append('(['+','.join(bytes_term(n)for n in location)+'], '+abstract_ty(child)+')')
        if 'record'in child:rows.extend(layout_rows(child,location))
        elif 'record_array'in child:rows.extend(layout_rows(child['record_array']['element'],location))
    return rows


def ty(value):
    if 'record_array'in value:
        v=value['record_array'];return '(CompilerRecords.checkedRecordArrayType schemas '+bytes_term(v['element']['record'])+' '+shape_term(v['shape'])+' ['+','.join(layout_rows(v['element']))+'])'
    if 'record'not in value:return abstract_ty(value)
    return '(CompilerRecords.checkedRecordType schemas '+bytes_term(value['record'])+' ['+','.join(layout_rows(value))+'])'

def ann(value):
    if value == {'string': True}: return '.string'
    if 'record'in value:return '(.record '+bytes_term(value['record'])+')'
    if 'record_array'in value:
        v=value['record_array'];return '(.recordArray '+bytes_term(v['element']['record'])+' '+str(v['shape'])+')'
    return '(.base '+arrays.ann(value['base'])+')'
def labels_term(values):return '['+','.join('none'if n is None else '(some '+bytes_term(n)+')'for n in values)+']'
def effects_term(values):return '['+','.join(bytes_term(v)for v in values)+']'
def fields_term(values):return '['+','.join('('+bytes_term(n)+','+ty(t)+')'for n,t in values)+']'


def schema_term(value,typed=False):
    if not typed:return '⟨'+bytes_term(value['name'])+',['+','.join('⟨'+bytes_term(f['name'])+','+ann(f['annotation'])+'⟩'for f in value['fields'])+']⟩'
    fields=['⟨'+bytes_term(f['name'])+','+native._lean_span(f['s'])+','+native._lean_span(f['annotation_s'])+','+ann(f['annotation'])+','+ty(f['y'])+'⟩'for f in value['fields']]
    return '⟨'+bytes_term(value['name'])+','+native._lean_span(value['s'])+',['+','.join(fields)+'],'+ty(value['result'])+','+effects_term(value['effects'])+'⟩'


def term(e,typed=False):
    k=e['k'];recur=lambda x:'('+term(x,typed)+')'
    if not typed:
        if k=='base':return '.base ('+arrays.term(e['a'])+')'
        if k=='name':return '.name '+bytes_term(e['v'])
        if k=='construct':return '.construct '+bytes_term(e['name'])+' '+labels_term(e['labels'])+' ['+','.join(recur(x)for x in e['args'])+']'
        if k=='field':return '.field '+recur(e['a'])+' '+bytes_term(e['name'])
        if k=='affine':return '.affine '+native._point_op(e)+' '+recur(e['a'])
        if k=='array':return '.array ['+','.join(recur(x)for x in e['items'])+']'
        if k=='index':return '.index '+recur(e['a'])+' ['+','.join(recur(x)for x in e['indices'])+']'
        if k=='builtin':return '.builtin '+arrays.op(e['op'])+' ['+','.join(recur(x)for x in e['args'])+']'
        if k=='un':return '.unary '+arrays.complex_compiler.unary_op(e['op'])+' '+recur(e['a'])
        if k=='bin':return '.binary '+arrays.complex_compiler.binary_op(e['op'])+' '+recur(e['l'])+' '+recur(e['r'])
        return '.conditional '+recur(e['c'])+' '+recur(e['t'])+' '+recur(e['o'])
    children=[]
    if k=='base':op='.base ('+arrays.term(e['a'],True)+')'
    elif k=='name':op='.name '+bytes_term(e['v'])
    elif k=='construct':
        sig=e['signature'];op='.construct '+bytes_term(e['name'])+' '+native._lean_span(e['callee_s'])+' '+labels_term(e['labels'])+' ['+','.join(native._lean_span(v)for v in e['argument_spans'])+'] '+str(e['positions'])+' '+fields_term(sig['fields'])+' '+ty(sig['result'])+' '+effects_term(sig['effects']);children=e['args']
    elif k=='field':op='.field '+bytes_term(e['name'])+' '+str(e['index']);children=[e['a']]
    elif k=='affine':
        callee,*strings=[native._lean_span(v)for v in e['sites']];op='.affine '+native._point_op(e)+' ⟨'+callee+',['+','.join(strings)+']⟩';children=[e['a']]
    elif k=='array':op='.array';children=e['items']
    elif k=='index':op='.index';children=[e['a'],*e['indices']]
    elif k=='builtin':op='.builtin '+arrays.op(e['op'])+' '+native._lean_span(e['callee_s']);children=e['args']
    elif k=='un':op='.unary '+arrays.complex_compiler.unary_op(e['op']);children=[e['a']]
    elif k=='bin':op='.binary '+arrays.complex_compiler.binary_op(e['op']);children=[e['l'],e['r']]
    else:op='.conditional';children=[e['c'],e['t'],e['o']]
    return '.node '+native._lean_span(e['s'])+' '+ty(e['y'])+' ('+op+') ['+','.join(recur(x)for x in children)+']'


def decl_term(d,typed=False):
    if not typed:return '⟨'+bytes_term(d['name'])+',('+term(d['rhs'])+'),'+('some '+ann(d['annotation'])if 'annotation'in d else 'none')+'⟩'
    a=d.get('annotation');mark='none'if a is None else 'some ⟨'+ann(a['syntax'])+','+native._lean_span(a['s'])+','+ty(a['y'])+'⟩'
    return '⟨'+bytes_term(d['name'])+','+native._lean_span(d['s'])+','+ty(d['y'])+','+mark+',('+term(d['rhs'],True)+')⟩'


def child_type(t):
    v=t['record_array'];shape=v['shape']
    return v['element']if shape is None or len(shape)==1 else {'record_array':{'element':v['element'],'shape':shape[1:]}}


def string_term(value):
    text = value.get('value')
    require(set(value) == {'kind', 'value'} and value['kind'] == 'string' and type(text) is str
            and all(32 <= ord(char) <= 126 for char in text),
            'NATIVE_RECORD_STRING', 'Use printable ASCII strings in the strict native request')
    return '.string ' + str(list(text.encode('ascii')))


def logical_payload(v,t,schemas):
    if t == {'string': True}: return string_term(v)
    if 'record_array'in t:
        # Keep the observed nesting when a forged wire flattens an axis. The
        # independent serialized-value check rejects the resulting mismatch.
        if v['kind']!='array':return logical_payload(v,t['record_array']['element'],schemas)
        return '.array ['+','.join('('+logical_payload(x,child_type(t),schemas)+')'for x in v['items'])+']'
    if 'record'in t and v['kind']=='array':return '.array ['+','.join('('+logical_payload(x,t,schemas)+')'for x in v['items'])+']'
    if 'base'in t:return '.base ⟨'+arrays.ty(t['base'])+',('+arrays.payload(v)+')⟩'
    schema=schemas[t['record']];values=[logical_payload(v['fields'][f['name']],f['y'],schemas)for f in schema['fields']]
    return '.record '+bytes_term(v['type'])+' ['+','.join('('+x+')'for x in values)+']'


def wire(v,schemas):
    if v['kind'] == 'string': return string_term(v)
    if v['kind']=='array':return '.array ['+','.join('('+wire(x,schemas)+')'for x in v['items'])+']'
    if v['kind']!='record':return '.base ('+arrays.wire(v)+')'
    known=[f['name']for f in schemas.get(v['type'],{}).get('fields',[])];names=[n for n in known if n in v['fields']]+sorted(set(v['fields'])-set(known))
    args='none'if 'type_arguments'not in v else '(some ['+','.join(str(list(canonical(a)))for a in v['type_arguments'])+'])'
    return '.record '+bytes_term(v['type'])+' '+args+' ['+','.join(bytes_term(n)for n in names)+'] ['+','.join('('+wire(v['fields'][n],schemas)+')'for n in names)+']'


def expected(e,schemas):
    o=e['execution'];status={'SUCCESS':'.success','FAILED':'.failure','RESOURCE_LIMIT':'.resource'}[o['status']]
    t=type_value(e['compilation']['bindings']['result'],set(schemas))
    value='none'if o['value']is None else 'some ⟨'+ty(t)+',('+logical_payload(o['value'],t,schemas)+')⟩'
    failure='none'if o['failure_span']is None else 'some '+native._lean_span(o['failure_span'])
    return '⟨'+status+','+native._lean_code(o['code'])+','+value+','+str(o['steps'])+',['+','.join(native._lean_event(x)for x in o['trace'])+'],'+failure+'⟩'


def requirements():
    modules,methods=arrays.requirements()
    return [*modules,MODULE],[*methods,MODULE+'.nominal_identity',MODULE+'.absent_field']


def render(e,original_source):
    c=e['compilation'];src=e['native_source'];target=e['native_typed_ir'];schemas={}
    names={s['name']for s in src['schemas']}
    for index,schema in enumerate(src['schemas']):
        if schema['name']in c['bindings']:
            types=[t for _,t in signature(c['bindings'][schema['name']],names)['fields']]
        else:
            types=[f['y']for f in target['schemas'][index]['fields']]
        schemas[schema['name']]={'name':schema['name'],'fields':[{'name':f['name'],'y':t}for f,t in zip(schema['fields'],types,strict=True)]}
    raw=original_source if original_source is not None else arrays.complex_compiler.module_prefix(c['module'],c['version'])+b'\n'.join([*[schema_bytes(s)for s in src['schemas']],*[binding_bytes(d)for d in src['declarations']]])
    expected_wire='none'if e['execution']['value']is None else 'some ('+wire(e['execution']['value'],schemas)+')'
    return f'''import {MODULE}
import Lean
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace {native.INPUT_NAMESPACE}
open SciCert.Language.V1
open CompilerNative

def nameBytes : List UInt8 := {list(c['module'].encode())}
def versionBytes : List UInt8 := {list(c['version'].encode())}
def originalBytes : List UInt8 := {list(raw)}
def schemas : List CompilerRecords.Schema := [{','.join(schema_term(s)for s in src['schemas'])}]
def schemaIR : List CompilerRecords.IRSchema := [{','.join(schema_term(s,True)for s in target['schemas'])}]
def declarations : List CompilerRecords.Decl := [{','.join(decl_term(d)for d in src['declarations'])}]
def instructions : List CompilerRecords.IRDecl := [{','.join(decl_term(d,True)for d in target['declarations'])}]
def start : Nat := (namedModulePrefix nameBytes versionBytes).length
def bindingStart : Nat := start+(schemas.map (fun s => s.bytes.length+1)).sum
def executionLimits : Limits := {native._lean_limits(e['limits'])}
def expected : CompilerRecords.Outcome := {expected(e,schemas)}
def expectedWire : Option CompilerRecords.Wire := {expected_wire}

def checks : Bool :=
  decide (sourceHeader nameBytes versionBytes = true ∧ namedModulePrefix nameBytes versionBytes ++ List.flatten (((schemas.map CompilerRecords.Schema.bytes) ++ (declarations.map CompilerRecords.Decl.bytes)).intersperse [10]) = originalBytes) &&
  decide (CompilerRecords.lowerProgram start schemas declarations = some (schemaIR,instructions)) &&
  decide (CompilerRecords.serialized schemas expected.value = expectedWire) &&
  decide (CompilerRecords.outcome (CompilerRecords.sourceDecls schemas [] executionLimits bindingStart declarations) = expected) &&
  decide (CompilerRecords.outcome (CompilerRecords.irDecls schemas [] executionLimits instructions) = expected)

theorem checked :
  (sourceHeader nameBytes versionBytes = true ∧ namedModulePrefix nameBytes versionBytes ++ List.flatten (((schemas.map CompilerRecords.Schema.bytes) ++ (declarations.map CompilerRecords.Decl.bytes)).intersperse [10]) = originalBytes) ∧
  (CompilerRecords.lowerProgram start schemas declarations = some (schemaIR,instructions)) ∧
  (CompilerRecords.serialized schemas expected.value = expectedWire) ∧
  (CompilerRecords.outcome (CompilerRecords.sourceDecls schemas [] executionLimits bindingStart declarations) = expected) ∧
  (CompilerRecords.outcome (CompilerRecords.irDecls schemas [] executionLimits instructions) = expected) := by
  -- This precheck only rejects candidates. Acceptance still requires the
  -- kernel-reduced proof of checks = true below, with no native_decide axiom.
  run_tac
    let value ← unsafe Lean.Meta.evalExpr Bool (Lean.mkConst ``Bool) (Lean.mkConst ``checks)
    unless value do
      throwError "Native record validation rejected"
  have passed : checks = true := by
    decide +kernel
  simpa only [checks, Bool.and_eq_true_iff, decide_eq_true_eq, and_assoc] using passed

theorem source_bytes : (sourceHeader nameBytes versionBytes = true ∧ namedModulePrefix nameBytes versionBytes ++ List.flatten (((schemas.map CompilerRecords.Schema.bytes) ++ (declarations.map CompilerRecords.Decl.bytes)).intersperse [10]) = originalBytes) := checked.1
theorem typed_translation : (CompilerRecords.lowerProgram start schemas declarations = some (schemaIR,instructions)) := checked.2.1
theorem serialized_values : (CompilerRecords.serialized schemas expected.value = expectedWire) := checked.2.2.1
theorem source_replay : (CompilerRecords.outcome (CompilerRecords.sourceDecls schemas [] executionLimits bindingStart declarations) = expected) := checked.2.2.2.1
theorem ir_replay : (CompilerRecords.outcome (CompilerRecords.irDecls schemas [] executionLimits instructions) = expected) := checked.2.2.2.2
theorem meaning_preservation : CompilerRecords.outcome (CompilerRecords.sourceDecls schemas [] executionLimits bindingStart declarations) = CompilerRecords.outcome (CompilerRecords.irDecls schemas [] executionLimits instructions) := source_replay.trans ir_replay.symm
theorem conclusion : (sourceHeader nameBytes versionBytes = true ∧ namedModulePrefix nameBytes versionBytes ++ List.flatten (((schemas.map CompilerRecords.Schema.bytes) ++ (declarations.map CompilerRecords.Decl.bytes)).intersperse [10]) = originalBytes) ∧ CompilerRecords.lowerProgram start schemas declarations = some (schemaIR,instructions) ∧ CompilerRecords.outcome (CompilerRecords.sourceDecls schemas [] executionLimits bindingStart declarations) = CompilerRecords.outcome (CompilerRecords.irDecls schemas [] executionLimits instructions) ∧ CompilerRecords.serialized schemas expected.value = expectedWire := ⟨source_bytes,typed_translation,meaning_preservation,serialized_values⟩
{chr(10).join('#print axioms '+n for n in INPUTS)}
end {native.INPUT_NAMESPACE}
'''


def prove(source,evidence,installation,proof_path,budget):
    modules,methods=requirements()
    return native.check_owned_source(installation,modules,methods,INPUTS,render(evidence,source),proof_path,budget,
        helpers=[*native._helpers(),Path(__file__),Path(arrays.__file__),Path(arrays.complex_compiler.__file__),Path(arrays.complex_compiler.calls.__file__),Path(arrays.complex_compiler.linked.__file__)])
