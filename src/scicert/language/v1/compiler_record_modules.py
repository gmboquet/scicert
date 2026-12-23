"""Original-file compiler projection for checked concrete nominal modules.

Internal evidence only: public profile dispatch and installed replay are separate.
"""
from copy import deepcopy
from dataclasses import asdict
from pathlib import Path
from itertools import groupby
import re

from . import compiler_record_linking as linking, compiler_modules as modules
from . import compiler_record_globals as globals_compiler
from .compiler import compile_source, canonical
from .modules import resolve, validate_lock, _artifact_document
from .parser import parse
from .ast import export
from .checker import check

syntax = linking.syntax
records = linking.records
requests = syntax.record_inputs
native = linking.native
require = syntax.require
MODULE = 'SciCert.Language.V1.CompilerRecordModules'
REQUEST_MODULE = 'SciCert.Language.V1.CompilerRecordModuleRequests'
LAYOUT_MODULE = 'SciCert.Language.V1.CompilerRecordLayout'
FORMAT = 'scicert-selected-record-module-execution/1'
NAMESPACE = 'RecordModuleExecution'
NAMES = ['source_files', 'adopted_imports', 'adopted_exports', 'typed_translation',
         'request_normalization', 'original_request', 'serialized_request', 'serialized_values',
         'source_replay', 'ir_replay', 'validator_fuel', 'original_positions', 'meaning_preservation']
INPUTS = [NAMESPACE + '.' + n for n in NAMES]
KINDS = {'record': 'schema', 'input': 'input', 'function': 'function', 'let': 'binding'}


def attachments(source, dependencies, module_lock):
    raws = (source, *dependencies)
    require(len(raws) <= 16 and all(type(r) is bytes and r.isascii() and len(r) <= 8192 for r in raws),
            'NATIVE_MODULE_SOURCE', 'Use at most sixteen bounded ASCII original source files')
    if dependencies:
        require(type(module_lock) is bytes and module_lock, 'NATIVE_MODULE_LOCK_REQUIRED',
                'Select an independent original module lock')
        validate_lock(source, module_lock, dependencies)
        lock = _artifact_document(module_lock)
    else:
        require(module_lock is None, 'NATIVE_MODULE_LOCK_UNUSED', 'A single original file has no import selections')
        lock = resolve(source).lock
    require(not any('package_interface_sha256' in e for m in lock['modules'] for e in m['imports']),
            'NATIVE_UNSUPPORTED_MODULE', 'Use source-backed selected imports')
    parsed = {m.source_sha256: m for m in map(parse, raws)}
    return lock, parsed


def same_syntax(module, encoded):
    """Check the complete syntax before asking Lean to recover original locations.

    The internal spelling supplies addresses for the existing interpreter.
    It never replaces the input to compilation, execution, hashing or replay.
    """
    if encoded == module.source:
        return True
    if len(encoded) > 8192:
        return False

    def structure(value):
        if isinstance(value, list):
            return [structure(v) for v in value]
        if isinstance(value, dict):
            if set(value) == {'start', 'end', 'line', 'column'}:
                return None
            return {key: structure(v) for key, v in value.items()}
        return value

    recovered = parse(encoded)
    return ((module.name, module.version, module.language) ==
            (recovered.name, recovered.version, recovered.language)
            and structure(export(module.declarations)) == structure(export(recovered.declarations)))


def original_node(node, original):
    """Restore source spellings/annotations while keeping exported inferred types."""
    originals = {}
    def collect(x):
        if isinstance(x, dict):
            if 'kind' in x and 'span' in x:
                originals[x['kind'], x['span']['start'], x['span']['end']] = x
            for v in x.values(): collect(v)
        elif isinstance(x, list):
            for v in x: collect(v)
    collect(export(original))

    def reference(x):
        # Recover qualified reads even when an alias and its member are
        # separated by comments or whitespace in the original.
        parts = []
        while x['kind'] == 'field':
            parts.append(x['fields']['name'])
            x = x['fields']['value']
        require(x['kind'] == 'name', 'NATIVE_NAME_SCOPE', 'Expected a source name or qualified field path')
        return '.'.join([x['fields']['name'], *reversed(parts)])

    def restore(x):
        if isinstance(x, list): return [restore(v) for v in x]
        if not isinstance(x, dict): return x
        x = {k: restore(v) for k, v in x.items()}
        if x.get('kind') == 'name':
            bounds = x['span']['start'], x['span']['end']
            spelling = originals.get(('name', *bounds)) or originals.get(('field', *bounds))
            require(spelling is not None, 'NATIVE_NAME_SCOPE', 'Missing original lexical name')
            x['fields']['name'] = reference(spelling)
        elif x.get('kind') == 'type':
            original_type = originals[x['kind'], x['span']['start'], x['span']['end']]
            x['fields'] = deepcopy(original_type['fields'])
        return x
    return restore(deepcopy(node))


def canonical_annotation(a, names):
    a = deepcopy(a)
    if 'record' in a: a['record'] = names[a['record']]
    elif 'record_array' in a: a['record_array']['element'] = canonical_annotation(a['record_array']['element'], names)
    return a


def encode(e):
    k = e['k']
    if k in {'name', 'invoke', 'construct'}:
        if k == 'name': return modules.ident(e['v'])
        n = e['callee'] if k == 'invoke' else e['name']
        return modules.ident(n) + b'(' + b', '.join((native._name_bytes(n)+b'=' if n is not None else b'') + encode(x)
            for n, x in zip(e['labels'], e['args'], strict=True)) + b')'
    if k == 'field': return encode(e['a']) + b'.' + native._name_bytes(e['name'])
    if k == 'base': return linking.arrays.encode(e['a'])
    if k == 'affine': return e['op'].encode()+b'('+encode(e['a'])+b', "'+e['chart'].encode()+b'"'+(b', "'+e['origin'].encode()+b'"' if e['op']=='affine_point' else b'')+b')'
    if k == 'array': return b'[' + b', '.join(map(encode, e['items'])) + b']'
    if k == 'index': return encode(e['a'])+b'['+b', '.join(map(encode,e['indices']))+b']'
    if k == 'builtin': return e['op'].encode()+b'('+b', '.join(map(encode,e['args']))+b')'
    if k == 'un': return b'('+e['op'].encode()+(b' ' if e['op']=='not' else b'')+encode(e['a'])+b')'
    if k == 'bin':
        op=e['op'].encode();op=b' '+op+b' ' if e['op']in {'and','or'} else op
        return b'('+encode(e['l'])+op+encode(e['r'])+b')'
    return b'(if '+encode(e['c'])+b' then '+encode(e['t'])+b' else '+encode(e['o'])+b')'


def ann_bytes(a):
    if 'record' in a: return modules.ident(a['record'])
    if 'record_array' in a:
        v=a['record_array'];shape=v['shape']
        sizes=b''.join(b','+str(n).encode() for n in shape) if len(shape)<=1 else b',['+b','.join(str(n).encode() for n in shape)+b']'
        return b'Array<'+ann_bytes(v['element'])+sizes+b'>'
    return records.ann_bytes(a)


def binding_bytes(d):
    return b'let '+native._name_bytes(d['name'])+(b': '+ann_bytes(d['annotation']) if 'annotation'in d else b'')+b' = '+encode(d['rhs'])+b';'


def fn_bytes(f):
    return b'fn '+native._name_bytes(f['name'])+b'('+b', '.join(native._name_bytes(p['name'])+b': '+ann_bytes(p['ann']) for p in f['params'])+b') -> '+ann_bytes(f['result'])+(b'' if f['limit']is None else b' limit('+str(f['limit']).encode()+b')')+b' { '+b''.join(binding_bytes(d)+b' ' for d in f['locals'])+b'return '+encode(f['ret'])+b'; }'


def file_bytes(f):
    it={k:iter(f[key]) for k,key in [('schema','schemas'),('input','inputs'),('function','functions'),('binding','declarations')]}
    def row(kind):
        x=next(it[kind])
        if kind=='schema':return b'record '+native._name_bytes(x['name'])+b' { '+b''.join(native._name_bytes(v['name'])+b': '+ann_bytes(v['annotation'])+b'; ' for v in x['fields'])+b'}'
        if kind=='input':return b'input '+native._name_bytes(x['name'])+b': '+ann_bytes(x['annotation'])+b';'
        return fn_bytes(x) if kind=='function' else binding_bytes(x)
    return modules.prefix(f)+b'\n'.join(row(k) for k in f['order'])


def tagged(value, base):
    if isinstance(value, list): return [tagged(v, base) for v in value]
    if not isinstance(value, dict): return value
    return {k: [base+n for n in v] if k in {'s','ann_s','annotation_s','result_s','ret_s','callee_s'} else
            [[base+n for n in s] for s in v] if k in {'arg_s','argument_spans','sites'} else tagged(v,base) for k,v in value.items()}


def link_expression(e, names, bound):
    e=deepcopy(e)
    def visit(x):
        if isinstance(x, dict):
            if x.get('k')=='name' and x['v'] not in bound: x['v']=names[x['v']]
            if x.get('k')=='invoke': x['signature']['name']=names[x['signature']['name']]
            if x.get('k')=='construct': x['name']=names[x['name']]
            for v in x.values(): visit(v)
        elif isinstance(x,list):
            for v in x: visit(v)
    visit(e);return e


def _projection(c, parsed, dependencies, count, *, original_only=False):
    """Build linked IR from the adopted rows, recovering omitted syntax separately.

    A reduced dependency still needs every declaration to recover its byte
    offsets. Re-elaborating it as a root never supplies inputs or runs a body.
    """
    lock = c['lock']
    source = parsed[lock['root']['source_sha256']].source
    rows=c['typed_ir'];symbols=lock['symbols']
    require(len(rows)==len(symbols) and 1<=len(rows)<=80 and all(r['kind']in KINDS for r in rows),
            'NATIVE_RECORD_MODULE_SOURCE','Use concrete schemas, exact inputs, pure functions and immutable globals')
    entries={s['linked_name']:r for s,r in zip(symbols,rows,strict=True)}
    canonical_names={s['linked_name'] for s in symbols if s['kind']=='record'}
    require((original_only or canonical_names) and len(canonical_names) <= 16,
            'NATIVE_RECORD_MODULE_SOURCE', 'Use one to sixteen concrete record schemas in the selected program')
    by_module={}
    for s in symbols:by_module.setdefault(s['source_sha256'],[]).append(s)
    checked=None;schema_context={};schema_signatures={}
    for s in symbols:
        if s['kind']!='record':continue
        n=s['linked_name'];r=entries[n]
        require(not r['fields']['generics'] and len(r['fields']['members'])<=16,'NATIVE_RECORD_GENERIC','Use concrete bounded record schemas')
        if n in c['bindings']:sig=records.signature(c['bindings'][n],canonical_names)
        else:
            if checked is None: checked=check(resolve(source,dependencies).module)
            ty=checked.records[n];sig={'fields':[[n,records.type_value(t.export(),canonical_names)] for n,t in ty.args[0]],'result':records.type_value(ty.export(),canonical_names),'effects':['pure']}
        schema_signatures[n]=sig
        schema_context[n]={'name':n,'fields':[{'name':m['fields']['name'],'annotation':records.annotation(m['fields']['type'],canonical_names)} for m in r['fields']['members']]}
    target={'schemas':[],'inputs':[],'functions':[],'declarations':[]};files=[];exports=[];global_types=[]
    for index,selected in enumerate(lock['modules']):
        if original_only and selected['source_sha256'] != lock['root']['source_sha256']:
            continue
        m = parsed[selected['source_sha256']]
        own_rows = by_module.get(m.source_sha256, [])
        declarations = [d for d in m.declarations if d.kind != 'import']
        own_names = {row['original_name'] for row in own_rows}
        ds = [d for d in declarations if d['name'] in own_names]
        require(len(ds) == len(own_rows), 'NATIVE_MODULE_SYMBOLS', 'Missing original record-module declaration')
        own={s['original_name']:s['linked_name'] for s in own_rows};names=dict(own);edges=[];started=False
        for d in m.declarations:
            if d.kind!='import':started=True;continue
            require(not started,'NATIVE_MODULE_IMPORTS','Put imports before declarations')
            edge=next(e for e in selected['imports'] if e['namespace']==(d['alias'] or d['name']))
            item = {'target': {k: edge[k] for k in ['name', 'version', 'source_sha256']}, 'alias': d['alias']}
            if 'only' in d.fields:
                item['only'] = list(d['only'])
            edges.append(item)
            for symbol in by_module.get(edge['source_sha256'], []):
                label = symbol['original_name']
                if 'only' not in item or label in item['only']:
                    names[edge['namespace'] + '.' + label] = symbol['linked_name']
        type_names={n:t for n,t in names.items() if t in canonical_names};names_for_types=canonical_names|set(type_names)
        callables={n:syntax.signature(n,c['bindings'][t],canonical_names) for n,t in names.items() if entries[t]['kind']=='function'}
        globals={n:records.type_value(c['inputs'][t] if entries[t]['kind']=='input' else c['bindings'][t],canonical_names) for n,t in names.items() if entries[t]['kind']in {'input','let'}}
        f={'id':{'name':m.name,'version':m.version,'source_sha256':m.source_sha256},'edges':edges,'order':[],'schemas':[],'inputs':[],'functions':[],'declarations':[]}
        local_functions=[]
        def expr(node,locals):return syntax.expression(node,count,{**globals,**locals},names_for_types,schema_context,callables)
        def binding(node,locals,bound=None):
            data=node['fields'];n=data['name'];require(n not in locals,'NATIVE_RECORD_GLOBAL_SCOPE','Parameters and immutable locals must be unique')
            a,b=expr(data['value'],locals);ty=bound or records.type_value(data['value']['type'],canonical_names)
            src={'name':n,'rhs':a};ir={'name':n,'s':native._span(node),'y':ty,'rhs':b}
            if data['type']is not None:
                mark=records.annotation(data['type'],names_for_types)
                ty=syntax.annotation_type(canonical_annotation(mark,type_names),schema_context)
                src['annotation']=mark;ir['y']=ty;ir['annotation']={'syntax':mark,'s':native._span(data['type']),'y':ty}
            locals[n]=ty;return src,ir
        for original,symbol in zip(ds,own_rows,strict=True):
            n=symbol['linked_name'];node=original_node(entries[n],original);node['fields']['name']=symbol['original_name'];data=node['fields']
            require(node['span']==symbol['span'] and node['kind']==symbol['kind'] and original.kind==symbol['kind'] and original['name']==symbol['original_name'], 'NATIVE_MODULE_SYMBOLS','Original symbol name, kind or span changed')
            exports.append({'owner':f['id'],'name':symbol['original_name'],'linked':n,'kind':KINDS[symbol['kind']],'span':native._span(node)})
            f['order'].append(KINDS[node['kind']])
            if node['kind']=='record':
                sig=schema_signatures[n];fields=[];ir_fields=[]
                require(len(data['members'])==len(sig['fields']),'NATIVE_RECORD_SIGNATURE','Schema field count differs from exported layout')
                for member,(label,ty) in zip(data['members'],sig['fields'],strict=True):
                    mark=records.annotation(member['fields']['type'],names_for_types)
                    fields.append({'name':member['fields']['name'],'annotation':mark})
                    ir_fields.append({'name':label,'s':native._span(member),'annotation_s':native._span(member['fields']['type']),'annotation':mark,'y':ty})
                f['schemas'].append({'name':symbol['original_name'],'fields':fields})
                target['schemas'].append(tagged({'name':n,'s':native._span(node),'fields':ir_fields,'result':sig['result'],'effects':sig['effects']},index*modules.STRIDE))
            elif node['kind']=='input':
                mark=records.annotation(data['type'],names_for_types);f['inputs'].append({'name':symbol['original_name'],'annotation':mark})
                target['inputs'].append(tagged({'name':n,'s':native._span(node),'ann_s':native._span(data['type']),'annotation':mark,'y':globals[symbol['original_name']]},index*modules.STRIDE))
            elif node['kind']=='function':
                require(not data['generics'] and data['effects'] in ([],['pure']) and data['body'] and data['body'][-1]['kind']=='return' and all(d['kind']=='let' for d in data['body'][:-1]),'NATIVE_GRAPH_BODY','Use monomorphic pure functions, immutable locals and a final return')
                sig=callables[symbol['original_name']];mark=records.annotation(data['result'],names_for_types)
                src={'name':symbol['original_name'],'params':[],'result':mark,'locals':[],'limit':None}
                ir={'name':n,'s':native._span(node),'params':[],'result':mark,'result_s':native._span(data['result']),'y':sig['result'],'locals':[],'limit':None};visible={}
                if data['limit']is not None:
                    limit=data['limit'];text=limit['fields'].get('text')
                    require(limit['kind']=='number' and type(text)is str and text.isdecimal() and len(text)<=5 and int(text)<=65536,'NATIVE_GRAPH_LIMIT','Use bounded literal recursive fuel')
                    src['limit']=int(text);ir['limit']={'s':native._span(limit),'n':int(text)}
                for param,(formal,ty) in zip(data['parameters'],sig['params'],strict=True):
                    require(param['fields']['name']==formal,'NATIVE_GRAPH_SIGNATURE','Parameter names differ from exported signature')
                    mark=records.annotation(param['fields']['type'],names_for_types)
                    src['params'].append({'name':formal,'ann':mark});ir['params'].append({'name':formal,'ann':mark,'s':native._span(param),'ann_s':native._span(param['fields']['type']),'y':ty});visible[formal]=ty
                bound=set(visible)
                for d in data['body'][:-1]:
                    a,b=binding(d,visible);src['locals'].append(a);b['rhs']=link_expression(b['rhs'],names,bound);ir['locals'].append(b);bound.add(b['name'])
                ret=data['body'][-1];src['ret'],ir['ret']=expr(ret['fields']['value'],visible);ir['ret']=link_expression(ir['ret'],names,bound);ir['ret_s']=native._span(ret)
                f['functions'].append(src);local_functions.append(ir)
            else:
                a,b=binding(node,{},globals[symbol['original_name']]);f['declarations'].append(a);b['name']=n;b['rhs']=link_expression(b['rhs'],names,set());global_types.append([n,b['y']]);target['declarations'].append(tagged(b,index*modules.STRIDE))
        groups=modules.gl.groups(f['functions'],f['declarations'])
        for ir,src in zip(local_functions,f['functions'],strict=True):
            group,recursive=groups[src['name']];ir['group']=[names[n] for n in group];ir['recursive']=recursive;target['functions'].append(tagged(ir,index*modules.STRIDE))
        if len(ds) != len(declarations):
            require(not original_only and m.source_sha256 != lock['root']['source_sha256'],
                    'NATIVE_MODULE_SYMBOLS', 'The root must represent every declaration')
            full, deps = modules.complete_compilation(m, parsed, lock)
            [f], _, _, _ = _projection(full, parsed, deps, count, original_only=True)
        require(same_syntax(m, file_bytes(f)), 'NATIVE_RECORD_SYNTAX',
                'Record lowering changed a declaration, operator, label or expression in the original')
        files.append(f)
    return files, exports, target, global_types


def prepare(source, dependencies=(), module_lock=None, inputs=None, limits=None, original_request=None, *, compilation=None):
    dependencies=tuple(dependencies);lock,parsed=attachments(source,dependencies,module_lock)
    c=compile_source(source,dependencies) if compilation is None else compilation
    require(canonical(lock)==canonical(c['lock']), 'NATIVE_MODULE_LOCK', 'The selected original lock differs from compilation')
    declarations = [d for m in parsed.values() for d in m.declarations if d.kind != 'import']
    require(1 <= len(declarations) <= 80 and all(d.kind in KINDS for d in declarations),
            'NATIVE_RECORD_MODULE_SOURCE', 'Use up to eighty original records, inputs, functions and bindings')
    files, exports, target, global_types = _projection(c, parsed, dependencies, [0])
    require(len(target['inputs'])<=16 and len(target['functions'])<=16 and 1<=len(target['declarations'])<=32,'NATIVE_RECORD_MODULE_SOURCE','Use at most sixteen inputs/functions and thirty-two globals')
    values,packet=requests.request_packet(inputs,original_request);lim=native._limits(limits)
    receipt=native.run_source(source,dependencies=dependencies,inputs=values,limits=lim);diag=receipt['diagnostic']
    require(not diag or not diag['code'].startswith('INPUT_') and diag['span'] is not None and not(diag['code']=='RESOURCE_LIMIT' and receipt['steps']==0),'NATIVE_RECORD_INPUT_REQUEST','Supply every declared input with exactly matching nominal types, fields, kinds and shapes within normalization limits')
    return {'format':FORMAT,'compilation':c,'adopted_lock':lock,'original_files':[{'id':{'name':m.name,'version':m.version,'source_sha256':m.source_sha256},'source_utf8':m.source.decode('ascii')} for m in parsed.values()],
            'source':{'root':lock['root'],'files':files,'exports':exports},'target':target,'global_types':global_types,'limits':asdict(lim),'inputs':receipt['inputs'] or {},'input_request_bytes':packet.decode('ascii'),
            'request_values':[{'name':i['name'],'y':i['y'],'value':receipt['inputs'][i['name']]} for i in target['inputs']],
            'execution':modules.trace(receipt,files,target['functions'],target['declarations']),'public_execution_admitted':False}


def ann(a):
    if 'record' in a:return '(.record '+linking.reference_term(a['record'])+')'
    if 'record_array' in a:return '(.recordArray '+linking.reference_term(a['record_array']['element']['record'])+' '+str(a['record_array']['shape'])+')'
    return records.ann(a)


def schema_term(s,typed=False):
    if not typed:return '⟨'+records.bytes_term(s['name'])+',['+','.join('⟨'+records.bytes_term(f['name'])+','+ann(f['annotation'])+'⟩' for f in s['fields'])+']⟩'
    fs=['⟨'+records.bytes_term(f['name'])+','+native._lean_span(f['s'])+','+native._lean_span(f['annotation_s'])+','+ann(f['annotation'])+','+records.ty(f['y'])+'⟩' for f in s['fields']]
    return '⟨'+records.bytes_term(s['name'])+','+native._lean_span(s['s'])+',['+','.join(fs)+'],'+records.ty(s['result'])+','+records.effects_term(s['effects'])+'⟩'


def input_term(i,typed=False):
    start=records.bytes_term(i['name'])+','
    if typed:start+=native._lean_span(i['s'])+','+native._lean_span(i['ann_s'])+','
    return '⟨'+start+ann(i['annotation'])+(','+records.ty(i['y']) if typed else '')+'⟩'


def decl_term(d,typed=False):
    n=records.bytes_term(d['name'])
    if not typed:return '⟨'+n+',('+linking.term(d['rhs'])+'),'+('some '+ann(d['annotation']) if 'annotation'in d else 'none')+'⟩'
    a=d.get('annotation');mark='none' if a is None else 'some ('+native._lean_span(a['s'])+','+ann(a['syntax'])+','+records.ty(a['y'])+')'
    return '⟨'+n+','+native._lean_span(d['s'])+','+records.ty(d['y'])+',('+linking.term(d['rhs'],True)+'),'+mark+'⟩'


def fn_term(f,typed=False):
    n=records.bytes_term(f['name'])
    if not typed:
        ps='['+','.join('⟨'+records.bytes_term(p['name'])+','+ann(p['ann'])+'⟩' for p in f['params'])+']'
        lim='none' if f['limit'] is None else 'some '+str(f['limit'])
        return '⟨'+n+','+ps+','+ann(f['result'])+','+lim+',['+','.join(decl_term(d) for d in f['locals'])+'],('+linking.term(f['ret'])+')⟩'
    ps='['+','.join('⟨'+records.bytes_term(p['name'])+','+native._lean_span(p['s'])+','+native._lean_span(p['ann_s'])+','+ann(p['ann'])+','+records.ty(p['y'])+'⟩' for p in f['params'])+']'
    lim='none' if f['limit'] is None else 'some ('+native._lean_span(f['limit']['s'])+','+str(f['limit']['n'])+')'
    group='['+','.join(records.bytes_term(n) for n in f['group'])+']'
    return '⟨'+n+','+native._lean_span(f['s'])+','+ps+','+native._lean_span(f['result_s'])+','+ann(f['result'])+','+records.ty(f['y'])+','+lim+',['+','.join(decl_term(d,True) for d in f['locals'])+'],'+native._lean_span(f['ret_s'])+',('+linking.term(f['ret'],True)+'),'+group+','+str(f['recursive']).lower()+'⟩'


def file_term(f):
    edges='['+','.join('⟨'+modules.id_term(e['target'])+','+('none' if e['alias'] is None else 'some '+records.bytes_term(e['alias']))+'⟩' for e in f['edges'])+']'
    return '⟨'+modules.id_term(f['id'])+','+edges+',['+','.join('.'+r for r in f['order'])+'],['+','.join(schema_term(s) for s in f['schemas'])+'],['+','.join(input_term(i) for i in f['inputs'])+'],['+','.join(fn_term(x) for x in f['functions'])+'],['+','.join(decl_term(d) for d in f['declarations'])+'],'+modules.selection_term(f['edges'])+'⟩'


def export_term(e):
    return '⟨'+modules.id_term(e['owner'])+','+records.bytes_term(e['name'])+','+records.bytes_term(e['linked'])+',.'+e['kind']+','+native._lean_span(e['span'])+'⟩'


def schema_table(e):
    # Result/request wire interpretation must not depend on a submitted target
    # schema's labels or identity. The fresh compilation gate binds this table.
    c=e['compilation'];names={r['fields']['name'] for r in c['typed_ir'] if r['kind']=='record'}
    schemas={r['fields']['name']:{'name':r['fields']['name'],'fields':[
        {'name':m['fields']['name'],'annotation':records.annotation(m['fields']['type'],names)}
        for m in r['fields']['members']]} for r in c['typed_ir'] if r['kind']=='record'}
    table={}
    for n,s in schemas.items():
        fields=records.signature(c['bindings'][n],names)['fields'] if n in c['bindings'] else [
            (f['name'],syntax.annotation_type(f['annotation'],schemas)) for f in s['fields']]
        table[n]={'name':n,'fields':[{'name':label,'y':ty} for label,ty in fields]}
    return table


def requirements():
    owned,methods=linking.requirements()
    # The owned import recipe is compiled in order. Parser imports RationalText,
    # which is already supplied by the record request decoder.
    parser = 'SciCert.Language.V1.Parser'
    return [*owned,MODULE,REQUEST_MODULE,parser,LAYOUT_MODULE],[*methods,MODULE+'.unselected_modules_do_not_execute',REQUEST_MODULE+'.original_request_document_sound']


def bytes_term(value):
    """Retain exact bytes while avoiding expanded runs of document whitespace."""
    pieces=[];literal=[]
    for byte,run in groupby(value):
        run=list(run)
        if len(run)<8:
            literal.extend(run)
            continue
        if literal:
            pieces.append(str(literal));literal=[]
        pieces.append('(List.replicate '+str(len(run))+' ('+str(byte)+' : UInt8))')
    if literal:pieces.append(str(literal))
    return '('+' ++ '.join(pieces)+')' if pieces else '[]'


def render(e,source,*,dependencies=(),module_lock=None,original_inputs=None,original_request=None):
    lock,parsed=attachments(source,tuple(dependencies),module_lock)
    src=e['source'];target=e['target'];table=schema_table(e)
    _,packet=requests.request_packet(original_inputs,original_request)
    originals=['('+modules.id_term({k:m[k] for k in ['name','version','source_sha256']})+','+str(list(parsed[m['source_sha256']].source))+')' for m in lock['modules']]
    adopted_exports=[{'owner':{'name':x['module'],'version':x['version'],'source_sha256':x['source_sha256']},'name':x['original_name'],'linked':x['linked_name'],'kind':KINDS[x['kind']],'span':[x['span']['start'],x['span']['end']]} for x in lock['symbols']]
    adopted=[]
    for m in lock['modules']:
        choices='['+','.join('('+linking.reference_term(x['namespace'])+','+modules.id_term({k:x[k] for k in ['name','version','source_sha256']})+')' for x in m['imports'])+']'
        adopted.append('('+modules.id_term({k:m[k] for k in ['name','version','source_sha256']})+','+choices+')')
    indices={f['id']['source_sha256']:i for i,f in enumerate(src['files'])};expected=deepcopy(e)
    for row in expected['execution']['trace']:
        sha=row.pop('source_sha256');row['span']=[n+indices[sha]*modules.STRIDE for n in row['span']]
    if expected['execution']['failure_span'] is not None:
        sha=expected['execution']['failure_source_sha256'];expected['execution']['failure_span']=[n+indices[sha]*modules.STRIDE for n in expected['execution']['failure_span']]
    outcome='⟨true,'+records.expected(expected,table)[1:]
    wire='none' if e['execution']['value'] is None else 'some ('+records.wire(e['execution']['value'],table)+')'
    wire_trace=['⟨'+str(list(r['source_sha256'].removeprefix('sha256:').encode()))+','+native._lean_event({k:v for k,v in r.items() if k!='source_sha256'})+'⟩' for r in e['execution']['trace']]
    failed=e['execution']['failure_span'];wire_failure='none' if failed is None else 'some ('+str(list(e['execution']['failure_source_sha256'].removeprefix('sha256:').encode()))+','+native._lean_span(failed)+')'
    recorded=e['input_request_bytes'].encode('ascii');recorded_term='originalRequestBytes' if recorded==packet else bytes_term(recorded)
    request='['+','.join('('+records.bytes_term(v['name'])+',⟨'+records.ty(v['y'])+',('+records.logical_payload(v['value'],v['y'],table)+')⟩)' for v in e['request_values'])+']'
    source_run='program.bind (fun p => CompilerRecordLayout.sourceExecution p globalTypes executionLimits requestValues)'
    ir_run='program.bind (fun p => CompilerRecordLayout.irExecution p globalTypes executionLimits requestValues translation)'
    props=[
        '(program.isSome = true)',
        '(root = adoptedRoot ∧ files.map (fun f => (f.id,f.edges.map (fun edge => (edge.scope,edge.target)))) = adoptedImports ∧ files.map (fun f => f.selections) = adoptedSelections)',
        '(exports = adoptedExports)',
        '(program.bind (fun p => CompilerRecordLayout.lower p globalTypes) = some translation)',
        '(selected.bind (fun p => do CompilerRecordInputs.checkedRequest p.schemas executionLimits (← CompilerRecordModules.requestInputs p) requestValues) = some requestValues)',
        '(selected.bind (fun p => CompilerRecordModuleRequests.decodeRequestBytes root p executionLimits originalRequestBytes) = some requestValues ∧ recordedRequestBytes = originalRequestBytes)',
        '(CompilerRecordInputs.serializedRequest schemas requestValues = some recordedWireRequest)',
        '(CompilerRecords.serialized schemas expected.value = expectedWire)',
        '('+source_run+' = some expected)',
        '('+ir_run+' = some expected)',
        '(expected.validatorValid = true)',
        '(program.bind (fun p => CompilerRecordLayout.originalTrace p expected.trace) = some expectedTrace ∧ program.bind (fun p => CompilerRecordLayout.originalFailure p expected.failureSpan) = some expectedFailure)',
    ]
    conjunction=' ∧\n    '.join(props);checks=' &&\n    '.join('decide '+p for p in props)
    thms='\n'.join('theorem '+n+' : '+p+' := checked'+'.2'*i+('.1' if i<len(props)-1 else '') for i,(n,p) in enumerate(zip(NAMES[:-1],props,strict=True)))
    proof = f'''import {LAYOUT_MODULE}
import Lean
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
set_option pp.maxSteps 2000
namespace {NAMESPACE}
open SciCert.Language.V1
open CompilerNative

def root : CompilerLinked.Id := {modules.id_term(src['root'])}
def adoptedRoot : CompilerLinked.Id := {modules.id_term(lock['root'])}
def files : List CompilerRecordLinking.File := [{','.join(file_term(f) for f in src['files'])}]
def originalFiles : List (CompilerLinked.Id × List UInt8) := [{','.join(originals)}]
def exports : List CompilerRecordLinking.Export := [{','.join(export_term(x) for x in src['exports'])}]
def adoptedExports : List CompilerRecordLinking.Export := [{','.join(export_term(x) for x in adopted_exports)}]
def adoptedImports : List (CompilerLinked.Id × List (List UInt8 × CompilerLinked.Id)) := [{','.join(adopted)}]
def adoptedSelections : List (List (List UInt8 × List (List UInt8))) := {modules.lock_selections(lock)}
def program := CompilerRecordLayout.select root files originalFiles exports
def selected := program.map (·.plan)
def schemas : List CompilerRecords.Schema := (selected.map (·.schemas)).getD []
def globalTypes : List (List UInt8 × CompilerRecords.Ty) := {records.fields_term(e['global_types'])}
def translation : CompilerRecordModules.Translation := ⟨[{','.join(schema_term(s,True) for s in target['schemas'])}],[{','.join(input_term(i,True) for i in target['inputs'])}],⟨[{','.join(fn_term(f,True) for f in target['functions'])}],[{','.join(decl_term(d,True) for d in target['declarations'])}]⟩⟩
def executionLimits : Limits := {native._lean_limits(e['limits'])}
def requestValues : CompilerRecords.Env := {request}
def originalRequestBytes : List UInt8 := {bytes_term(packet)}
def recordedRequestBytes : List UInt8 := {recorded_term}
def recordedWireRequest : List (List UInt8 × CompilerRecords.Wire) := {requests.wire_request(e['inputs'],[i['name'] for i in target['inputs']],table)}
def expected : CompilerRecordGlobals.Outcome := {outcome}
def expectedWire : Option CompilerRecords.Wire := {wire}
def expectedTrace : List CompilerModules.WireEvent := [{','.join(wire_trace)}]
def expectedFailure : Option (List UInt8 × Span) := {wire_failure}
def checks : Bool := {checks}
theorem checked :
    {conjunction} := by
  run_tac
    let value ← unsafe Lean.Meta.evalExpr Bool (Lean.mkConst ``Bool) (Lean.mkConst ``checks)
    unless value do throwError "Selected nominal module validation rejected"
  have passed : checks = true := by decide +kernel
  simpa only [checks, Bool.and_eq_true_iff, decide_eq_true_eq, and_assoc] using passed
{thms}
theorem meaning_preservation : {source_run} = {ir_run} := source_replay.trans ir_replay.symm
{chr(10).join('#print axioms '+n for n in INPUTS)}
end {NAMESPACE}
'''
    # Numeric list spacing has no source meaning; original source/request
    # spellings are represented by the exact UInt8 lists themselves.
    return re.sub(r'\[(?:\d+,\s*)*\d+\]', lambda m: m.group().replace(' ',''), proof)


def prove(source,evidence,installation,proof_path,budget,*,dependencies=(),module_lock=None,original_inputs=None,original_request=None):
    dependencies=tuple(dependencies)
    # The public caller must rebuild evidence too; this internal boundary already
    # refuses detached compiler artifacts and attachment metadata.
    require(canonical(evidence['compilation'])==canonical(compile_source(source,dependencies)),
            'NATIVE_RECORD_MODULE_COMPILATION','The compiler artifact differs from the original selected sources')
    lock,parsed=attachments(source,dependencies,module_lock)
    require(canonical(evidence['adopted_lock'])==canonical(lock),'NATIVE_MODULE_LOCK','The recorded lock differs from independent selection')
    originals={(m.name,m.version,sha,m.source.decode('ascii')) for sha,m in parsed.items()}
    recorded=[(r['id']['name'],r['id']['version'],r['id']['source_sha256'],r['source_utf8']) for r in evidence['original_files']]
    require(len(recorded)==len(originals) and set(recorded)==originals,
            'NATIVE_MODULE_ATTACHMENTS','The recorded source attachments differ from independent originals')
    owned,methods=requirements()
    return native.check_owned_source(installation,owned,methods,INPUTS,
        render(evidence,source,dependencies=dependencies,module_lock=module_lock,original_inputs=original_inputs,original_request=original_request),proof_path,budget,
        helpers=[*native._helpers(),Path(__file__),Path(linking.__file__),Path(syntax.__file__),Path(records.__file__),Path(requests.__file__),Path(modules.__file__),Path(globals_compiler.__file__)])
