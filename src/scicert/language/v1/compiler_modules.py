"""Original-file pure function/global module closure and scoped linking."""
from copy import deepcopy
from dataclasses import asdict
from pathlib import Path

from . import compiler_globals as gl,compiler_inputs
from .compiler_globals import graph,arrays,native,complex_compiler
from .modules import _artifact_document, has_selective_imports, validate_lock
from .compiler import _resolve_input_names,encode_value
from .parser import parse

PROFILE='canonical-locked-pure-function-global-modules/1'
MODULE='SciCert.Language.V1.CompilerModules'
STRIDE=8193
require=gl.require


def requested(compiled):
    rows=compiled['typed_ir'];has_functions=any(row['kind']=='function'for row in rows)
    return (gl.requested(compiled)or graph.requested(compiled)or arrays.requested(rows)or complex_compiler.requested(rows)
        or has_functions and (any(row['kind']=='let'and row['source_sha256']!=compiled['source_sha256']for row in compiled['lock']['symbols'])
            or any(module['imports']for module in compiled['lock']['modules'][:-1])))


def ident(name):return native._reference_bytes(name)


def encode(e):
    k=e['k']
    if k=='base'and e['a']['k']=='name':return ident(e['a']['v'])
    if k=='base':return arrays.encode(e['a'])
    if k=='affine':return e['op'].encode()+b'('+encode(e['a'])+b', "'+e['chart'].encode()+b'"'+(b', "'+e['origin'].encode()+b'"'if e['op']=='affine_point'else b'')+b')'
    if k=='invoke':return ident(e['callee'])+b'('+b', '.join((native._name_bytes(n)+b'='if n else b'')+encode(a)for n,a in zip(e['labels'],e['args'],strict=True))+b')'
    if k=='array':return b'['+b', '.join(encode(x)for x in e['items'])+b']'
    if k=='index':return encode(e['a'])+b'['+b', '.join(encode(x)for x in e['indices'])+b']'
    if k=='builtin':return e['op'].encode()+b'('+b', '.join(encode(x)for x in e['args'])+b')'
    if k=='un':return b'('+e['op'].encode()+(b' 'if e['op']=='not'else b'')+encode(e['a'])+b')'
    if k=='bin':
        op=e['op'].encode();op=b' '+op+b' 'if e['op']in {'and','or'}else op
        return b'('+encode(e['l'])+op+encode(e['r'])+b')'
    return b'(if '+encode(e['c'])+b' then '+encode(e['t'])+b' else '+encode(e['o'])+b')'


def binding_bytes(d):return b'let '+native._name_bytes(d['name'])+arrays.annotation_bytes(d.get('annotation'))+b' = '+encode(d['rhs'])+b';'


def fn_bytes(f):
    params=b', '.join(native._name_bytes(p['name'])+arrays.annotation_bytes(p['ann'])for p in f['params'])
    limit=b''if f['limit']is None else b' limit('+str(f['limit']).encode()+b')'
    return b'fn '+native._name_bytes(f['name'])+b'('+params+b') -> '+arrays.annotation_bytes(f['result'])[2:]+limit+b' { '+b''.join(binding_bytes(d)+b' 'for d in f['locals'])+b'return '+encode(f['ret'])+b'; }'


def prefix(file):
    out=complex_compiler.module_prefix(file['id']['name'],file['id']['version'])
    for edge in file['edges']:
        target = edge['target']
        out += b'import ' + ident(target['name']) + b' version "' + target['version'].encode('ascii') + b'"'
        if edge['alias'] is not None:
            out += b' as ' + native._name_bytes(edge['alias'])
        if 'only' in edge:
            out += b' only [' + b', '.join(map(native._name_bytes, edge['only'])) + b']'
        out += b';\n'
    return out


def file_bytes(file):
    fs=iter(file['functions']);ds=iter(file['declarations']);inputs=iter(file.get('inputs',[]))
    return prefix(file)+b'\n'.join(compiler_inputs.input_bytes(next(inputs))if kind is None else
        fn_bytes(next(fs))if kind else binding_bytes(next(ds))for kind in file['order'])


def original_node(node,raw):
    node=deepcopy(node)
    def visit(x):
        if isinstance(x,dict):
            if x.get('kind')=='name':x['fields']['name']=raw[x['span']['start']:x['span']['end']].decode('ascii')
            for v in x.values():visit(v)
        elif isinstance(x,list):
            for v in x:visit(v)
    visit(node);return node


def link_expression(e,names,bound):
    e=deepcopy(e)
    def visit(x):
        if isinstance(x,dict):
            if x.get('k')=='name':
                name=x['v']
                if name not in bound:x['v']=names[name]
            if x.get('k')=='invoke':x['signature']['name']=names[x['signature']['name']]
            for v in x.values():visit(v)
        elif isinstance(x,list):
            for v in x:visit(v)
    visit(e);return e


def tagged(value,base):
    if isinstance(value,list):return [tagged(v,base)for v in value]
    if not isinstance(value,dict):return value
    out={}
    for key,v in value.items():
        if key in {'s','ann_s','result_s','ret_s','callee_s'}:out[key]=[base+n for n in v]
        elif key in {'arg_s','sites'}:out[key]=[[base+n for n in span]for span in v]
        else:out[key]=tagged(v,base)
    return out


def _project_file(module, compiled, count):
    """Recover lexical declarations from typed rows with their original byte sites."""
    symbols = compiled['lock']['symbols']
    entries = {row['linked_name']: node for row, node in zip(symbols, compiled['typed_ir'], strict=True)}
    rows = [row for row in symbols if row['source_sha256'] == module.source_sha256]
    own = {row['original_name']: row['linked_name'] for row in rows}
    names = dict(own)
    selected = next(m for m in compiled['lock']['modules'] if m['source_sha256'] == module.source_sha256)
    edges = []
    started = False
    for declaration in module.declarations:
        if declaration.kind != 'import':
            started = True
            continue
        require(not started, 'NATIVE_MODULE_IMPORTS', 'Put imports before declarations')
        alias = declaration['alias']
        scope = alias or declaration['name']
        edge = next(e for e in selected['imports'] if e['namespace'] == scope)
        target = {key: edge[key] for key in ('name', 'version', 'source_sha256')}
        item = {'target': target, 'alias': alias}
        if 'only' in declaration.fields:
            item['only'] = list(declaration['only'])
        edges.append(item)
        for symbol in symbols:
            name = symbol['original_name']
            if symbol['source_sha256'] == edge['source_sha256'] and ('only' not in item or name in item['only']):
                names[scope + '.' + name] = symbol['linked_name']

    functions = {n: graph.signature(n, compiled['bindings'][key]) for n, key in names.items()
                 if entries[key]['kind'] == 'function'}
    values = {n: arrays.type_value(compiled['bindings'][key]) for n, key in names.items()
              if entries[key]['kind'] in {'input', 'let'}}
    file = {'id': {'name': module.name, 'version': module.version, 'source_sha256': module.source_sha256},
            'edges': edges, 'order': [], 'functions': [], 'declarations': []}
    calls, bindings, inputs = [], [], []
    for symbol in rows:
        target = symbol['linked_name']
        name = symbol['original_name']
        node = original_node(entries[target], module.source)
        node['fields']['name'] = name
        require(node['span'] == symbol['span'] and node['kind'] == symbol['kind'],
                'NATIVE_MODULE_SYMBOLS', 'Symbol kind/span changed')
        if node['kind'] == 'input':
            annotation = arrays.annotation(node['fields']['type'])
            file['order'].append(None)
            file.setdefault('inputs', []).append({'name': name, 'annotation': annotation})
            inputs.append({'name': target, 's': native._span(node), 'ann_s': native._span(node['fields']['type']),
                           'annotation': annotation, 'y': arrays.type_value(compiled['inputs'][target])})
        elif node['kind'] == 'function':
            file['order'].append(True)
            original, ir = gl.fn(node, functions[name], count, functions, values)
            file['functions'].append(original)
            bound = {p['name'] for p in ir['params']}
            for d in ir['locals']:
                d['rhs'] = link_expression(d['rhs'], names, bound)
                bound.add(d['name'])
            ir['ret'] = link_expression(ir['ret'], names, bound)
            ir['name'] = target
            calls.append(ir)
        else:
            file['order'].append(False)
            original, ir = gl.binding(node, count, {}, functions, values, values[name])
            file['declarations'].append(original)
            ir['name'] = target
            ir['rhs'] = link_expression(ir['rhs'], names, set())
            bindings.append(ir)
    groups = gl.groups(file['functions'], file['declarations'])
    for fn, ir in zip(file['functions'], calls, strict=True):
        group, recursive = groups[fn['name']]
        ir['group'] = [names[n] for n in group]
        ir['recursive'] = recursive
    return file, calls, bindings, inputs


def complete_compilation(module, parsed, lock):
    # Re-elaborate only this file's own dependency subtree. This recovers
    # omitted declarations for *source* reconstruction, never for execution.
    needed = {module.source_sha256}
    for row in reversed(lock['modules']):
        if row['source_sha256'] in needed:
            needed.update(edge['source_sha256'] for edge in row['imports'])
    deps = [other.source for sha, other in parsed.items() if sha in needed and sha != module.source_sha256]
    full = native.compile_source(module.source, deps)
    require('typed_ir_types' not in full and 'questions' not in full,
            'NATIVE_SELECTIVE_IMPORT_UNSUPPORTED', 'Use canonical exact declarations in every original')
    return full, deps


def _complete_file(module, parsed, lock, count):
    full, _ = complete_compilation(module, parsed, lock)
    return _project_file(module, full, count)[0]


def source_packet(source, dependencies, lock, compiled):
    """Build the shared original-file witness without running the program."""
    require(not any('package_interface_sha256' in e for m in lock['modules'] for e in m['imports']),
            'NATIVE_UNSUPPORTED_MODULE', 'Use source-backed pure imports')
    raws = (source, *dependencies)
    require(len(raws) <= 16 and all(type(r) is bytes and r.isascii() and len(r) <= 8192 for r in raws),
            'NATIVE_MODULE_SOURCE', 'Use at most sixteen bounded canonical ASCII original files')
    parsed = {m.source_sha256: m for m in map(parse, raws)}
    declarations = [node for m in parsed.values() for node in m.declarations if node.kind != 'import']
    require(1 <= len(declarations) <= 32, 'NATIVE_MODULE_GRAPH',
            'Use at most 32 original input/function/global declarations')
    require(sum(n.kind == 'input' for n in declarations) <= 16, 'NATIVE_INPUT_RESOURCE',
            'Use at most sixteen exact input declarations')
    selective = has_selective_imports(lock)
    require(all(n.kind in {'input', 'function', 'let'} for n in declarations)
            and 'typed_ir_types' not in compiled and 'questions' not in compiled,
            'NATIVE_SELECTIVE_IMPORT_UNSUPPORTED' if selective else 'NATIVE_MODULE_DECLARATION',
            'Use exact inputs, pure functions and immutable globals in every original')
    exports = []
    for row in lock['symbols']:
        if selective and row['source_sha256'] != lock['root']['source_sha256']:
            expected = '__scl_import_' + row['source_sha256'].removeprefix('sha256:') + '_' + row['original_name']
            require(row['linked_name'] == expected, 'NATIVE_SELECTIVE_IMPORT_UNSUPPORTED',
                    'The selective profile excludes internal symbol collisions')
        exports.append({'owner': {'name': row['module'], 'version': row['version'],
                                  'source_sha256': row['source_sha256']},
                        'name': row['original_name'], 'linked': row['linked_name'],
                        'function': row['kind'] == 'function', 'span': [row['span']['start'], row['span']['end']],
                        **({'input': True} if row['kind'] == 'input' else {})})
    require(any(row["owner"] == lock["root"] and row["name"] == "result"
                and not row["function"] and not row.get("input") for row in exports),
            "NATIVE_MODULE_RESULT", "The root must declare an immutable result")
    files, calls, bindings, inputs = [], [], [], []
    count = [0]
    for index, selected in enumerate(lock['modules']):
        module = parsed[selected['source_sha256']]
        file, fs, ds, ins = _project_file(module, compiled, count)
        if len(file['order']) != sum(n.kind != 'import' for n in module.declarations):
            require(selective, 'NATIVE_MODULE_SYMBOLS', 'Every original declaration must be represented')
            file = _complete_file(module, parsed, lock, count)
        require(file_bytes(file) == module.source, 'NATIVE_NONCANONICAL_SOURCE',
                'Original module bytes differ from canonical source')
        files.append(file)
        calls.extend(tagged(fs, index * STRIDE))
        bindings.extend(tagged(ds, index * STRIDE))
        inputs.extend(tagged(ins, index * STRIDE))
    return files, exports, calls, bindings, inputs


def prepare(source,dependencies,module_lock,compiled,limits,inputs=None):
    dependencies=tuple(dependencies)
    if dependencies:
        require(type(module_lock)is bytes and module_lock,'NATIVE_MODULE_LOCK_REQUIRED','Select an independent original module lock')
        validate_lock(source,module_lock,dependencies);lock=_artifact_document(module_lock)
    else:
        require(module_lock is None,'NATIVE_MODULE_LOCK_UNUSED','A single original file has no import selections')
        lock=compiled['lock']
    raws = (source, *dependencies)
    files, exports, irs_f, irs_d, irs_i = source_packet(source, dependencies, lock, compiled)
    has_inputs = bool(compiled['inputs'])
    execution_limits=native._limits(limits)
    if has_inputs:
        inputs=_resolve_input_names(compiled,inputs or {})
        require(len(native.canonical({n:encode_value(v)for n,v in inputs.items()}))<=16384,
            'NATIVE_INPUT_RESOURCE','The canonical exact request exceeds 16384 bytes')
    receipt=native.run_source(source,dependencies=dependencies,inputs=inputs,limits=execution_limits)
    if has_inputs:
        diag=receipt['diagnostic']
        require(not diag or not diag['code'].startswith('INPUT_')and diag['span']is not None and not(
            diag['code']=='RESOURCE_LIMIT'and receipt['steps']==0),'NATIVE_INPUT_REQUEST',
            'Supply every declared input with an exact matching value whose normalization fits the execution limits')
    from .compiler_module_inputs import PROFILE as INPUT_PROFILE
    evidence={'format':native.EVIDENCE_FORMAT,'profile':INPUT_PROFILE if has_inputs else PROFILE,'source_sha256':compiled['source_sha256'],
        'module_lock_sha256':native.digest(compiled['lock']),'typed_ir_sha256':native.digest(compiled['typed_ir']),
        'execution_plan_sha256':native.digest(compiled['execution_plan']),'compilation_identity':compiled['identity'],
        'source_map':'original-source-sha256-and-utf8-byte-spans/1','compilation':compiled,
        'adopted_lock':lock,'original_files':[{'id':{'name':m.name,'version':m.version,'source_sha256':m.source_sha256},'source_utf8':m.source.decode('ascii')}for m in map(parse,raws)],
        'native_source':{'root':lock['root'],'files':files,'exports':exports},'native_typed_ir':{'functions':irs_f,'declarations':irs_d},
        'limits':asdict(execution_limits),'execution':trace(receipt,files,irs_f,irs_d)}
    if has_inputs:
        evidence['native_typed_ir']['inputs']=irs_i
        evidence['inputs']=receipt['inputs'];evidence['input_request_sha256']=native.digest(receipt['inputs'])
        evidence['request_values']=[{'name':r['name'],'y':r['y'],'value':receipt['inputs'][r['name']]}for r in irs_i]
    return evidence


def trace(receipt,files,functions,declarations):
    indices={f['id']['source_sha256']:i for i,f in enumerate(files)};calls={};branches={}
    def visit(x):
        if isinstance(x,dict):
            if x.get('k')=='invoke':calls[x['s'][0]]=x
            if x.get('k')=='if'and 's'in x:branches[x['s'][0]]=x['s']
            for v in x.values():visit(v)
        elif isinstance(x,list):
            for v in x:visit(v)
    for f in functions:visit([f['ret'],*[d['rhs']for d in f['locals']]])
    for d in declarations:visit(d['rhs'])
    bindings={(d['name'],d['s'][0]):d['s']for d in declarations};stack=[];events=[]
    for event in receipt['trace']:
        sha=event['source_sha256'];base=indices[sha]*STRIDE;start=base+event['source_start'];kind=event['event']
        if kind=='call':
            call=calls[start];require(call['signature']['name']==event['function'],'NATIVE_MODULE_TRACE','Call target changed');stack.append(call)
            row={'event':'call','span':call['s'],'function':event['function']}
        elif kind in {'return','call_failed'}:
            require(stack and stack[-1]['s'][0]==start,'NATIVE_MODULE_TRACE','Return/failure must match its active call')
            call=stack.pop();row={'event':kind,'span':call['s'],'function':event['function']}
            if kind=='call_failed':row['reason']=event['reason']
        elif kind=='binding':row={'event':'binding','span':bindings[event['name'],start]}
        elif kind=='branch':row={'event':'branch','span':branches[start],'selected':event['selected']=='then'}
        else:raise native._native_error('NATIVE_MODULE_TRACE','Unsupported module event')
        row['span']=[n-base for n in row['span']];row['source_sha256']=sha;events.append(row)
    diag=receipt['diagnostic'];require(not diag or diag['code']in native.SUPPORTED_CODES and diag.get('source_sha256')in indices,'NATIVE_MODULE_FAILURE','Unsupported module failure')
    return {'status':receipt['outcome'],'code':diag['code']if diag else None,'value':receipt['value'],'steps':receipt['steps'],
            'trace':events,'failure_span':[diag['span']['start'],diag['span']['end']]if diag else None,
            'failure_source_sha256':diag['source_sha256']if diag else None}


def labels(values):return '['+','.join('none'if v is None else 'some '+str(list(native._name_bytes(v)))for v in values)+']'


def sig_term(sig):
    return '⟨'+str(list(native._name_bytes(sig['name'])))+',['+','.join('('+str(list(native._name_bytes(n)))+','+arrays.ty(t)+')'for n,t in sig['params'])+'],'+arrays.ty(sig['result'])+'⟩'


def term(e,typed=False):
    k=e['k'];prefix=native._lean_span(e['s'])+' '+arrays.ty(e['y'])+' 'if typed and 's'in e else ''
    recur=lambda x:term(x,typed)
    if k=='base'and e['a']['k']=='name':
        a=e['a'];extra=native._lean_span(a['s'])+' '+arrays.ty(a['y'])+' 'if typed else ''
        return '.base (.name '+extra+str(list(ident(a['v'])))+')'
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
        extra=native._lean_span(e['callee_s'])+' ('+sig_term(e['signature'])+') 'if typed else str(list(ident(e['callee'])))+' '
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



def id_term(value):
    return '⟨'+str(list(ident(value['name'])))+','+str(list(value['version'].encode('ascii')))+','+str(list(value['source_sha256'].removeprefix('sha256:').encode('ascii')))+'⟩'


def export_term(e):
    return '⟨'+id_term(e['owner'])+','+str(list(native._name_bytes(e['name'])))+','+str(list(native._name_bytes(e['linked'])))+','+('true'if e['function']else 'false')+','+native._lean_span(e['span'])+','+str(e.get('input',False)).lower()+'⟩'


def selection_term(edges):
    choices = []
    for edge in edges:
        if 'only' in edge:
            scope = edge['namespace'] if 'namespace' in edge else edge['alias'] or edge['target']['name']
            names = [list(native._name_bytes(name)) for name in edge['only']]
            choices.append(f'({list(ident(scope))},{names})')
    return '[' + ','.join(choices) + ']'


def lock_selections(lock):
    return '[' + ','.join(selection_term(m['imports']) for m in lock['modules']) + ']'


def file_term(f):
    edges='['+','.join('⟨'+id_term(e['target'])+','+('none'if e['alias']is None else 'some '+str(list(native._name_bytes(e['alias']))))+'⟩'for e in f['edges'])+']'
    return '⟨'+id_term(f['id'])+','+edges+',['+','.join('.inputRow'if b is None else '.functionRow'if b else '.globalRow'for b in f['order'])+'],['+','.join(fn_term(x)for x in f['functions'])+'],['+','.join(decl(x)for x in f['declarations'])+'],['+','.join(compiler_inputs.input_term(x)for x in f.get('inputs',[]))+'],'+selection_term(f['edges'])+'⟩'


INPUTS=[native.INPUT_NAMESPACE+'.'+name for name in ['source_files','adopted_imports','adopted_exports',
    'typed_translation','source_replay','ir_replay','validator_fuel','serialized_values','original_positions','meaning_preservation','conclusion']]


def requirements():
    modules,methods=gl.requirements()
    return [*modules,compiler_inputs.MODULE,MODULE],[*methods,'SciCert.Language.V1.CompilerLinked.namespace_guard_rejection',MODULE+'.tag_span_injective',MODULE+'.tag_span_preserves_extent']


def render(e,original_source):
    src=e['native_source'];program=e['native_typed_ir'];lock=e['adopted_lock'];files=src['files']
    actual={f['id']['source_sha256']:f for f in e['original_files']}
    originals=[]
    for m in lock['modules']:
        owner={k:m[k]for k in ['name','version','source_sha256']}
        raw=original_source if owner==lock['root']and original_source is not None else actual[owner['source_sha256']]['source_utf8'].encode('ascii')
        originals.append('('+id_term(owner)+','+str(list(raw))+')')
    adopted_exports=[{'owner':{'name':x['module'],'version':x['version'],'source_sha256':x['source_sha256']},
        'name':x['original_name'],'linked':x['linked_name'],'function':x['kind']=='function','input':x['kind']=='input','span':[x['span']['start'],x['span']['end']]}for x in lock['symbols']]
    adopted=[]
    for m in lock['modules']:
        owner={k:m[k]for k in ['name','version','source_sha256']}
        choices='['+','.join('('+str(list(ident(x['namespace'])))+','+id_term({k:x[k]for k in ['name','version','source_sha256']})+')'for x in m['imports'])+']'
        adopted.append('('+id_term(owner)+','+choices+')')
    indices={f['id']['source_sha256']:i for i,f in enumerate(files)}
    expected=deepcopy(e)
    for row in expected['execution']['trace']:
        sha=row.pop('source_sha256');row['span']=[n+indices[sha]*STRIDE for n in row['span']]
    if expected['execution']['failure_span']is not None:
        sha=expected['execution']['failure_source_sha256'];expected['execution']['failure_span']=[n+indices[sha]*STRIDE for n in expected['execution']['failure_span']]
    outcome=arrays.expected(expected);outcome='⟨true,'+outcome[1:]
    wire='none'if e['execution']['value']is None else 'some ('+arrays.wire(e['execution']['value'])+')'
    wire_trace=[]
    for row in e['execution']['trace']:
        event={k:v for k,v in row.items()if k!='source_sha256'}
        wire_trace.append('⟨'+str(list(row['source_sha256'].removeprefix('sha256:').encode()))+','+native._lean_event(event)+'⟩')
    failed=e['execution']['failure_span'];wire_failure='none'if failed is None else 'some ('+str(list(e['execution']['failure_source_sha256'].removeprefix('sha256:').encode()))+','+native._lean_span(failed)+')'
    props=[
        '(CompilerModules.originalSites files originalFiles = true)',
        '(root = adoptedRoot ∧ files.map (fun f => (f.id,f.edges.map (fun edge => (edge.scope,edge.target)))) = adoptedImports ∧ files.map (fun f => f.selections) = adoptedSelections)',
        '(exports = adoptedExports ∧ CompilerModules.exportPositions originalFiles exports = some adoptedPositions)',
        '(CompilerModules.lowerProgram root files exports globalTypes = some program)',
        '(CompilerGlobals.outcome (CompilerModules.sourceProgram executionLimits root files exports globalTypes) = expected)',
        '(CompilerGlobals.outcome (CompilerGlobals.irProgram executionLimits program) = expected)',
        '(expected.validatorValid = true)',
        '(CompilerArrays.serialized expected.value = expectedWire)',
        '(CompilerModules.originalTrace files expected.trace = some expectedTrace ∧ CompilerModules.originalFailure files expected.failureSpan = some expectedFailure)',
    ]
    conjunction=' ∧\n    '.join(props)
    checks='decide '+props[-1]
    for prop in reversed(props[:-1]):checks='decide '+prop+' && ('+checks+')'
    def pick(index):return 'checked'+'.2'*index+('.1'if index<len(props)-1 else '')
    audits=['source_files','adopted_imports','adopted_exports','typed_translation','source_replay','ir_replay','validator_checked','serialized_values','original_positions']
    declarations='\n'.join('theorem '+name+' : '+prop+' := '+pick(i)for i,(name,prop)in enumerate(zip(audits,props,strict=True)))
    return f'''import {MODULE}
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option pp.maxSteps 2000
namespace {native.INPUT_NAMESPACE}
open SciCert.Language.V1.CompilerNative
open SciCert.Language.V1.CompilerModules

def root : CompilerLinked.Id := {id_term(src['root'])}
def adoptedRoot : CompilerLinked.Id := {id_term(lock['root'])}
def files : List CompilerModules.File := [{','.join(file_term(f)for f in files)}]
def originalFiles : List (CompilerLinked.Id × List UInt8) := [{','.join(originals)}]
def exports : List CompilerModules.Export := [{','.join(export_term(x)for x in src['exports'])}]
def adoptedExports : List CompilerModules.Export := [{','.join(export_term(x)for x in adopted_exports)}]
def adoptedImports : List (CompilerLinked.Id × List (List UInt8 × CompilerLinked.Id)) := [{','.join(adopted)}]
def adoptedPositions : List (Nat × Nat) := [{','.join("("+str(s["span"]["line"])+","+str(s["span"]["column"])+")" for s in lock["symbols"])}]
def adoptedSelections : List (List (List UInt8 × List (List UInt8))) := {lock_selections(lock)}
def program : CompilerFunctions.Program := ⟨[{','.join(fn_term(x,True)for x in program['functions'])}],[{','.join(decl(x,True)for x in program['declarations'])}]⟩
def globalTypes := program.declarations.map (fun d => (d.name,d.type))
def executionLimits : Limits := {native._lean_limits(e['limits'])}
def expected : CompilerGlobals.Outcome := {outcome}
def expectedWire : Option CompilerArrays.Wire := {wire}
def expectedTrace : List CompilerModules.WireEvent := [{','.join(wire_trace)}]
def expectedFailure : Option (List UInt8 × Span) := {wire_failure}
def checks : Bool :=
    {checks}

theorem checked :
    {conjunction} := by
  have passed : checks = true := by
    first
    | decide +kernel
    | fail "Native scoped module validation rejected"
  simpa only [checks, Bool.and_eq_true_iff, decide_eq_true_eq] using passed

{declarations}
theorem validator_fuel :
    (CompilerGlobals.outcome (CompilerModules.sourceProgram executionLimits root files exports globalTypes)).validatorValid = true ∧
    (CompilerGlobals.outcome (CompilerGlobals.irProgram executionLimits program)).validatorValid = true := by
  rw [source_replay,ir_replay]
  exact ⟨validator_checked,validator_checked⟩
theorem meaning_preservation :
    CompilerGlobals.outcome (CompilerModules.sourceProgram executionLimits root files exports globalTypes) =
    CompilerGlobals.outcome (CompilerGlobals.irProgram executionLimits program) := source_replay.trans ir_replay.symm
theorem conclusion :
    {conjunction} := checked
{chr(10).join('#print axioms '+name for name in INPUTS)}
end {native.INPUT_NAMESPACE}
'''


def helpers():
    return [*native._helpers(), Path(__file__), Path(compiler_inputs.__file__), Path(gl.__file__),
            Path(graph.__file__), Path(arrays.__file__), Path(complex_compiler.__file__),
            Path(complex_compiler.calls.__file__), Path(complex_compiler.linked.__file__),
            Path(__file__).with_name('complex.py')]


def prove(source,evidence,installation,proof_path,budget):
    modules,methods=requirements()
    return native.check_owned_source(installation,modules,methods,INPUTS,render(evidence,source),proof_path,budget,
        helpers=helpers())
