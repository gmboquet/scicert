"""Qualified source references for the nominal module linker foundation."""
from pathlib import Path
from . import compiler_record_functions as syntax,compiler_record_globals as globals
records=syntax.records
arrays=syntax.arrays
native=syntax.native
MODULE='SciCert.Language.V1.CompilerRecordLinking'


def reference_term(name):return str(list(native._reference_bytes(name)))
def sig_term(sig):
    return '⟨'+reference_term(sig['name'])+','+records.fields_term(sig['params'])+','+records.ty(sig['result'])+'⟩'


def term(e,typed=False):
    k=e['k'];recur=lambda x:'('+term(x,typed)+')'
    if not typed:
        if k=='invoke':return '.invoke '+reference_term(e['callee'])+' '+records.labels_term(e['labels'])+' ['+','.join(recur(x)for x in e['args'])+']'
        if k=='base':return '.base ('+arrays.term(e['a'])+')'
        if k=='name':return '.name '+reference_term(e['v'])
        if k=='construct':return '.construct '+reference_term(e['name'])+' '+records.labels_term(e['labels'])+' ['+','.join(recur(x)for x in e['args'])+']'
        if k=='field':return '.field '+recur(e['a'])+' '+reference_term(e['name'])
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
    elif k=='name':op='.name '+reference_term(e['v'])
    elif k=='construct':
        sig=e['signature'];op='.construct '+reference_term(e['name'])+' '+native._lean_span(e['callee_s'])+' '+records.labels_term(e['labels'])+' ['+','.join(native._lean_span(v)for v in e['argument_spans'])+'] '+str(e['positions'])+' '+records.fields_term(sig['fields'])+' '+records.ty(sig['result'])+' '+records.effects_term(sig['effects']);children=e['args']
    elif k=='field':op='.field '+reference_term(e['name'])+' '+str(e['index']);children=[e['a']]
    elif k=='affine':
        callee,*strings=[native._lean_span(v)for v in e['sites']];op='.affine '+native._point_op(e)+' ⟨'+callee+',['+','.join(strings)+']⟩';children=[e['a']]
    elif k=='array':op='.array';children=e['items']
    elif k=='index':op='.index';children=[e['a'],*e['indices']]
    elif k=='builtin':op='.builtin '+arrays.op(e['op'])+' '+native._lean_span(e['callee_s']);children=e['args']
    elif k=='un':op='.unary '+arrays.complex_compiler.unary_op(e['op']);children=[e['a']]
    elif k=='bin':op='.binary '+arrays.complex_compiler.binary_op(e['op']);children=[e['l'],e['r']]
    else:op='.conditional';children=[e['c'],e['t'],e['o']]
    return '.node '+native._lean_span(e['s'])+' '+records.ty(e['y'])+' ('+op+') ['+','.join(recur(x)for x in children)+']'


def requirements():
    modules,methods=globals.requirements()
    # These existing modules own namespace filtering and original file tags.
    tail=['SciCert.Language.V1.CompilerInputs','SciCert.Language.V1.CompilerModules',MODULE]
    return list(dict.fromkeys([*modules,*tail])),[*methods,MODULE+'.alias_identity',MODULE+'.distinct_identities',MODULE+'.selected_role_unchanged']
