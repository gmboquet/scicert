"""Fixed owned Lean template for the common typed proof program."""
from .budget import Limits
from .codec import canonical, ingress, raw_digest
from .lean_source import hoist_imports,kernel_decision,byte_source
from .proof_program import FORMULA_DEPTH, GRAPH_DEPTH, MAX_PROGRAM_BYTES
from ..numerics.rational import rational
from ..numerics.solver_source import render_source_certificate as render_solver
from ..numerics.fem_source import render_source_certificate as render_fem
from ..evidence.bounded_iid import render_source_certificate as render_mean


ROOT_INPUT_AUDITS = tuple(
    'SciCert.ProofInput.' + name
    for name in ('source_request', 'source_program', 'accepted', 'original_meaning', 'conclusion')
)


def render(program, limits=None, *, reported_bounds=None, reported_calculation=None, reported_display=None, reported_cutoff=None, reported_mean=None, reported_bridge=None, reported_failure=None,reported_importance=None,reported_fem_family=None,reported_fem_integral=None,reported_fem_mean=None,reported_typed_fem=None,reported_unit_scale=None,reported_unit_fem_mean=None):
    limits = limits or Limits()
    bits = min(limits.input_integer_bits, 4096)

    def string(s):
        # All strings emitted here are validated SHA256 identities.
        from .proof_program import identity
        return '"'+identity(s)+'"'

    def listing(xs):
        return '['+','.join(xs)+']'

    byte_list=byte_source

    def rat(q):
        q = rational(q, bits)
        return f'(({q.numerator}:ℚ)/{q.denominator})'

    def qs(xs):
        return listing(map(rat, xs))

    def exponents(xs):
        return f'(fun i : Fin 7 => ({qs(xs)} : List ℚ).getD i.val 0)'

    context_declarations={}

    def declaration(context):
        key=canonical(context,limits)
        if key in context_declarations:
            return context_declarations[key][0]
        s=context['signature']
        expression='⟨⟨'+str(s['spatial_dimension'])+','+','.join(exponents(s[key]) for key in
            ('length','state','diffusion','density'))+'⟩,'+string(context['frame'])+'⟩'
        name=f'referenceContext{len(context_declarations)}'
        context_declarations[key]=(name,expression)
        return name

    def measure_type(ty):
        dimension='⟨'+','.join(str(x) for x in ty['dimension'])+'⟩'
        return '(.difference '+dimension+')' if ty['kind']=='difference' else f'(.point {dimension} {string(ty["origin"])})'

    def unit(u):
        return f'⟨{measure_type(u["type"])},{rat(u["scale"])},{rat(u["offset"])}⟩'

    def datum(d):
        return f'⟨{unit(d["unit"])},{rat(d["value"])}⟩'

    def csr(a):
        return f'⟨{a["n"]},{listing(map(str,a["rows"]))},{listing(map(str,a["columns"]))},{qs(a["values"])}⟩'

    claim_declarations={}
    shared_claim_types={
        'fem-typed-integral/v1':'SciCert.Scientific.TypedFEM.IntegralClaim',
        'fem-typed-mean/v1':'SciCert.Scientific.TypedFEM.MeanClaim',
        'fem-unit-mean/v1':'SciCert.Scientific.UnitFEMMean.Claim',
        'unit-scale/v1':'SciCert.Scientific.UnitScale.Claim'}

    def claim(profile,c):
        if profile not in shared_claim_types:return claim_literal(profile,c)
        key=canonical({'profile':profile,'claim':c},limits)
        if key not in claim_declarations:
            expression=claim_literal(profile,c)
            claim_declarations[key]=(f'ownedClaim{len(claim_declarations)}',shared_claim_types[profile],expression)
        return claim_declarations[key][0]

    def scale_bounds(c):return f'⟨{rat(c["lower"])},{rat(c["upper"])}⟩'

    def scale_witness(w):
        return f'⟨{w["degree"]},(fun i : Fin 7 => ({listing(map(str,w["powers"]))} : List Int).getD i.val 0)⟩'

    def claim_literal(profile, c):
        if profile=='unit-scale/v1':
            return f'⟨{exponents(c["bases"])},{exponents(c["dimension"])},{rat(c["lower"])},{rat(c["upper"])}⟩'
        if profile=='fem-unit-mean/v1':
            return f'⟨{claim("fem-typed-mean/v1",c["base"])},{exponents(c["units"])},{scale_bounds(c["energy_scale"])},{scale_bounds(c["output_scale"])},'+','.join(rat(c[k]) for k in ('energy_radius','output_radius','total_radius'))+'⟩'
        if profile in ('fem-typed-integral/v1','fem-typed-mean/v1'):
            base=claim('fem-integral/v1',c['base']) if profile=='fem-typed-integral/v1' else claim('fem-box-mean/v1',c['procedure'])
            return f'⟨{base},{declaration(c["context"])},{exponents(c["energy_type"]["dimension"])},{exponents(c["output_type"]["dimension"])}⟩'
        if profile == 'fem-mean/v1':
            return f'⟨{claim("fem-integral/v1",c["output"])},{claim("bounded-iid/v1",c["statistics"])}⟩'
        if profile == 'fem-box-mean/v1':
            return f'⟨{claim("fem-mean/v1",c["base"])}⟩'
        if profile == 'fem-integral/v1':
            return f'⟨{claim("fem-family/v1",c["family"])},{qs(c["density"])},{rat(c["output_radius"])}⟩'
        if profile == 'fem-family/v1':
            m=c['model']
            box=listing(f'⟨{rat(b["lower"])},{rat(b["upper"])}⟩' for b in m['parameter_box'])
            model=f'⟨{listing(qs(row) for row in m["points"])},{listing(listing(map(str,row)) for row in m["cells"])},{rat(m["diffusion"])},{m["parameter_count"]},{listing(qs(row) for row in m["load_coefficients"])},{box}⟩'
            return f'⟨{model},⟨{listing(qs(row) for row in c["candidate_coefficients"])}⟩,{rat(c["energy_radius"])}⟩'
        if profile == 'fem-energy/v1':
            m = c['model']
            model = f'⟨{listing(qs(row) for row in m["points"])},{listing(listing(map(str,row)) for row in m["cells"])},{qs(m["loads"])},{rat(m["diffusion"])}⟩'
            return f'⟨{model},⟨{qs(c["candidate"]["nodal_values"])}⟩,{rat(c["energy_radius"])}⟩' 
        if profile == 'importance-event/v1':
            return (f'⟨{claim("affine-family/v1",c["family"])},{claim("bounded-iid/v1",c["statistics"])},'
                f'{c["coordinate"]},{rat(c["split"])},{rat(c["proposal_mass"])},{rat(c["threshold"])},'
                f'{listing(qs(row) for row in c["inputs"])},{rat(c["lower"])},{rat(c["upper"])}⟩')
        if profile == 'failure-budget/v1':
            return '⟨'+claim('input-bridge/v1',c['bridge'])+','+','.join(rat(c[k]) for k in ['law_risk','input_risk','execution_risk','total_risk'])+'⟩' 
        if profile == 'input-bridge/v1':
            return f'⟨{claim("mean-report/v1",c["report"])},{c["grid"]},{rat(c["radius"])}⟩'
        if profile == 'mean-report/v1':
            return report_literal(c,claim('uniform-box-mean/v1',c['procedure']))
        if profile == 'uniform-box-mean/v1':
            return f'⟨{claim("affine-mean/v1",c["base"])}⟩'
        if profile == 'conformal/v1':
            return f'⟨{measure_type(c["output_type"])},{c["calibration_count"]},{c["rank"]},'+','.join(rat(c[k]) for k in ['calibration_error','test_error','risk'])+'⟩'
        if profile == 'conformal-family/v1':
            return f'⟨{claim("affine-family/v1",c["family"])},{claim("conformal/v1",c["procedure"])}⟩'
        if profile == 'conformal-cutoff/v1':
            value='none' if c['cutoff'] is None else '(some '+rat(c['cutoff'])+')'
            return f'⟨{claim("conformal/v1",c["procedure"])},{qs(c["values"])},{value}⟩'
        if profile == 'conformal-report/v1':
            return f'⟨{claim("conformal-family/v1",c["prediction"])},{claim("conformal-cutoff/v1",c["cutoff"])}⟩'
        if profile == 'sequential/v1':
            return '⟨'+measure_type(c['output_type'])+','+','.join(rat(c[k]) for k in
                ['variance','intercept','slope','numerical_error','risk'])+'⟩'
        if profile == 'sequential-predictable/v1':
            return '⟨'+measure_type(c['output_type'])+','+','.join(rat(c[k]) for k in
                ['initial_variance','variance_decay','multiplier','numerical_error','risk'])+'⟩'
        if profile == 'sequential-family/v1':
            return f'⟨{claim("affine-family/v1",c["family"])},{claim("sequential/v1",c["procedure"])}⟩'
        if profile == 'unit-mean/v1':
            return f'⟨{claim("affine-mean/v1",c["base"])},{unit(c["unit"])},{rat(c["radius"])},{rat(c["risk"])}⟩'
        if profile == 'measure-eval/v1':
            right='none' if c['right'] is None else '(some '+datum(c['right'])+')'
            return f'⟨.{c["operation"]},{datum(c["left"])},{right},{datum(c["result"])}⟩'
        if profile == 'affine-mean/v1':
            return f'⟨{claim("affine-family/v1",c["family"])},{claim("bounded-iid/v1",c["statistics"])}⟩'
        if profile == 'affine-family/v1':
            m,g = c['model'],c['model']['qoi']
            from ..numerics.affine_family import output_type
            box=listing(f'⟨{rat(x["lower"])},{rat(x["upper"])}⟩' for x in m['parameter_box'])
            model=(f'⟨{csr(m["operator"])},{listing(qs(row) for row in m["rhs_coefficients"])},'
                   f'{box},⟨{rat(g["offset"])},{qs(g["weights"])}⟩,{measure_type(output_type(c))}⟩')
            return f'⟨{model},{listing(qs(row) for row in c["candidate_coefficients"])},{rat(c["coordinate_radius"])}⟩'
        if profile == 'solver/v1':
            g = c['qoi']
            qoi = 'none' if g is None else f'(some ⟨{rat(g["offset"])},{qs(g["weights"])}⟩)'
            return f'⟨⟨{csr(c["operator"])},{qs(c["rhs"])},{qs(c["candidate"])},{qoi}⟩,{rat(c["coordinate_radius"])}⟩'
        return f'⟨{c["count"]},'+','.join(rat(q) for q in [c['support']['lower'],
            c['support']['upper'],c['numerical_error'],c['sampling_radius'],c['total_radius'],c['risk']])+'⟩'

    def formula(f):
        tag = f['tag']
        if tag in ('true', 'false'):
            return '.truth' if tag == 'true' else '.falsity'
        if tag in ('and', 'implies'):
            return f'(.{"conjunction" if tag == "and" else "implication"} {formula(f["left"])} {formula(f["right"])})'
        if f['profile']=='unit-scale/v1':return f'(.atom (.unitScale {claim(f["profile"],f["claim"])}))'
        if f['profile']=='fem-unit-mean/v1':
            d=f['claim']['base']['procedure']['base']['output']['family']['model']['dimension']-1
            return f'(.atom (.unitFEMMean {d} {claim(f["profile"],f["claim"])}))'
        if f['profile'] in ('fem-typed-integral/v1','fem-typed-mean/v1'):
            c=f['claim'];mean=f['profile']=='fem-typed-mean/v1'
            base=c['procedure']['base']['output'] if mean else c['base']
            name='femTypedMean' if mean else 'femTypedIntegral'
            return f'(.atom (.{name} {base["family"]["model"]["dimension"]-1} {claim(f["profile"],c)}))'
        if f['profile'] in ('fem-mean/v1','fem-box-mean/v1'):
            base=f['claim']['base'] if f['profile']=='fem-box-mean/v1' else f['claim']
            name='femBoxMean' if f['profile']=='fem-box-mean/v1' else 'femMean'
            return f'(.atom (.{name} {base["output"]["family"]["model"]["dimension"]-1} {claim(f["profile"],f["claim"])}))'
        if f['profile'] == 'fem-integral/v1':
            return f'(.atom (.femIntegral {f["claim"]["family"]["model"]["dimension"]-1} {claim(f["profile"],f["claim"])}))'
        if f['profile'] == 'fem-family/v1':
            return f'(.atom (.femFamily {f["claim"]["model"]["dimension"]-1} {claim(f["profile"],f["claim"])}))'
        if f['profile'] == 'fem-energy/v1':
            return f'(.atom (.femEnergy {f["claim"]["model"]["dimension"]-1} {claim(f["profile"],f["claim"])}))'
        name = {'solver/v1':'solver','bounded-iid/v1':'mean','affine-family/v1':'family','affine-mean/v1':'familyMean',
                'measure-eval/v1':'measure','unit-mean/v1':'unitMean','sequential/v1':'sequential','sequential-predictable/v1':'sequentialPredictable','sequential-family/v1':'sequentialFamily','conformal/v1':'conformal','conformal-family/v1':'conformalFamily',
                'conformal-cutoff/v1':'conformalCutoff','conformal-report/v1':'conformalReport',
                'uniform-box-mean/v1':'uniformBoxMean','mean-report/v1':'meanReport','input-bridge/v1':'inputBridge','failure-budget/v1':'failureBudget','importance-event/v1':'importanceEvent'}[f['profile']]
        return f'(.atom (.{name} {claim(f["profile"],f["claim"])}))'

    def blob(ref):
        return f'⟨{string(ref["sha256"])},{ref["bytes"]},"application/json"⟩'

    def report_literal(c,procedure):
        return (f'⟨{procedure},{listing(qs(row) for row in c["inputs"])},{qs(c["values"])},'+
                ','.join(rat(c[k]) for k in ['execution_error','center','radius'])+'⟩')

    def rule(r):
        method = r['method']
        if method=='unit-scale/v1':return f'(.unitScale {scale_witness(r["witness"])})'
        if method=='fem-unit-mean/v1':return f'(.unitFEMMean {string(r["output"]["digest"])} {string(r["procedure"]["digest"])} {scale_witness(r["energy_witness"])} {scale_witness(r["output_witness"])})'
        if method == 'fem-typed-integral/v1':return f'(.femTypedIntegral {string(r["family"]["digest"])} {string(r["output"]["digest"])})'
        if method == 'fem-typed-mean/v1':return f'(.femTypedMean {string(r["output"]["digest"])} {string(r["procedure"]["digest"])})'
        if method == 'importance-event/v1':return f'(.importanceEvent {string(r["family"]["digest"])} {r["degree"]})'
        if method == 'failure-budget/v1':return f'(.failureBudget {string(r["source"]["digest"])})'
        if method == 'input-bridge/v1':return f'(.inputBridge {string(r["source"]["digest"])})'
        if method == 'mean-report/v1':return f'(.meanReport {string(r["source"]["digest"])})'
        if method == 'uniform-box-mean/v1':return f'(.uniformBoxMean {string(r["source"]["digest"])})'
        if method == 'conformal/v1':return '.conformal'
        if method == 'conformal-cutoff/v1':return '.conformalCutoff'
        if method == 'conformal-family/v1':return f'(.conformalFamily {string(r["family"]["digest"])} {string(r["procedure"]["digest"])})'
        if method == 'conformal-report/v1':return f'(.conformalReport {string(r["prediction"]["digest"])} {string(r["cutoff"]["digest"])})'
        if method == 'sequential/v1':
            w=r['witness']
            return f'(.sequential ⟨{rat(w["prefactor"])},{rat(w["decay"])},{w["prefactor_degree"]},{w["decay_degree"]}⟩)'
        if method == 'sequential-predictable/v1':return '.sequentialPredictable'
        if method == 'sequential-family/v1':
            return f'(.sequentialFamily {string(r["family"]["digest"])} {string(r["procedure"]["digest"])})'
        if method == 'measure-eval/v1':return '.measure'
        if method == 'unit-mean/v1':return f'(.unitMean {string(r["source"]["digest"])})'
        if method == 'fem-mean/v1':return f'(.femMean {string(r["output"]["digest"])} {string(r["statistics"]["digest"])})'
        if method == 'fem-box-mean/v1':return f'(.femBoxMean {string(r["source"]["digest"])})'
        if method == 'fem-integral/v1':
            w=r['witness']
            return f'(.femIntegral {string(r["family"]["digest"])} ⟨{rat(w["lower"])},{rat(w["upper"])},{rat(w["slope"])}⟩)'
        if method == 'fem-family/v1':
            return '(.femFamily '+listing(string(x['digest']) for x in r['coefficients'])+')'
        if method == 'affine-family/v1':
            return '(.family '+listing(string(x['digest']) for x in r['coefficients'])+')'
        if method == 'affine-mean/v1':
            return f'(.familyMean {string(r["family"]["digest"])} {string(r["statistics"]["digest"])})'
        if method in ('solver-source/v1', 'bounded-iid-source/v1', 'fem-energy-source/v1'):
            name = {'solver-source/v1':'solver', 'bounded-iid-source/v1':'mean', 'fem-energy-source/v1':'femEnergy'}[method]
            return f'(.{name} {blob(r["source"])} {blob(r["request"])})'
        from .proof_program import RULE_FIELDS
        names = {'assume/v1': 'assume', 'truth/v1': 'truth', 'and-intro/v1': 'conjunction',
                 'and-left/v1': 'left', 'and-right/v1': 'right', 'false-elim/v1': 'falseElim',
                 'implies-apply/v1': 'apply', 'implies-intro/v1': 'introduce',
                 'cut/v1': 'cut', 'validate/v1': 'validate'}
        args = ' '.join(string(r[k]['digest']) for k in RULE_FIELDS[method])
        return f'(.{names[method]} {args})'

    selection, goal = program.selection(), program.goal()
    report_proofs, report_audits = '', []
    root = goal['claim']
    if root['tag']=='atom' and root['profile']=='unit-scale/v1':
        from .unit_scale import validate_claim
        report=root['claim'] if reported_unit_scale is None else reported_unit_scale
        validate_claim(report)
        report_proofs+=f"""
def reportedUnitScale : SciCert.Scientific.UnitScale.Claim := {claim('unit-scale/v1',report)}
theorem unit_scale_binding : requested.claim = .atom (.unitScale reportedUnitScale) := by decide +kernel
#print axioms unit_scale_binding
"""
        report_audits+=['SciCert.ProofInput.unit_scale_binding']
    if root['tag']=='atom' and root['profile'] in ('fem-typed-integral/v1','fem-typed-mean/v1','fem-unit-mean/v1'):
        from .scientific_context import display,validate_context,validate_type,exponents as read_exponents
        from .proof_program import fields
        from .budget import Budget
        from .errors import require
        unit_mean=root['profile']=='fem-unit-mean/v1'
        mean=root['profile']!='fem-typed-integral/v1';c=root['claim']['base'] if unit_mean else root['claim']
        typed_profile='fem-typed-mean/v1' if mean else 'fem-typed-integral/v1'
        if unit_mean:
            from .unit_fem_mean import display as unit_display
            from .unit_scale import fields as unit_fields
            whole=unit_display(root['claim']) if reported_unit_fem_mean is None else reported_unit_fem_mean
            fields(whole,['reference','units','energy_scale','output_scale','energy_radius','output_radius',
                          'total_radius','center_semantics'])
            read_exponents(whole['units'],Budget(limits))
            for k in ('energy_scale','output_scale'):unit_fields(whole[k],['lower','upper'])
            require(whole['center_semantics']=='exact-reference-predictor-average-divided-by-actual-output-scale/v1',
                    'UNIT_FEM_MEAN_DISPLAY')
            report=whole['reference']
        else:report=display(c,mean=mean) if reported_typed_fem is None else reported_typed_fem
        fields(report,['context','energy_type','output_type','derived_dimensions','energy_radius','output_radius']+
            (['procedure'] if mean else []))
        budget=Budget(limits);validate_context(report['context'],budget)
        validate_type(report['energy_type'],'magnitude',budget);validate_type(report['output_type'],'difference',budget)
        derived=report['derived_dimensions']
        dimension_names={'volume':'volume','gradient':'gradient','source':'source','energy_squared':'energySquared',
            'energy':'energy','output':'output','density_l2':'densityL2','slope':'slope'}
        fields(derived,dimension_names)
        for value in derived.values():read_exponents(value,budget)
        base=c['procedure']['base']['output'] if mean else c['base'];d=base['family']['model']['dimension']-1
        name='femTypedMean' if mean else 'femTypedIntegral';structure='MeanClaim' if mean else 'IntegralClaim'
        actual='reportedTypedFEM.procedure.base.output' if mean else 'reportedTypedFEM.base'
        type_equalities=[f'reportedTypedFEM.declaration = {declaration(report["context"])}',
            f'reportedTypedFEM.energyType = {exponents(report["energy_type"]["dimension"])}',
            f'reportedTypedFEM.outputType = {exponents(report["output_type"]["dimension"])}']
        type_equalities += [f'reportedTypedFEM.declaration.signature.{field} = {exponents(derived[key])}'
                            for key,field in dimension_names.items()]
        numeric_equalities=[f'{actual}.family.radius = {rat(report["energy_radius"])}',
                            f'{actual}.radius = {rat(report["output_radius"])}']
        if mean:
            from ..evidence.fem_mean import LAW
            p=report['procedure'];fields(p,['dimension','parameter_count','predictor_lower','predictor_upper',
                'numerical_error','output_lower','output_upper','count','support','statistical_numerical_error',
                'sampling_radius','total_radius','risk','law']);fields(p['support'],['lower','upper'])
            require(type(p['dimension']) is int and 0<=p['dimension']<=3 and
                    type(p['parameter_count']) is int and 0<=p['parameter_count']<=15 and
                    type(p['count']) is int and 0<p['count']<=2147483647 and p['law']==LAW,'FEM_MEAN_DISPLAY')
            prefix='reportedTypedFEM.procedure.base'
            numeric_equalities += [f'{d+1} = {p["dimension"]}',f'{actual}.family.model.parameterCount = {p["parameter_count"]}',
                f'{prefix}.lower {d} = {rat(p["predictor_lower"])}',f'{prefix}.upper {d} = {rat(p["predictor_upper"])}',
                f'{actual}.radius = {rat(p["numerical_error"])}',
                f'{prefix}.lower {d}-{actual}.radius = {rat(p["output_lower"])}',
                f'{prefix}.upper {d}+{actual}.radius = {rat(p["output_upper"])}',
                f'{prefix}.statistics.count = {p["count"]}',
                f'{prefix}.statistics.lower = {rat(p["support"]["lower"])}',
                f'{prefix}.statistics.upper = {rat(p["support"]["upper"])}']
            numeric_equalities += [f'{prefix}.statistics.{field} = {rat(p[key])}' for key,field in
                [('statistical_numerical_error','numericalError'),('sampling_radius','samplingRadius'),
                 ('total_radius','totalRadius'),('risk','risk')]]
        binding=f'.atom (.unitFEMMean {d} {claim(root["profile"],root["claim"])})' if unit_mean else f'.atom (.{name} {d} reportedTypedFEM)'
        report_proofs+=f"""
def reportedTypedFEM : SciCert.Scientific.TypedFEM.{structure} := {claim(typed_profile,c)}
theorem typed_fem_binding : requested.claim = {binding} := by decide +kernel
theorem typed_fem_types : {' ∧ '.join(type_equalities)} := by decide +kernel
theorem typed_fem_numbers : {' ∧ '.join(numeric_equalities)} := by decide +kernel
#print axioms typed_fem_binding
#print axioms typed_fem_types
#print axioms typed_fem_numbers
"""
        report_audits += ['SciCert.ProofInput.typed_fem_'+suffix for suffix in ('binding','types','numbers')]
        if unit_mean:
            reported=claim('fem-unit-mean/v1',root['claim'])
            equations=[f'{reported}.units = {exponents(whole["units"])}',
                f'{reported}.energyScale = {scale_bounds(whole["energy_scale"])}',
                f'{reported}.outputScale = {scale_bounds(whole["output_scale"])}']
            equations += [f'{reported}.{field} = {rat(whole[key])}' for key,field in
                [('energy_radius','energyRadius'),('output_radius','outputRadius'),('total_radius','totalRadius')]]
            report_proofs+=f"""
theorem unit_fem_display : {' ∧ '.join(equations)} := by decide +kernel
#print axioms unit_fem_display
"""
            report_audits+=['SciCert.ProofInput.unit_fem_display']
    if root['tag']=='atom' and root['profile'] in ('fem-mean/v1','fem-box-mean/v1'):
        from ..evidence.fem_mean import display,LAW
        from .proof_program import fields
        from .errors import require
        canonical_law=root['profile']=='fem-box-mean/v1'
        report=display(root['claim'],canonical_law=canonical_law) if reported_fem_mean is None else reported_fem_mean
        fields(report,['dimension','parameter_count','predictor_lower','predictor_upper','numerical_error',
            'output_lower','output_upper','count','support','statistical_numerical_error','sampling_radius','total_radius','risk','law'])
        fields(report['support'],['lower','upper'])
        require(type(report['dimension']) is int and 0<=report['dimension']<=3 and
                type(report['parameter_count']) is int and 0<=report['parameter_count']<=15 and
                type(report['count']) is int and 0<report['count']<=2147483647 and
                report['law']==(LAW if canonical_law else 'conditional-input-law/v1'),'FEM_MEAN_DISPLAY')
        c=root['claim']['base'] if canonical_law else root['claim'];d=c['output']['family']['model']['dimension']-1
        atom=f'(.femBoxMean {d} ⟨reportedFEMMean⟩)' if canonical_law else f'(.femMean {d} reportedFEMMean)'
        report_proofs+=f"""
def reportedFEMMean : SciCert.Statistics.FEMMean.Claim := {claim('fem-mean/v1',c)}
theorem fem_mean_binding : requested.claim = .atom {atom} := by decide +kernel
theorem fem_mean_display : reportedFEMMean.output.family.model.parameterCount = {report['parameter_count']} ∧
    {d+1} = {report['dimension']} ∧ reportedFEMMean.lower {d} = {rat(report['predictor_lower'])} ∧
    reportedFEMMean.upper {d} = {rat(report['predictor_upper'])} ∧
    reportedFEMMean.output.radius = {rat(report['numerical_error'])} ∧
    reportedFEMMean.lower {d}-reportedFEMMean.output.radius = {rat(report['output_lower'])} ∧
    reportedFEMMean.upper {d}+reportedFEMMean.output.radius = {rat(report['output_upper'])} ∧
    reportedFEMMean.statistics.count = {report['count']} ∧
    reportedFEMMean.statistics.lower = {rat(report['support']['lower'])} ∧
    reportedFEMMean.statistics.upper = {rat(report['support']['upper'])} ∧
    reportedFEMMean.statistics.numericalError = {rat(report['statistical_numerical_error'])} ∧
    reportedFEMMean.statistics.samplingRadius = {rat(report['sampling_radius'])} ∧
    reportedFEMMean.statistics.totalRadius = {rat(report['total_radius'])} ∧
    reportedFEMMean.statistics.risk = {rat(report['risk'])} := by decide +kernel
#print axioms fem_mean_binding
#print axioms fem_mean_display
"""
        report_audits+=['SciCert.ProofInput.fem_mean_binding','SciCert.ProofInput.fem_mean_display']
    if root['tag']=='atom' and root['profile']=='fem-integral/v1':
        from ..numerics.fem_integral import display,FUNCTIONAL
        from .proof_program import fields
        from .errors import require
        report=display(root['claim']) if reported_fem_integral is None else reported_fem_integral
        fields(report,['dimension','parameter_count','output_radius','functional','density_norm_squared','predictor_coefficients'])
        require(type(report['dimension']) is int and 0<=report['dimension']<=3 and
                type(report['parameter_count']) is int and 0<=report['parameter_count']<=15 and
                report['functional']==FUNCTIONAL and type(report['predictor_coefficients']) is list,
                'FEM_INTEGRAL_DISPLAY')
        d=root['claim']['family']['model']['dimension']-1
        report_proofs+=f"""
def reportedFEMIntegral : SciCert.FEM.Source.Integral.Claim := {claim('fem-integral/v1',root['claim'])}
theorem fem_integral_binding : requested.claim = .atom (.femIntegral {d} reportedFEMIntegral) := by decide +kernel
theorem fem_integral_display : reportedFEMIntegral.radius = {rat(report['output_radius'])} ∧
    reportedFEMIntegral.family.model.parameterCount = {report['parameter_count']} ∧
    {d+1} = {report['dimension']} ∧
    reportedFEMIntegral.densitySquared {d} = {rat(report['density_norm_squared'])} ∧
    List.ofFn (reportedFEMIntegral.coefficient {d}) = {qs(report['predictor_coefficients'])} := by decide +kernel
#print axioms fem_integral_binding
#print axioms fem_integral_display
"""
        report_audits+=['SciCert.ProofInput.fem_integral_binding','SciCert.ProofInput.fem_integral_display']
    if root['tag']=='atom' and root['profile']=='fem-family/v1':
        from ..numerics.fem_family import display,METRIC
        from .proof_program import fields
        from .errors import require
        report=display(root['claim']) if reported_fem_family is None else reported_fem_family
        fields(report,['dimension','parameter_count','energy_radius','metric'])
        require(type(report['dimension']) is int and 0<=report['dimension']<=3 and
                type(report['parameter_count']) is int and 0<=report['parameter_count']<=15 and report['metric']==METRIC,
                'FEM_FAMILY_DISPLAY')
        report_proofs+=f"""
def reportedFEMFamily : SciCert.FEM.Source.Family.Claim := {claim('fem-family/v1',root['claim'])}
theorem fem_family_binding : requested.claim = .atom (.femFamily {root['claim']['model']['dimension']-1} reportedFEMFamily) := by decide +kernel
theorem fem_family_display : reportedFEMFamily.radius = {rat(report['energy_radius'])} ∧
    reportedFEMFamily.model.parameterCount = {report['parameter_count']} ∧
    {root['claim']['model']['dimension']} = {report['dimension']} := by decide +kernel
#print axioms fem_family_binding
#print axioms fem_family_display
"""
        report_audits+=['SciCert.ProofInput.fem_family_binding','SciCert.ProofInput.fem_family_display']
    if root['tag']=='atom' and root['profile']=='importance-event/v1':
        from ..evidence.importance_event import display
        from .proof_program import fields
        from .errors import require
        expected=display(root['claim']);r=expected if reported_importance is None else reported_importance
        fields(r,list(expected))
        for name in ['target_stratum_masses','weights','active_strata','stratum_output_upper']:
            require(type(r[name]) is list and len(r[name])==2,'IMPORTANCE_DISPLAY_SHAPE')
        def boolean(value):
            require(type(value) is bool,'IMPORTANCE_DISPLAY_KIND');return 'true' if value else 'false'
        def natural(value):
            require(type(value) is int and 0<=value<=2147483647,'IMPORTANCE_DISPLAY_KIND');return str(value)
        def text_literal(value):
            require(type(value) is str and len(value)<=8192 and all(32<=ord(x)<=126 for x in value),'IMPORTANCE_DISPLAY_KIND')
            return '"'+value.replace('\\','\\\\').replace('"','\\"')+'"'
        report_proofs+=f'''
def reportedImportance : SciCert.Statistics.ImportanceEvent.Claim := {claim('importance-event/v1',root['claim'])}
theorem importance_binding : requested.claim = .atom (.importanceEvent reportedImportance) := by decide +kernel
theorem importance_interval_display :
    reportedImportance.lower = {rat(r['lower'])} ∧ reportedImportance.upper = {rat(r['upper'])} ∧
    (decide (reportedImportance.upper < reportedImportance.lower)) = {boolean(r['empty'])} ∧
    reportedImportance.statistics.risk = {rat(r['risk'])} ∧
    reportedImportance.family.model.outputType = {measure_type(r['threshold_type'])} ∧
    reportedImportance.threshold = {rat(r['threshold'])} ∧
    reportedImportance.coordinate = {natural(r['coordinate'])} ∧
    reportedImportance.split = {rat(r['split'])} ∧ reportedImportance.proposalMass = {rat(r['proposal_mass'])} := by decide +kernel
theorem importance_support_display :
    reportedImportance.targetMass false = {rat(r['target_stratum_masses'][0])} ∧
    reportedImportance.targetMass true = {rat(r['target_stratum_masses'][1])} ∧
    reportedImportance.ratio false = {rat(r['weights'][0])} ∧ reportedImportance.ratio true = {rat(r['weights'][1])} ∧
    (decide (reportedImportance.threshold ≤ reportedImportance.stratumUpper false)) = {boolean(r['active_strata'][0])} ∧
    (decide (reportedImportance.threshold ≤ reportedImportance.stratumUpper true)) = {boolean(r['active_strata'][1])} ∧
    reportedImportance.stratumUpper false = {rat(r['stratum_output_upper'][0])} ∧
    reportedImportance.stratumUpper true = {rat(r['stratum_output_upper'][1])} ∧
    reportedImportance.family.qoiRadius = {rat(r['numerical_qoi_error'])} ∧
    reportedImportance.ambiguousCount = {natural(r['ambiguous_records'])} ∧
    reportedImportance.supportMass = {rat(r['target_probability_upper'])} := by decide +kernel
theorem importance_law_display :
    {text_literal(r['target_law'])} = "uniform-box-noise/v1" ∧
    {text_literal(r['proposal_law'])} = "two-stratum-conditional-mixture/v1" ∧
    {string(r['target_identity'])} = {string(expected['target_identity'])} := by decide +kernel
#print axioms importance_binding
#print axioms importance_interval_display
#print axioms importance_support_display
#print axioms importance_law_display
'''
        report_audits+=['SciCert.ProofInput.'+x for x in ['importance_binding','importance_interval_display',
                        'importance_support_display','importance_law_display']]
    if root['tag']=='atom' and root['profile']=='measure-eval/v1':
        from .measures import check_calculation
        if reported_calculation is None:reported_calculation=check_calculation(root['claim'])
        report_proofs=f'''
def reportedCalculation : SciCert.Scientific.MeasureCalculation.Claim := {claim('measure-eval/v1',root['claim'])}
theorem reported_binding : requested.claim = .atom (.measure reportedCalculation) := by decide +kernel
theorem reported_bounds : reportedCalculation.result.referenceQ.value = {rat(reported_calculation['reference_value'])} := by decide +kernel
#print axioms reported_binding
#print axioms reported_bounds
'''
        report_audits=['SciCert.ProofInput.reported_binding','SciCert.ProofInput.reported_bounds']
    if root['tag']=='atom' and root['profile']=='unit-mean/v1':
        from .measures import unit_mean_bounds
        from ..numerics.rational import format_q
        if reported_bounds is None:
            reported_bounds={key:format_q(value) for key,value in unit_mean_bounds(root['claim']).items()}
        report_proofs=f'''
def reportedUnitMean : SciCert.Statistics.UnitMean.Claim := {claim('unit-mean/v1',root['claim'])}
theorem reported_binding : requested.claim = .atom (.unitMean reportedUnitMean) := by decide +kernel
theorem reported_bounds :
    reportedUnitMean.base.family.radius = {rat(reported_bounds['coordinate_radius'])} ∧
    reportedUnitMean.qoiRadius = {rat(reported_bounds['qoi_radius'])} ∧
    reportedUnitMean.reportLower = {rat(reported_bounds['report_lower'])} ∧
    reportedUnitMean.reportUpper = {rat(reported_bounds['report_upper'])} ∧
    reportedUnitMean.outputLower = {rat(reported_bounds['output_lower'])} ∧
    reportedUnitMean.outputUpper = {rat(reported_bounds['output_upper'])} := by decide +kernel
#print axioms reported_binding
#print axioms reported_bounds
'''
        report_audits=['SciCert.ProofInput.reported_binding','SciCert.ProofInput.reported_bounds']
        if reported_display is None:
            reported_display = {'display_unit':root['claim']['unit'], 'display_radius':root['claim']['radius'],
                'radius_type':{'kind':'difference','dimension':root['claim']['unit']['type']['dimension']}}
        from .proof_program import fields
        fields(reported_display,['display_unit','display_radius','radius_type'])
        report_proofs += f'''
theorem reported_display :
    reportedUnitMean.unit = {unit(reported_display['display_unit'])} ∧
    reportedUnitMean.radius = {rat(reported_display['display_radius'])} ∧
    (SciCert.Scientific.Measures.Ty.difference reportedUnitMean.base.family.model.outputDimension) =
      {measure_type(reported_display['radius_type'])} := by decide +kernel
#print axioms reported_display
'''
        report_audits += ['SciCert.ProofInput.reported_display']
    if root['tag'] == 'atom' and root['profile'] in ('affine-family/v1','affine-mean/v1','uniform-box-mean/v1','mean-report/v1','input-bridge/v1','failure-budget/v1','sequential-family/v1','conformal-family/v1','conformal-report/v1'):
        from ..numerics.affine_family import family_bounds
        from ..numerics.rational import format_q
        bridge_claim=root['claim']['bridge'] if root['profile']=='failure-budget/v1' else root['claim']
        source = (bridge_claim['report']['procedure']['base'] if root['profile'] in ('input-bridge/v1','failure-budget/v1') else
                  root['claim']['prediction'] if root['profile']=='conformal-report/v1' else
                  root['claim']['procedure']['base'] if root['profile']=='mean-report/v1' else
                  root['claim']['base'] if root['profile']=='uniform-box-mean/v1' else root['claim'])
        family = source if root['profile'] == 'affine-family/v1' else source['family']
        if reported_bounds is None:
            reported_bounds = {key:format_q(value) for key,value in family_bounds(family).items()}
        from .proof_program import fields
        fields(reported_bounds,['coordinate_radius','qoi_radius','report_lower','report_upper','output_lower','output_upper'])
        if root['profile']=='affine-family/v1':
            binding='(.atom (.family reportedFamily))'
        elif root['profile']=='sequential-family/v1':
            binding='(.atom (.sequentialFamily ⟨reportedFamily,'+claim('sequential/v1',source['procedure'])+'⟩))'
        elif root['profile']=='conformal-family/v1':
            binding='(.atom (.conformalFamily ⟨reportedFamily,'+claim('conformal/v1',source['procedure'])+'⟩))'
        elif root['profile']=='conformal-report/v1':
            binding='(.atom (.conformalReport ⟨⟨reportedFamily,'+claim('conformal/v1',source['procedure'])+'⟩,'+claim('conformal-cutoff/v1',root['claim']['cutoff'])+'⟩))'
        elif root['profile']=='uniform-box-mean/v1':
            binding='(.atom (.uniformBoxMean ⟨⟨reportedFamily,'+claim('bounded-iid/v1',source['statistics'])+'⟩⟩))'
        elif root['profile'] in ('input-bridge/v1','failure-budget/v1'):
            procedure='⟨⟨reportedFamily,'+claim('bounded-iid/v1',source['statistics'])+'⟩⟩'
            c=bridge_claim
            bridge_binding='⟨'+report_literal(c['report'],procedure)+','+str(c['grid'])+','+rat(c['radius'])+'⟩'
            if root['profile']=='failure-budget/v1':
                binding='(.atom (.failureBudget ⟨'+bridge_binding+','+','.join(rat(root['claim'][k]) for k in ['law_risk','input_risk','execution_risk','total_risk'])+'⟩))'
            else:binding='(.atom (.inputBridge '+bridge_binding+'))'
        elif root['profile']=='mean-report/v1':
            procedure='⟨⟨reportedFamily,'+claim('bounded-iid/v1',source['statistics'])+'⟩⟩'
            binding='(.atom (.meanReport '+report_literal(root['claim'],procedure)+'))'
        else:
            binding='(.atom (.familyMean ⟨reportedFamily,'+claim('bounded-iid/v1',root['claim']['statistics'])+'⟩))'
        report_proofs = f'''
def reportedFamily : SciCert.General.AffineFamily.Claim := {claim('affine-family/v1',family)}
theorem reported_binding : requested.claim = {binding} := by decide +kernel
theorem reported_bounds :
    reportedFamily.radius = {rat(reported_bounds['coordinate_radius'])} ∧
    reportedFamily.qoiRadius = {rat(reported_bounds['qoi_radius'])} ∧
    reportedFamily.reportLower = {rat(reported_bounds['report_lower'])} ∧
    reportedFamily.reportUpper = {rat(reported_bounds['report_upper'])} ∧
    reportedFamily.reportLower-reportedFamily.qoiRadius = {rat(reported_bounds['output_lower'])} ∧
    reportedFamily.reportUpper+reportedFamily.qoiRadius = {rat(reported_bounds['output_upper'])} := by
  decide +kernel
#print axioms reported_binding
#print axioms reported_bounds
'''
        report_audits = ['SciCert.ProofInput.reported_binding','SciCert.ProofInput.reported_bounds']
    if root['tag']=='atom' and root['profile'] in ('mean-report/v1','input-bridge/v1','failure-budget/v1'):
        from ..evidence.mean_report import display
        if root['profile'] in ('input-bridge/v1','failure-budget/v1'):
            from ..evidence.input_bridge import display
        if reported_mean is None:
            reported_mean=display(bridge_claim if root['profile']=='failure-budget/v1' else root['claim'])
            if root['profile']=='failure-budget/v1':reported_mean['risk']=root['claim']['total_risk']
        risk_expression='reportedFailureBudget.totalRisk' if root['profile']=='failure-budget/v1' else 'reportedMean.procedure.base.statistics.risk'
        from .proof_program import fields
        fields(reported_mean,['center','radius','lower','upper','execution_error','risk'])
        if root['profile'] in ('input-bridge/v1','failure-budget/v1'):
            from ..evidence.input_bridge import bounds
            if reported_bridge is None:reported_bridge=bounds(bridge_claim)
            report_proofs += f'''
def reportedBridge : SciCert.Statistics.InputBridge.Claim := {claim('input-bridge/v1',bridge_claim)}
def reportedMean : SciCert.Statistics.MeanReport.Claim := reportedBridge.inflated
theorem input_bridge_display : reportedBridge.grid = {reported_bridge['grid']} ∧
    List.ofFn reportedBridge.error = {qs(reported_bridge['coordinate_errors'])} ∧
    reportedBridge.shift = {rat(reported_bridge['predictor_shift'])} := by decide +kernel
#print axioms input_bridge_display
'''
            report_audits += ['SciCert.ProofInput.input_bridge_display']
            mean_binding='.atom (.inputBridge reportedBridge)'
            if root['profile']=='failure-budget/v1':
                from ..evidence.failure_budget import allocation
                if reported_failure is None:reported_failure=allocation(root['claim'])
                fields(reported_failure,['statistical_risk','law_risk','input_risk','execution_risk','allocated_risk','total_risk'])
                report_proofs += f"\ndef reportedFailureBudget : SciCert.Statistics.FailureBudget.Claim := ⟨reportedBridge,"+','.join(rat(root['claim'][k]) for k in ['law_risk','input_risk','execution_risk','total_risk'])+'⟩\n'
                report_proofs += f'''
theorem failure_budget_display :
    reportedFailureBudget.bridge.report.procedure.base.statistics.risk = {rat(reported_failure['statistical_risk'])} ∧
    reportedFailureBudget.lawRisk = {rat(reported_failure['law_risk'])} ∧
    reportedFailureBudget.inputRisk = {rat(reported_failure['input_risk'])} ∧
    reportedFailureBudget.executionRisk = {rat(reported_failure['execution_risk'])} ∧
    reportedFailureBudget.allocated = {rat(reported_failure['allocated_risk'])} ∧
    reportedFailureBudget.totalRisk = {rat(reported_failure['total_risk'])} := by decide +kernel
#print axioms failure_budget_display
'''
                report_audits += ['SciCert.ProofInput.failure_budget_display']
                mean_binding='.atom (.failureBudget reportedFailureBudget)' 
        else:
            report_proofs += f"\ndef reportedMean : SciCert.Statistics.MeanReport.Claim := {claim('mean-report/v1',root['claim'])}\n"
            mean_binding='.atom (.meanReport reportedMean)'
        report_proofs += f'''
theorem mean_report_binding : requested.claim = {mean_binding} := by decide +kernel
theorem mean_report_display :
    reportedMean.center = {rat(reported_mean['center'])} ∧
    reportedMean.radius = {rat(reported_mean['radius'])} ∧
    reportedMean.center-reportedMean.radius = {rat(reported_mean['lower'])} ∧
    reportedMean.center+reportedMean.radius = {rat(reported_mean['upper'])} ∧
    reportedMean.executionError = {rat(reported_mean['execution_error'])} ∧
    {risk_expression} = {rat(reported_mean['risk'])} := by decide +kernel
#print axioms mean_report_binding
#print axioms mean_report_display
'''
        report_audits += ['SciCert.ProofInput.mean_report_binding','SciCert.ProofInput.mean_report_display']
    if root['tag']=='atom' and root['profile'] in ('conformal-cutoff/v1','conformal-report/v1'):
        from ..evidence.conformal import display_cutoff
        from .proof_program import fields
        cutoff=root['claim']['cutoff'] if root['profile']=='conformal-report/v1' else root['claim']
        if reported_cutoff is None:reported_cutoff=display_cutoff(cutoff)
        fields(reported_cutoff,['cutoff','padding','radius'])
        def optional(q):return 'none' if q is None else '(some '+rat(q)+')'
        binding=('(.atom (.conformalCutoff reportedCutoff))' if root['profile']=='conformal-cutoff/v1' else
            '(.atom (.conformalReport ⟨'+claim('conformal-family/v1',root['claim']['prediction'])+',reportedCutoff⟩))')
        report_proofs += f'''
def reportedCutoff : SciCert.Statistics.ConformalCutoff.Claim := {claim('conformal-cutoff/v1',cutoff)}
theorem cutoff_binding : requested.claim = {binding} := by decide +kernel
theorem cutoff_display :
    reportedCutoff.cutoff = {optional(reported_cutoff['cutoff'])} ∧
    reportedCutoff.procedure.calibrationError+reportedCutoff.procedure.testError = {rat(reported_cutoff['padding'])} ∧
    reportedCutoff.cutoff.map (fun q => q+reportedCutoff.procedure.calibrationError+reportedCutoff.procedure.testError) =
      {optional(reported_cutoff['radius'])} := by decide +kernel
#print axioms cutoff_binding
#print axioms cutoff_display
'''
        report_audits += ['SciCert.ProofInput.cutoff_binding','SciCert.ProofInput.cutoff_display']
    leaf_sources, aliases, views = [], {}, []
    input_audits = []
    for index, (key, profile, certificate, packet, request) in enumerate(program.leaves):
        name = f'SciCert.GraphLeaf{index}'
        if profile == 'solver/v1':
            source = render_solver(certificate, limits).replace('SciCert.SolverInput', name)
            audits = ['numeric_witness','radius_widening','source_packet','source_request','numerical_bound','original_meaning','conclusion']
        elif profile == 'fem-energy/v1':
            source = render_fem(certificate, limits).replace('SciCert.FEMInput', name)
            audits = ['numeric_witness','radius_widening','source_packet','source_request','reported_residual',
                      'reported_majorant','numerical_bound','original_meaning','conclusion']
        else:
            source = render_mean(certificate, packet, request, limits).replace('SciCert.BoundedIIDInput', name)
            audits = ['exact_witness','source_packet','source_request','original_meaning','conclusion']
        leaf_sources.append(source)
        input_audits.extend(name+'.'+audit for audit in audits)
        aliases[raw_digest(packet)] = name+'.packetBytes'
        aliases[raw_digest(request)] = name+'.requestBytes'
        node = next(n for n in selection['nodes'] if n['reference'] == key)
        r = node['rule']
        args = f'{string(key)},{blob(r["source"])},{blob(r["request"])},{name}.packetBytes,{name}.requestBytes,{name}.wireLimits,'
        if profile in ('solver/v1','fem-energy/v1'):
            args += f'{bits},'
        if profile == 'fem-energy/v1':
            args += f'{certificate.dimension-1},'
        args += f'{name}.requested,by decide +kernel,by decide +kernel,{name}.certificate'
        name = {'solver/v1':'solver','bounded-iid/v1':'mean','fem-energy/v1':'femEnergy'}[profile]
        views.append(f'(.{name} ⟨{args}⟩)')
    declarations = listing(f'⟨{string(d["reference"])},{formula(d["claim"])}⟩' for d in selection['declarations'])
    nodes = listing(f'⟨{string(n["reference"])},{formula(n["claim"])},{rule(n["rule"])}⟩' for n in selection['nodes'])
    blobs = listing(f'⟨{blob(ingress(ref))},{aliases[ingress(ref)["sha256"]]}⟩' for ref, _ in program.blobs)
    request_ids = listing(string(r['digest']) for r in goal['assumptions'])
    requested_formula=formula(goal['claim'])
    context_sources='\n'.join(f'def {name} : SciCert.Scientific.TypedFEM.Declaration := {expression}'
                              for name,expression in context_declarations.values())
    claim_sources='\n'.join(f'def {name} : {kind} := {expression}' for name,kind,expression in claim_declarations.values())
    def checked(proposition):
        return kernel_decision(proposition, 'PROOF_FINITE_CHECK_FALSE')

    root = f'''import SciCert.Proof.Source
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SciCert.ProofInput
open SciCert.Proof.Program SciCert.Proof.Source SciCert.Scientific.Shared
{context_sources}
{claim_sources}
def inputs : List Blob := {blobs}
def selected : Selected := ⟨{declarations},{nodes},{string(selection['root'])}⟩
def requested : Request := ⟨{string(goal['source'])},{goal['index']},{string(goal['expected']['digest'])},{requested_formula},{request_ids}⟩
def packetBytes : List UInt8 := {byte_list(program.packet)}
def requestBytes : List UInt8 := {byte_list(program.request)}
def wireLimits : SciCert.Wire.Limits := ⟨{min(limits.bytes,MAX_PROGRAM_BYTES)},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def leaves : List (Leaf inputs) := {listing(views)}
theorem source_request : SciCert.Wire.Fields.decodeBytes (request? {bits} {FORMULA_DEPTH}) requestBytes wireLimits = some requested := {checked(f'SciCert.Wire.Fields.decodeBytes (request? {bits} {FORMULA_DEPTH}) requestBytes wireLimits = some requested')}
theorem source_program : SciCert.Wire.Fields.decodeBytes (project {bits} {FORMULA_DEPTH} {GRAPH_DEPTH} requested) packetBytes wireLimits = some selected := {checked(f'SciCert.Wire.Fields.decodeBytes (project {bits} {FORMULA_DEPTH} {GRAPH_DEPTH} requested) packetBytes wireLimits = some selected')}
theorem accepted : (certify selected requested inputs leaves).isSome = true := {checked(f'(certify selected requested inputs leaves).isSome = true')}
def certificate : OriginalCertificate packetBytes requestBytes wireLimits {bits} {FORMULA_DEPTH} {GRAPH_DEPTH} {string(goal['source'])} inputs :=
  ⟨requested,selected,source_request,rfl,source_program,leaves,accepted⟩
theorem original_meaning :
    (∃ p, SciCert.Wire.Grammar.ByteDocument packetBytes p ∧ SciCert.Wire.Grammar.Admissible wireLimits packetBytes p ∧
      project {bits} {FORMULA_DEPTH} {GRAPH_DEPTH} requested p = some selected) ∧
    (∃ r, SciCert.Wire.Grammar.ByteDocument requestBytes r ∧ SciCert.Wire.Grammar.Admissible wireLimits requestBytes r ∧
      request? {bits} {FORMULA_DEPTH} r = some requested) := certificate.source_meaning
theorem conclusion : Logic.holds atomMeaning (assumption selected.declarations) requested.assumptions () →
    Logic.meaning atomMeaning requested.claim () := certificate.sound
{report_proofs}
#print axioms source_request
#print axioms source_program
#print axioms accepted
#print axioms original_meaning
#print axioms conclusion
end SciCert.ProofInput
'''
    source = hoist_imports('\n'.join([*leaf_sources, root]))
    return source, [*input_audits, *ROOT_INPUT_AUDITS, *report_audits]
