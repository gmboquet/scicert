"""Event-local importance weights and numerical classification brackets.

The target law is the model's continuous uniform-box noise law. A normalized
two-stratum proposal may omit a stratum only when a uniform numerical bound
proves the event absent there. Records establish arithmetic, not acquisition.
"""
from fractions import Fraction
from ..core.budget import Budget
from ..core.codec import canonical, digest
from ..core.errors import require
from ..numerics.rational import rational, format_q
from ..numerics.affine_family import validate_claim as validate_family, output_type, model_identity

FORMAT='scicert-importance-event-claim/0.1'


def validate_claim(c,budget=None):
    budget=budget or Budget()
    require(type(c) is dict and set(c)=={'format','family','statistics','coordinate','split',
        'proposal_mass','threshold','inputs','lower','upper'},'IMPORTANCE_FIELDS')
    require(c['format']==FORMAT,'IMPORTANCE_FORMAT');validate_family(c['family'],budget)
    from ..core.proof_program import formula
    formula({'tag':'atom','profile':'bounded-iid/v1','claim':c['statistics']},budget)
    require(type(c['coordinate']) is int and 0<=c['coordinate']<len(c['family']['model']['parameter_box']),
            'IMPORTANCE_COORDINATE')
    for k in ['split','proposal_mass','threshold','lower','upper']:
        budget.fraction(rational(c[k],min(256,budget.limits.input_integer_bits)))
    require(type(c['inputs']) is list and len(c['inputs'])==c['statistics']['count'], 'IMPORTANCE_RECORD_COUNT')
    for row in c['inputs']:
        require(type(row) is list and len(row)==len(c['family']['model']['parameter_box']), 'IMPORTANCE_RECORD_SHAPE')
        for token in row:budget.fraction(rational(token,min(256,budget.limits.input_integer_bits)))
    return c


def arithmetic(c,budget=None):
    budget=budget or Budget();validate_claim(c,budget)
    def q(token):return budget.fraction(rational(token,min(256,budget.limits.input_integer_bits)))
    def total(xs):
        value=Fraction(0)
        for x in xs:value=budget.fraction(value+x)
        return value
    family=c['family'];model=family['model'];box=model['parameter_box'];g=model['qoi']
    coefficients=[total(budget.fraction(q(w)*q(x)) for w,x in zip(g['weights'],row))
                  for row in family['candidate_coefficients']]
    offset=budget.fraction(q(g['offset'])+total(budget.fraction(q(v['lower'])*a) for v,a in zip(box,coefficients)))
    slopes=[budget.fraction((q(v['upper'])-q(v['lower']))*a) for v,a in zip(box,coefficients)]
    error=budget.fraction(total(abs(q(w)) for w in g['weights'])*q(family['coordinate_radius']))
    split,mass,threshold=q(c['split']),q(c['proposal_mass']),q(c['threshold'])
    require(0<split<1,'IMPORTANCE_SPLIT');require(0<=mass<=1,'IMPORTANCE_PROPOSAL_MASS')
    target_mass=[split,1-split];proposal_mass=[mass,1-mass]
    maxima=[]
    for region in range(2):
        terms=[]
        for k,slope in enumerate(slopes):
            lo,hi=(Fraction(0),split) if region==0 else (split,Fraction(1))
            if k!=c['coordinate']:lo,hi=Fraction(0),Fraction(1)
            terms.append(max(budget.fraction(lo*slope),budget.fraction(hi*slope)))
        maxima.append(budget.fraction(offset+total(terms)+error))
    active=[x>=threshold for x in maxima]
    weights=[budget.fraction(p/v) if v else Fraction(0) for p,v in zip(target_mass,proposal_mass)]
    lower=upper=Fraction(0);ambiguous=0
    for row in c['inputs']:
        z=list(map(q,row));require(all(0<=x<=1 for x in z),'IMPORTANCE_RECORD_DOMAIN')
        region=0 if z[c['coordinate']]<=split else 1
        require(proposal_mass[region]>0,'IMPORTANCE_RECORD_SUPPORT')
        predicted=budget.fraction(offset+total(budget.fraction(a*x) for a,x in zip(slopes,z)))
        certain=predicted-error>=threshold;possible=predicted+error>=threshold
        lower=budget.fraction(lower+(weights[region] if certain else 0))
        upper=budget.fraction(upper+(weights[region] if possible else 0))
        ambiguous+=possible and not certain
    radius=q(c['statistics']['total_radius']);n=c['statistics']['count']
    support_mass=total(p for p,can_occur in zip(target_mass,active) if can_occur)
    return {'target_masses':target_mass,'proposal_masses':proposal_mass,'weights':weights,
        'stratum_output_upper':maxima,'active':active,'numerical_error':error,'ambiguous_records':ambiguous,
        'support_mass':support_mass,'lower':max(Fraction(0),budget.fraction(lower/n-radius)),
        'upper':min(support_mass,budget.fraction(upper/n+radius))}


def check_claim(c,family,degree,budget=None):
    budget=budget or Budget();validate_claim(c,budget)
    require(canonical(c['family'],budget.limits)==canonical(family,budget.limits),'IMPORTANCE_PREMISE_BINDING')
    from .bounded_iid import verify_certificate
    verify_certificate({'format':'scicert-bounded-iid/0.1','claim':c['statistics'],'witness':{'degree':degree}},budget=budget)
    s=c['statistics'];require(rational(s['support']['lower'])==0 and rational(s['numerical_error'])==0,
        'IMPORTANCE_STATISTICAL_KIND')
    values=arithmetic(c,budget);bound=rational(s['support']['upper'])
    for active,mass,weight in zip(values['active'],values['proposal_masses'],values['weights']):
        require(not active or mass>0,'IMPORTANCE_EVENT_SUPPORT')
        require(not active or weight<=bound,'IMPORTANCE_WEIGHT_BOUND')
    require(values['lower']==rational(c['lower']) and values['upper']==rational(c['upper']),
            'IMPORTANCE_REPORTED_INTERVAL')
    return True


def display(c,budget=None):
    budget=budget or Budget();a=arithmetic(c,budget)
    return {'lower':format_q(a['lower']),'upper':format_q(a['upper']),'empty':a['lower']>a['upper'],
        'risk':c['statistics']['risk'],'target_law':'uniform-box-noise/v1',
        'proposal_law':'two-stratum-conditional-mixture/v1','coordinate':c['coordinate'],'split':c['split'],
        'proposal_mass':c['proposal_mass'],'target_stratum_masses':list(map(format_q,a['target_masses'])),
        'weights':list(map(format_q,a['weights'])),'active_strata':a['active'],
        'stratum_output_upper':list(map(format_q,a['stratum_output_upper'])),
        'numerical_qoi_error':format_q(a['numerical_error']),'ambiguous_records':a['ambiguous_records'],
        'target_probability_upper':format_q(a['support_mass']),
        'threshold':c['threshold'],'threshold_type':output_type(c['family']),
        'target_identity':digest({'format':'scicert-model-event/0.1','model':model_identity(c['family'],budget),
            'law':'uniform-box-noise/v1','comparison':'greater-or-equal','threshold':c['threshold']},budget.limits)}
