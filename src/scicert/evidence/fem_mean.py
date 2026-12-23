"""Mean coverage for actual source-defined FEM integral outputs."""
from ..core.budget import Budget
from ..core.codec import canonical,digest
from ..core.errors import require
from ..numerics.rational import rational,format_q
from ..numerics.fem_source import _fields
from ..numerics.fem_integral import validate_claim as validate_output,moments,model_identity
from .uniform_box import LAW

FORMAT='scicert-fem-mean-claim/0.1'
BOX_FORMAT='scicert-fem-box-mean-claim/0.1'


def validate_claim(c,budget=None):
    budget=budget or Budget();_fields(c,['format','output','statistics'])
    require(c['format']==FORMAT,'FEM_MEAN_FORMAT');validate_output(c['output'],budget)
    # Share the bounded-IID syntax contract with all other common profiles.
    from ..core.proof_program import formula
    formula({'tag':'atom','profile':'bounded-iid/v1','claim':c['statistics']},budget)
    return c


def bounds(c,budget=None):
    budget=budget or Budget();validate_claim(c,budget)
    bits=min(budget.limits.input_integer_bits,4096)
    def q(x):return budget.fraction(rational(x,bits))
    _,coefficients=moments(c['output'],budget)
    lo=hi=coefficients[0]
    for box,a in zip(c['output']['family']['model']['parameter_box'],coefficients[1:],strict=True):
        left=budget.fraction(q(box['lower'])*a);right=budget.fraction(q(box['upper'])*a)
        lo=budget.fraction(lo+min(left,right));hi=budget.fraction(hi+max(left,right))
    error=q(c['output']['output_radius'])
    return {'predictor_lower':lo,'predictor_upper':hi,'numerical_error':error,
            'output_lower':budget.fraction(lo-error),'output_upper':budget.fraction(hi+error)}


def check(c,output,statistics,budget=None):
    budget=budget or Budget();validate_claim(c,budget)
    require(canonical(c['output'],budget.limits)==canonical(output,budget.limits) and
            canonical(c['statistics'],budget.limits)==canonical(statistics,budget.limits),'FEM_MEAN_PREMISE_BINDING')
    b=bounds(c,budget)
    def q(x):return budget.fraction(rational(x,min(budget.limits.input_integer_bits,256)))
    require(b['numerical_error']<=q(statistics['numerical_error']),'FEM_MEAN_NUMERICAL_BUDGET')
    require(q(statistics['support']['lower'])<=b['output_lower'] and
            b['output_upper']<=q(statistics['support']['upper']),'FEM_MEAN_SUPPORT')
    return {k:format_q(v) for k,v in b.items()}


def validate_box(c,budget=None):
    budget=budget or Budget();_fields(c,['format','base','law'])
    require(c['format']==BOX_FORMAT,'FEM_BOX_MEAN_FORMAT')
    require(c['law']=={'kind':LAW},'FEM_BOX_MEAN_LAW')
    validate_claim(c['base'],budget);return c


def check_box(c,source,budget=None):
    budget=budget or Budget();validate_box(c,budget)
    require(canonical(c['base'],budget.limits)==canonical(source,budget.limits),'FEM_BOX_MEAN_PREMISE_BINDING')
    return True


def law_identity(c,budget=None):
    budget=budget or Budget();validate_box(c,budget)
    return digest({'kind':LAW,'parameter_box':c['base']['output']['family']['model']['parameter_box']},budget.limits)


def target_identity(c,budget=None):
    budget=budget or Budget();validate_box(c,budget)
    return digest({'kind':'actual-pde-integral-expectation/v1','model':model_identity(c['base']['output'],budget),
                   'law':law_identity(c,budget)},budget.limits)


def display(c,budget=None,*,canonical_law=False):
    budget=budget or Budget()
    if canonical_law:validate_box(c,budget);c=c['base']
    b=bounds(c,budget);s=c['statistics'];o=c['output']
    return {'dimension':o['family']['model']['dimension'],'parameter_count':o['family']['model']['parameter_count'],
            **{k:format_q(v) for k,v in b.items()},'count':s['count'],
            'support':s['support'].copy(),'statistical_numerical_error':s['numerical_error'],
            'sampling_radius':s['sampling_radius'],'total_radius':s['total_radius'],'risk':s['risk'],
            'law':LAW if canonical_law else 'conditional-input-law/v1'}
