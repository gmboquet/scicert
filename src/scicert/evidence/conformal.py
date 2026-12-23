"""Exact split-conformal rank, numerical padding and realized-cutoff certificates.

Exchangeability remains a real measure-theoretic hypothesis. A cutoff record
establishes its arithmetic rule, never conditional coverage given that record.
"""
from fractions import Fraction

from ..core.budget import Budget
from ..core.codec import canonical
from ..core.errors import require
from ..core.measures import measure_type
from ..numerics.rational import rational, format_q

FORMAT='scicert-conformal-claim/0.1'
FAMILY_FORMAT='scicert-conformal-family-claim/0.1'
CUTOFF_FORMAT='scicert-conformal-cutoff-claim/0.1'
REPORT_FORMAT='scicert-conformal-report-claim/0.1'
ASSUMPTIONS=('probability-measure','ae-measurable-exact-residual-score-vector',
             'exchangeable-exact-residual-score-law','uniform-calibration-predictor-error',
             'uniform-test-predictor-error')


def fields(value, names):
    require(type(value) is dict and set(value)==set(names),'CONFORMAL_FIELDS')
    return value


def q(value, budget):
    return budget.fraction(rational(value,min(256,budget.limits.input_integer_bits)))


def same(a,b,budget):
    return canonical(a,budget.limits)==canonical(b,budget.limits)


def validate_claim(c,budget=None):
    budget=budget or Budget()
    fields(c,['format','output_type','calibration_count','rank','calibration_error','test_error','risk'])
    require(c['format']==FORMAT,'CONFORMAL_FORMAT');measure_type(c['output_type'])
    require(type(c['calibration_count']) is int and 0<=c['calibration_count']<=2147483646 and
            type(c['rank']) is int and 0<=c['rank']<=2147483647,'CONFORMAL_COUNT')
    for key in ['calibration_error','test_error','risk']:q(c[key],budget)
    return c


def check_claim(c,budget=None):
    budget=budget or Budget();validate_claim(c,budget)
    n,k=c['calibration_count'],c['rank']
    require(n>0 and 0<k<=n+1,'CONFORMAL_RANK')
    require(q(c['calibration_error'],budget)>=0 and q(c['test_error'],budget)>=0,'CONFORMAL_ERROR')
    risk=q(c['risk'],budget);require(0<risk<=1,'CONFORMAL_RISK')
    require(budget.fraction(Fraction(n+1-k,n+1))<=risk,'CONFORMAL_FINITE_SAMPLE_RISK')
    return True


def rank_for(n,risk):
    require(type(n) is int and 0<n<=2147483646,'CONFORMAL_COUNT')
    risk=rational(risk,256);require(0<risk<=1,'CONFORMAL_RISK')
    threshold=(n+1)*(1-risk)
    return max(1,-(-threshold.numerator//threshold.denominator))


def validate_family(c,budget=None):
    budget=budget or Budget();fields(c,['format','family','procedure'])
    require(c['format']==FAMILY_FORMAT,'CONFORMAL_FAMILY_FORMAT')
    from ..numerics.affine_family import validate_claim as validate_numerical
    validate_numerical(c['family'],budget);validate_claim(c['procedure'],budget)
    return c


def check_family(c,family,procedure,budget=None):
    budget=budget or Budget();validate_family(c,budget)
    require(same(c['family'],family,budget) and same(c['procedure'],procedure,budget),'CONFORMAL_PREMISE')
    from ..numerics.affine_family import output_type,family_bounds
    require(measure_type(procedure['output_type'])==measure_type(output_type(family)),'CONFORMAL_OUTPUT_TYPE')
    error=family_bounds(family,budget)['qoi_radius']
    require(error<=q(procedure['calibration_error'],budget),'CONFORMAL_CALIBRATION_BUDGET')
    require(error<=q(procedure['test_error'],budget),'CONFORMAL_TEST_BUDGET')
    return True


def validate_cutoff(c,budget=None):
    budget=budget or Budget();fields(c,['format','procedure','values','cutoff'])
    require(c['format']==CUTOFF_FORMAT,'CONFORMAL_CUTOFF_FORMAT');validate_claim(c['procedure'],budget)
    require(type(c['values']) is list and len(c['values'])<=1024,'CONFORMAL_RECORD_CAP')
    for value in c['values']:q(value,budget)
    if c['cutoff'] is not None:q(c['cutoff'],budget)
    return c


def check_cutoff(c,budget=None):
    budget=budget or Budget();validate_cutoff(c,budget);check_claim(c['procedure'],budget)
    n,k=c['procedure']['calibration_count'],c['procedure']['rank']
    values=[q(x,budget) for x in c['values']]
    require(len(values)==n and all(x>=0 for x in values),'CONFORMAL_SCORE_RECORD')
    if k==n+1:require(c['cutoff'] is None,'CONFORMAL_FULL_SET')
    else:
        require(c['cutoff'] is not None,'CONFORMAL_FINITE_CUTOFF')
        cutoff=q(c['cutoff'],budget)
        require(cutoff>=0 and sum(x<cutoff for x in values)<k<=sum(x<=cutoff for x in values),
                'CONFORMAL_ORDER_STATISTIC')
    return True


def cutoff_record(procedure,values):
    """Construct a candidate; the verifier independently checks its order statistic."""
    check_claim(procedure)
    values=list(values)
    parsed=[rational(x,256) for x in values]
    n,k=procedure['calibration_count'],procedure['rank']
    require(len(parsed)==n and n<=1024,'CONFORMAL_SCORE_RECORD')
    return {'format':CUTOFF_FORMAT,'procedure':procedure,'values':list(values),
            'cutoff':None if k==n+1 else format_q(sorted(parsed)[k-1])}


def validate_report(c,budget=None):
    budget=budget or Budget();fields(c,['format','prediction','cutoff'])
    require(c['format']==REPORT_FORMAT,'CONFORMAL_REPORT_FORMAT')
    validate_family(c['prediction'],budget);validate_cutoff(c['cutoff'],budget)
    return c


def check_report(c,prediction,cutoff,budget=None):
    budget=budget or Budget();validate_report(c,budget)
    require(same(c['prediction'],prediction,budget) and same(c['cutoff'],cutoff,budget),'CONFORMAL_REPORT_PREMISE')
    require(same(cutoff['procedure'],prediction['procedure'],budget),'CONFORMAL_REPORT_PROCEDURE')
    return True


def display_cutoff(c,budget=None):
    budget=budget or Budget();validate_cutoff(c,budget)
    padding=budget.fraction(q(c['procedure']['calibration_error'],budget)+q(c['procedure']['test_error'],budget))
    return {'cutoff':c['cutoff'],'padding':format_q(padding),
            'radius':None if c['cutoff'] is None else format_q(budget.fraction(q(c['cutoff'],budget)+padding))}
