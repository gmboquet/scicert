"""Exact observed arithmetic and application of a concrete mean certificate.

Finite checks establish only the submitted record. They do not establish an
acquisition joint law or an almost-sure execution bound for a random procedure.
"""
from ..core.budget import Budget
from ..core.codec import canonical
from ..core.errors import require
from ..numerics.rational import rational, format_q
from .uniform_box import validate_claim as validate_procedure

FORMAT = 'scicert-mean-report-claim/0.1'
MAX_OBSERVATIONS = 128


def validate_claim(claim, budget=None):
    budget = budget or Budget()
    require(type(claim) is dict and set(claim)=={
        'format','procedure','inputs','values','execution_error','center','radius'}, 'MEAN_REPORT_FIELDS')
    require(claim['format']==FORMAT, 'MEAN_REPORT_FORMAT')
    validate_procedure(claim['procedure'],budget)
    bits = min(budget.limits.input_integer_bits,4096)
    require(type(claim['inputs']) is list and len(claim['inputs'])<=MAX_OBSERVATIONS and
            type(claim['values']) is list and len(claim['values'])<=MAX_OBSERVATIONS,
            'MEAN_REPORT_CAPACITY')
    for row in claim['inputs']:
        require(type(row) is list and len(row)<=16, 'MEAN_REPORT_INPUT_SHAPE')
        for value in row: budget.fraction(rational(value,bits))
    for value in claim['values']+[claim[k] for k in ['execution_error','center','radius']]:
        budget.fraction(rational(value,bits))
    return claim


def check_claim(claim, procedure, budget=None):
    budget = budget or Budget()
    validate_claim(claim,budget)
    require(canonical(claim['procedure'],budget.limits)==canonical(procedure,budget.limits),
            'MEAN_REPORT_PREMISE_BINDING')
    base = claim['procedure']['base']; family = base['family']; model = family['model']
    n = base['statistics']['count']; k = len(model['parameter_box'])
    require(len(claim['inputs'])==n and len(claim['values'])==n, 'MEAN_REPORT_COUNT')
    require(all(len(row)==k for row in claim['inputs']), 'MEAN_REPORT_INPUT_SHAPE')
    bits = min(budget.limits.input_integer_bits,4096)
    def q(x): return budget.fraction(rational(x,bits))
    def add(a,b): return budget.fraction(a+b)
    def mul(a,b): return budget.fraction(a*b)
    coefficients = []
    for row in family['candidate_coefficients']:
        total = q('0/1')
        for w,v in zip(model['qoi']['weights'],row): total = add(total,mul(q(w),q(v)))
        coefficients.append(total)
    error = q(claim['execution_error'])
    require(error>=0, 'MEAN_REPORT_EXECUTION_ERROR')
    total = q('0/1')
    for row,value in zip(claim['inputs'],claim['values']):
        prediction = q(model['qoi']['offset'])
        for x,box,coefficient in zip(row,model['parameter_box'],coefficients):
            require(q(box['lower'])<=q(x)<=q(box['upper']), 'MEAN_REPORT_OUTSIDE_BOX')
            prediction = add(prediction,mul(q(x),coefficient))
        require(abs(add(q(value),-prediction))<=error, 'MEAN_REPORT_VALUE_ERROR')
        total = add(total,q(value))
    require(q(claim['center'])==budget.fraction(total/n), 'MEAN_REPORT_CENTER')
    require(q(claim['radius'])>=0 and
            q(claim['radius'])>=add(q(base['statistics']['total_radius']),error), 'MEAN_REPORT_RADIUS')
    return True


def display(claim, budget=None):
    budget = budget or Budget()
    validate_claim(claim,budget)
    bits = min(budget.limits.input_integer_bits,4096)
    def q(x): return budget.fraction(rational(x,bits))
    center,radius = q(claim['center']),q(claim['radius'])
    return {'center':format_q(center),'radius':format_q(radius),
            'lower':format_q(budget.fraction(center-radius)),
            'upper':format_q(budget.fraction(center+radius)),
            'execution_error':format_q(q(claim['execution_error'])),
            'risk':claim['procedure']['base']['statistics']['risk']}
