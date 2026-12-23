"""Quantized input coupling with exact, candidate-derived sensitivity budgets."""
from copy import deepcopy
from ..core.budget import Budget
from ..core.codec import canonical
from ..core.errors import require
from ..numerics.rational import rational,format_q
from .mean_report import validate_claim as validate_report, display as report_display

FORMAT='scicert-input-bridge-claim/0.1'

def validate_claim(c,budget=None):
    budget=budget or Budget()
    require(type(c) is dict and set(c)=={'format','report','grid','radius'},'INPUT_BRIDGE_FIELDS')
    require(c['format']==FORMAT,'INPUT_BRIDGE_FORMAT')
    validate_report(c['report'],budget)
    require(type(c['grid']) is int and 0<c['grid']<=2147483647,'INPUT_BRIDGE_GRID')
    budget.fraction(rational(c['radius'],min(budget.limits.input_integer_bits,4096)))
    return c

def bounds(c,budget=None):
    budget=budget or Budget();validate_claim(c,budget)
    def q(x):return budget.fraction(rational(x,min(budget.limits.input_integer_bits,4096)))
    f=c['report']['procedure']['base']['family'];m=f['model'];errors=[];shift=q('0/1')
    for box,row in zip(m['parameter_box'],f['candidate_coefficients']):
        error=budget.fraction((q(box['upper'])-q(box['lower']))/c['grid'])
        coefficient=q('0/1')
        for w,v in zip(m['qoi']['weights'],row):coefficient=budget.fraction(coefficient+budget.fraction(q(w)*q(v)))
        errors.append(format_q(error));shift=budget.fraction(shift+budget.fraction(abs(coefficient)*error))
    return {'grid':c['grid'],'coordinate_errors':errors,'predictor_shift':format_q(shift)}

def check_claim(c,report,budget=None):
    budget=budget or Budget();validate_claim(c,budget)
    require(canonical(c['report'],budget.limits)==canonical(report,budget.limits),'INPUT_BRIDGE_PREMISE_BINDING')
    b=bounds(c,budget)
    bits=min(budget.limits.input_integer_bits,4096)
    require(rational(c['radius'],bits)>=budget.fraction(rational(c['report']['radius'],bits)+
        rational(b['predictor_shift'],bits)), 'INPUT_BRIDGE_RADIUS')
    return True

def inflated(c,budget=None):
    budget=budget or Budget();b=bounds(c,budget);r=deepcopy(c['report'])
    r['execution_error']=format_q(budget.fraction(rational(r['execution_error'])+rational(b['predictor_shift'])))
    r['radius']=c['radius'];return r

def display(c,budget=None):return report_display(inflated(c,budget),budget)
