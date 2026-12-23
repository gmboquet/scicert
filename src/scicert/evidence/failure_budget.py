"""Same-law failure accounting; channel probabilities are mathematical premises.

The owned canonical example supplies an exact uniform-threshold fault event.
Actual sampler/producer failure probabilities require separate evidence.
"""
from ..core.budget import Budget
from ..core.codec import canonical
from ..core.errors import require
from ..numerics.rational import rational,format_q
from .input_bridge import validate_claim as validate_bridge

FORMAT='scicert-failure-budget-claim/0.1'
CHANNELS=('law_risk','input_risk','execution_risk')

def validate_claim(c,budget=None):
    budget=budget or Budget()
    require(type(c) is dict and set(c)=={'format','bridge',*CHANNELS,'total_risk'},'FAILURE_BUDGET_FIELDS')
    require(c['format']==FORMAT,'FAILURE_BUDGET_FORMAT');validate_bridge(c['bridge'],budget)
    for k in (*CHANNELS,'total_risk'):
        budget.fraction(rational(c[k],min(budget.limits.input_integer_bits,4096)))
    return c

def allocation(c,budget=None):
    budget=budget or Budget();validate_claim(c,budget)
    def q(x):return budget.fraction(rational(x,min(budget.limits.input_integer_bits,4096)))
    statistical=q(c['bridge']['report']['procedure']['base']['statistics']['risk'])
    total=statistical
    for k in CHANNELS:total=budget.fraction(total+q(c[k]))
    return {'statistical_risk':format_q(statistical),**{k:format_q(q(c[k])) for k in CHANNELS},
        'allocated_risk':format_q(min(q('1/1'),total)),'total_risk':format_q(q(c['total_risk']))}

def check_claim(c,bridge,budget=None):
    budget=budget or Budget();validate_claim(c,budget)
    require(canonical(c['bridge'],budget.limits)==canonical(bridge,budget.limits),'FAILURE_BUDGET_PREMISE_BINDING')
    for k in (*CHANNELS,'total_risk'):
        value=rational(c[k],min(budget.limits.input_integer_bits,4096))
        require(0<=value<=1,'FAILURE_BUDGET_RANGE')
    a=allocation(c,budget)
    require(rational(a['allocated_risk'])<=rational(a['total_risk']),'FAILURE_BUDGET_TOTAL')
    return True
