"""Source-bound actual FEM bounds/coverage in declared unit readings."""
from copy import deepcopy
from .budget import Budget
from .codec import canonical,digest
from .dimensions import exponents
from .errors import require
from . import scientific_context,unit_scale
from ..numerics.rational import rational

FORMAT='scicert-fem-unit-mean-claim/0.1'


def validate_claim(c,budget=None):
    budget=budget or Budget();unit_scale.fields(c,['format','base','units','energy_scale','output_scale',
        'energy_radius','output_radius','total_radius'])
    require(c['format']==FORMAT,'UNIT_FEM_MEAN_FORMAT')
    scientific_context.validate_mean(c['base'],budget);exponents(c['units'],budget)
    for key in ('energy_scale','output_scale'):
        unit_scale.fields(c[key],['lower','upper'])
        for q in c[key].values():budget.fraction(rational(q,min(budget.limits.input_integer_bits,256)))
    for key in ('energy_radius','output_radius','total_radius'):
        budget.fraction(rational(c[key],min(budget.limits.input_integer_bits,4096)))
    return c


def scale_claims(c,budget=None):
    budget=budget or Budget();validate_claim(c,budget)
    d=scientific_context.dimensions(c['base']['context'],budget)
    return tuple({'format':unit_scale.FORMAT,'bases':deepcopy(c['units']),
        'dimension':d[dimension],**deepcopy(c[key])} for key,dimension in [('energy_scale','energy'),('output_scale','output')])


def check(c,output,procedure,energy_witness,output_witness,budget=None):
    budget=budget or Budget();validate_claim(c,budget)
    scientific_context.check_mean(c['base'],output,procedure,budget)
    energy,quantity=scale_claims(c,budget)
    unit_scale.check(energy,energy_witness,budget);unit_scale.check(quantity,output_witness,budget)
    def q(value):return budget.fraction(rational(value,min(budget.limits.input_integer_bits,4096)))
    energy_radius,output_radius,total_radius=(q(c[key]) for key in ('energy_radius','output_radius','total_radius'))
    require(min(energy_radius,output_radius,total_radius)>=0,'UNIT_FEM_MEAN_RADIUS_SIGN')
    base=c['base']['procedure']['base']
    require(q(base['output']['family']['energy_radius'])<=budget.fraction(q(c['energy_scale']['lower'])*energy_radius),
            'UNIT_FEM_MEAN_ENERGY_BUDGET')
    require(q(base['output']['output_radius'])<=budget.fraction(q(c['output_scale']['lower'])*output_radius),
            'UNIT_FEM_MEAN_OUTPUT_BUDGET')
    require(q(base['statistics']['total_radius'])<=budget.fraction(q(c['output_scale']['lower'])*total_radius),
            'UNIT_FEM_MEAN_TOTAL_BUDGET')
    return True


def target_identity(c,budget=None):
    budget=budget or Budget();validate_claim(c,budget)
    return digest({'kind':'unit-reading-pde-integral-expectation/v1',
        'reference_target':scientific_context.target_identity(c['base'],budget,mean=True),'units':c['units']},budget.limits)


def display(c,budget=None):
    budget=budget or Budget();validate_claim(c,budget)
    return {'reference':scientific_context.display(c['base'],budget,mean=True),
        **{key:deepcopy(c[key]) for key in ('units','energy_scale','output_scale','energy_radius','output_radius','total_radius')},
        'center_semantics':'exact-reference-predictor-average-divided-by-actual-output-scale/v1'}
