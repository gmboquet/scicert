"""Exact algebraic enclosures for positive rational-exponent unit scales."""
from fractions import Fraction
from .budget import Budget
from .codec import digest
from .dimensions import exponents
from .errors import require
from ..numerics.rational import rational

FORMAT='scicert-unit-scale-claim/0.1'


def fields(value,names):
    require(type(value) is dict and set(value)==set(names),'UNIT_SCALE_FIELDS')
    return value


def validate_claim(c,budget=None):
    budget=budget or Budget();fields(c,['format','bases','dimension','lower','upper'])
    require(c['format']==FORMAT,'UNIT_SCALE_FORMAT')
    exponents(c['bases'],budget);exponents(c['dimension'],budget)
    for key in ('lower','upper'):budget.fraction(rational(c[key],min(budget.limits.input_integer_bits,256)))
    return c


def validate_witness(w):
    fields(w,['degree','powers'])
    require(type(w['degree']) is int and 0<=w['degree']<=4096,'UNIT_SCALE_DEGREE')
    require(type(w['powers']) is list and len(w['powers'])==7 and
            all(type(p) is int and -4096<=p<=4096 for p in w['powers']),'UNIT_SCALE_POWERS')
    return w


def checked_power(base,exponent,budget):
    """Check intermediates while exponentiating; no unchecked large power."""
    require(exponent>=0 or base!=0,'UNIT_SCALE_ZERO_INVERSE')
    if exponent<0:base=budget.fraction(1/base);exponent=-exponent
    result=Fraction(1)
    while exponent:
        budget.tick()
        if exponent&1:result=budget.fraction(result*base)
        exponent//=2
        if exponent:base=budget.fraction(base*base)
    return result


def check(c,w,budget=None):
    budget=budget or Budget();validate_claim(c,budget);validate_witness(w)
    bases=exponents(c['bases'],budget);dimension=exponents(c['dimension'],budget)
    require(all(b>0 for b in bases),'UNIT_SCALE_POSITIVE_BASES')
    require(w['degree']>0,'UNIT_SCALE_POSITIVE_DEGREE')
    require(all(budget.fraction(w['degree']*d)==p for d,p in zip(dimension,w['powers'],strict=True)),
            'UNIT_SCALE_EXPONENT_BINDING')
    lower,upper=(budget.fraction(rational(c[k],min(budget.limits.input_integer_bits,256))) for k in ('lower','upper'))
    require(lower>=0 and upper>=0,'UNIT_SCALE_ROOT_BRANCH')
    product=Fraction(1)
    for b,p in zip(bases,w['powers'],strict=True):product=budget.fraction(product*checked_power(b,p,budget))
    require(checked_power(lower,w['degree'],budget)<=product<=checked_power(upper,w['degree'],budget),
            'UNIT_SCALE_POWER_BOUNDS')
    return product


def target_identity(c,budget=None):
    budget=budget or Budget();validate_claim(c,budget)
    return digest({'kind':'positive-rational-exponent-unit-scale/v1','bases':c['bases'],
                   'dimension':c['dimension']},budget.limits)
