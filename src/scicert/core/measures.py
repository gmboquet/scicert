"""Scientific scalar types, affine units and exact arithmetic guards.

Points are coordinates in a nominal affine line. Differences form a vector
space. Unit definitions are mathematical charts, not physical calibration or
proof of a datum. No type conversion is inferred from dimension equality alone.
"""
import re
from fractions import Fraction

from .budget import Budget
from .codec import canonical
from .errors import require
from .types import unit_type
from ..numerics.rational import rational,format_q

CALC_FORMAT='scicert-measure-calculation/0.1'
UNIT_MEAN_FORMAT='scicert-unit-mean-claim/0.1'


def fields(value,keys):
    require(type(value) is dict and set(value)==set(keys),'MEASURE_FIELDS')
    return value


def measure_type(value):
    require(type(value) is dict and value.get('kind') in ('difference','point'),'MEASURE_TYPE')
    kind=value['kind']
    fields(value,['kind','dimension'] if kind=='difference' else ['kind','dimension','origin'])
    dimension=unit_type(value['dimension'])
    origin=None
    if kind=='point':
        origin=value['origin']
        require(type(origin) is str and re.fullmatch(r'sha256:[0-9a-f]{64}',origin) is not None,'MEASURE_ORIGIN')
    return kind,dimension,origin


def q(value,budget):
    return budget.fraction(rational(value,min(budget.limits.input_integer_bits,4096)))


def unit(value,budget=None):
    budget=budget or Budget()
    fields(value,['type','scale','offset']);ty=measure_type(value['type'])
    scale,offset=q(value['scale'],budget),q(value['offset'],budget)
    require(scale>0,'MEASURE_SCALE')
    require(ty[0]=='point' or offset==0,'DIFFERENCE_OFFSET')
    return ty,scale,offset


def reading(value,budget=None):
    budget=budget or Budget();fields(value,['unit','value'])
    ty,scale,offset=unit(value['unit'],budget)
    reference=budget.fraction(budget.fraction(scale*q(value['value'],budget))+offset)
    return ty,reference


def infer(operation,left,right):
    a,d,origin=measure_type(left);b,e,other=measure_type(right)
    if operation=='convert':
        require((a,d,origin)==(b,e,other),'MEASURE_CONVERSION_TYPE')
        return left
    if operation in ('add','sub'):
        require(d==e,'MEASURE_DIMENSION')
        if a==b=='difference':return {'kind':'difference','dimension':list(d)}
        if a=='point' and b=='difference':return left
        if operation=='add' and a=='difference' and b=='point':return right
        if operation=='sub' and a==b=='point':
            require(origin==other,'MEASURE_ORIGIN_MISMATCH')
            return {'kind':'difference','dimension':list(d)}
        require(False,'AFFINE_POINT_OPERATION')
    require(operation in ('mul','div'),'UNSUPPORTED_MEASURE_OPERATION')
    require(a==b=='difference','AFFINE_POINT_OPERATION')
    exponents=[x+y if operation=='mul' else x-y for x,y in zip(d,e)]
    unit_type(exponents)
    return {'kind':'difference','dimension':exponents}


def validate_calculation(claim,budget=None):
    budget=budget or Budget()
    fields(claim,['format','operation','left','right','result'])
    require(claim['format']==CALC_FORMAT,'MEASURE_FORMAT')
    operation=claim['operation']
    require(type(operation) is str and operation in ('add','sub','mul','div','convert'),'UNSUPPORTED_MEASURE_OPERATION')
    reading(claim['left'],budget);reading(claim['result'],budget)
    if operation=='convert':require(claim['right'] is None,'MEASURE_ARITY')
    else:reading(claim['right'],budget)
    return claim


def check_calculation(claim,budget=None):
    budget=budget or Budget();validate_calculation(claim,budget)
    op=claim['operation'];_,x=reading(claim['left'],budget);result_ty,z=reading(claim['result'],budget)
    left=claim['left']['unit']['type']
    right=left if op=='convert' else claim['right']['unit']['type']
    expected=infer(op,left,right)
    require(measure_type(expected)==result_ty,'MEASURE_RESULT_TYPE')
    y=Fraction(0) if op=='convert' else reading(claim['right'],budget)[1]
    if op=='div':require(y!=0,'MEASURE_DIVISION_BY_ZERO')
    value=budget.fraction(x+y if op=='add' else x-y if op=='sub' else x*y if op=='mul' else x/y if op=='div' else x)
    require(value==z,'MEASURE_RESULT_VALUE')
    return {'reference_value':format_q(value),'result_type':expected,'division_safe':True}


def validate_unit_mean(claim,budget=None):
    budget=budget or Budget();fields(claim,['format','base','unit','radius','risk'])
    require(claim['format']==UNIT_MEAN_FORMAT,'UNIT_MEAN_FORMAT')
    from ..numerics.affine_family import validate_mean_claim
    validate_mean_claim(claim['base'],budget)
    unit(claim['unit'],budget);require(q(claim['radius'],budget)>=0,'UNIT_MEAN_RADIUS')
    risk=q(claim['risk'],budget);require(0<risk<=1,'UNIT_MEAN_RISK')
    return claim


def check_unit_mean(claim,base,budget=None):
    budget=budget or Budget();validate_unit_mean(claim,budget)
    from ..numerics.affine_family import output_type
    require(canonical(claim['base'],budget.limits)==canonical(base,budget.limits),'UNIT_MEAN_BASE')
    ty,scale,_=unit(claim['unit'],budget)
    require(ty==measure_type(output_type(base['family'])),'UNIT_MEAN_TYPE')
    count=base['statistics']['count'];require(type(count) is int and count>0,'UNIT_MEAN_COUNT')
    radius=q(base['statistics']['total_radius'],budget)
    require(radius>=0 and budget.fraction(radius/scale)<=q(claim['radius'],budget),'UNIT_MEAN_RADIUS')
    require(q(base['statistics']['risk'],budget)<=q(claim['risk'],budget),'UNIT_MEAN_RISK')
    return True


def unit_mean_bounds(claim,budget=None):
    budget=budget or Budget();validate_unit_mean(claim,budget)
    from ..numerics.affine_family import family_bounds
    bounds=family_bounds(claim['base']['family'],budget)
    _,scale,offset=unit(claim['unit'],budget)
    return {'coordinate_radius':bounds['coordinate_radius'],
        'qoi_radius':budget.fraction(bounds['qoi_radius']/scale),
        **{key:budget.fraction(budget.fraction(bounds[key]-offset)/scale)
           for key in ['report_lower','report_upper','output_lower','output_upper']}}
