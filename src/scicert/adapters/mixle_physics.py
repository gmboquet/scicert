"""Explicit physical dimension/scale transport; legacy unchecked mode is rejected."""
from ..core.errors import require
from ..core.types import unit_type
from .mixle_discrete import exact_scalar
from ..numerics.rational import format_q
DIMENSION_ORDER=('length','mass','time','current','temperature','amount','luminous_intensity')

def import_unit_record(record):
    require(type(record) is dict and {'id','dimension','scale_to_si','offset_to_si'} <= set(record),
            'PHYSICAL_UNIT_FIELDS')
    require(type(record['id']) is str and bool(record['id']), 'PHYSICAL_UNIT_IDENTITY')
    dimensions = record['dimension']
    if type(dimensions) is dict:
        require(set(dimensions) == {'exponents'}, 'UNIT_TYPE')
        dimensions = dimensions['exponents']
    dimensions = list(unit_type(dimensions))
    scale=exact_scalar(record['scale_to_si']);offset=exact_scalar(record['offset_to_si']);require(scale>0,'UNIT_SCALE')
    return {'id':record['id'],'unit':dimensions,'scale_to_si':format_q(scale),'offset_to_si':format_q(offset),'conversion_required':scale!=1 or offset!=0,'dimension_order':list(DIMENSION_ORDER)}

def convert_quantity(value,unit_record):
    # Conversion is explicit arithmetic; relabeling raw degrees Celsius as kelvin
    # cannot go through plain dimension equality.
    unit=import_unit_record(unit_record);converted=exact_scalar(value)*exact_scalar(unit['scale_to_si'])+exact_scalar(unit['offset_to_si'])
    return {'tag':'literal','value':format_q(converted),'unit':unit['unit']}
