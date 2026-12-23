"""Exact Cartesian complex values and dimension-aware scalar typing.

Components use the existing exact numeric or SI difference-quantity semantics.
No binary floating point, implicit affine origin, or numerical phase estimate is
introduced by this representation.
"""
from dataclasses import dataclass
from typing import Any

from .ast import LanguageError
from .types import Type, NUMERIC, RATIONAL, BOOL, ZERO_DIMENSION, join, quantity_type, complex_type

BUILTINS = {'complex','conjugate','real_part','imag_part','norm_squared','same_phase'}


@dataclass(frozen=True)
class ComplexValue:
    component_type: Type
    real: Any
    imag: Any


def scalar_type(operator, left, right):
    if operator not in {'+','-','*','/','==','!='}:
        raise LanguageError('COMPLEX_OPERATION','unsupported complex scalar operation')
    if operator in {'+','-','==','!='}:
        result = join(left,right)
        if result.name not in NUMERIC | {'Quantity','$TypeVariable'}:
            raise LanguageError('COMPLEX_COMPONENT_TYPE','complex components require exact numbers or differences')
        return result
    if left.name not in NUMERIC | {'Quantity'} or right.name not in NUMERIC | {'Quantity'}:
        raise LanguageError('COMPLEX_COMPONENT_TYPE','a product needs known numeric or quantity component types')
    if left.name in NUMERIC and right.name in NUMERIC:
        result=join(left,right)
        return RATIONAL if operator=='/' and result.name=='Integer' else result
    ld=left.args[0]if left.name=='Quantity'else ZERO_DIMENSION
    rd=right.args[0]if right.name=='Quantity'else ZERO_DIMENSION
    dim=tuple(a+(1 if operator=='*'else -1)*b for a,b in zip(ld,rd))
    if any(abs(x)>127 for x in dim):
        raise LanguageError('UNIT_RESOURCE_LIMIT','complex result dimension exceeds the admitted range')
    return quantity_type(dim)


def arithmetic_type(operator,left,right):
    l=left.args[0]if left.name=='Complex'else left
    r=right.args[0]if right.name=='Complex'else right
    result=scalar_type(operator,l,r)
    return BOOL if operator in {'==','!='}else complex_type(result)
