"""Keep unqualified error indicators distinct from rigorous solution bounds."""
from fractions import Fraction

from ..core.budget import Budget
from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q, rational
from .mixle_discrete import exact_scalar

INDICATOR_SOURCE = 'scicert-mixle-residual-indicators/0.1'

def residual_indicator_record(indicators,*,mesh_digest,operator_digest):
    values=[exact_scalar(x) for x in indicators];require(all(x>=0 for x in values),'INDICATOR_RANGE')
    return {'format':'scicert-error-indicators/0.2','mesh':mesh_digest,'operator':operator_digest,'indicators':[format_q(x) for x in values],'authority':'diagnostic','reliability_constant':None,'missing_obligations':['Reliability theorem and computable constant','Geometry and quadrature enclosures','Roundoff and boundary-condition error']}


def replay_residual_indicators(source, *, expected_source, mesh_digest, operator_digest, cell_count, limits=None):
    """Replay both stored indicator channels for every cell of the pinned mesh."""
    value = decode(source, limits)
    require(type(expected_source) is str and raw_digest(source) == expected_source, 'MIXLE_SOURCE_BINDING')
    require(type(value) is dict and set(value) == {'format', 'mesh_digest', 'operator_digest', 'method', 'indicators'}
            and value['format'] == INDICATOR_SOURCE, 'INDICATOR_FIELDS')
    require(type(mesh_digest) is str and bool(mesh_digest) and value['mesh_digest'] == mesh_digest
            and type(operator_digest) is str and bool(operator_digest) and value['operator_digest'] == operator_digest,
            'INDICATOR_MODEL_BINDING')
    require(type(value['method']) is str and bool(value['method']), 'INDICATOR_METHOD')
    rows = value['indicators']
    require(type(rows) is list and type(cell_count) is int and cell_count > 0
            and len(rows) == cell_count, 'INDICATOR_CELL_COVERAGE')
    budget = Budget(limits)
    total = Fraction(0)
    indicators = []
    for cell, row in enumerate(rows):
        require(type(row) is dict and set(row) == {'cell_id', 'interior_residual', 'facet_jump_residual'},
                'INDICATOR_FIELDS')
        require(type(row['cell_id']) is int and row['cell_id'] == cell, 'INDICATOR_CELL_COVERAGE')
        interior = budget.fraction(rational(row['interior_residual'], budget.limits.input_integer_bits))
        jump = budget.fraction(rational(row['facet_jump_residual'], budget.limits.input_integer_bits))
        require(interior >= 0 and jump >= 0, 'INDICATOR_RANGE')
        squared = budget.fraction(interior * interior + jump * jump)
        total = budget.fraction(total + squared)
        indicators.append({**row, 'indicator_squared': format_q(squared)})
    return {'format': 'scicert-error-indicators/0.3', 'source_sha256': expected_source,
            'mesh': mesh_digest, 'operator': operator_digest, 'method': value['method'],
            'indicators': indicators, 'global_indicator_squared': format_q(total),
            'authority': 'diagnostic', 'reliability_constant': None, 'solution_error_bound_established': False}
