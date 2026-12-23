"""Exact, continuous-box numerical families and statistical composition guards.

The exact model contains A, RHS coefficients, parameter box and QoI. Candidates
and tolerances are outside it. No finite sample of solved instances is taken as
a uniform accuracy certificate; every coefficient equation must be certified.
"""
from .csr import CSR
from .rational import rational, format_q
from ..core.budget import Budget
from ..core.codec import canonical, digest
from ..core.errors import require
from ..core.types import unit_type

FAMILY_FORMAT = 'scicert-affine-family-claim/0.1'
TYPED_FAMILY_FORMAT = 'scicert-affine-family-claim/0.2'
MEAN_FORMAT = 'scicert-affine-mean-claim/0.1'

def output_type(claim):
    if claim['format']==FAMILY_FORMAT:
        return {'kind':'difference','dimension':claim['model']['output_dimension']}
    return claim['model']['output_type']


def model_identity(claim, budget=None):
    budget = budget or Budget()
    validate_claim(claim,budget)
    return digest({'format':'scicert-affine-model/0.1','model':claim['model']},budget.limits)


def fields(value, keys):
    require(type(value) is dict and set(value) == set(keys), 'AFFINE_FIELDS')
    return value


def validate_claim(claim, budget=None):
    budget = budget or Budget()
    bits = min(budget.limits.input_integer_bits, 4096)

    def q(value):
        return budget.fraction(rational(value, bits))

    fields(claim, ['format', 'model', 'candidate_coefficients', 'coordinate_radius'])
    require(claim['format'] in (FAMILY_FORMAT,TYPED_FAMILY_FORMAT), 'AFFINE_FORMAT')
    m = fields(claim['model'], ['operator', 'rhs_coefficients', 'parameter_box', 'qoi',
        'output_dimension' if claim['format']==FAMILY_FORMAT else 'output_type'])
    a = fields(m['operator'], ['kind', 'n', 'rows', 'columns', 'values'])
    require(a['kind'] == 'csr/v1' and type(a['n']) is int and 0 < a['n'] <= 100000, 'AFFINE_OPERATOR')
    require(type(a['rows']) is list and all(type(x) is int and 0 <= x <= 2000000 for x in a['rows'])
            and type(a['columns']) is list and all(type(x) is int and 0 <= x <= 99999 for x in a['columns']),
            'AFFINE_OPERATOR')
    CSR(a['n'], a['rows'], a['columns'], a['values'], budget)
    require(len(a['values']) <= 2000000, 'AFFINE_OPERATOR')
    for value in a['values']:
        q(value)
    rhs = m['rhs_coefficients']
    require(type(rhs) is list and 0 < len(rhs) <= 16, 'AFFINE_COEFFICIENT_COUNT')
    candidates = claim['candidate_coefficients']
    require(type(candidates) is list and len(candidates) == len(rhs), 'AFFINE_CANDIDATE_SHAPE')
    for row in rhs+candidates:
        require(type(row) is list and len(row) == a['n'], 'AFFINE_VECTOR_SHAPE')
        for value in row:
            q(value)
    box = m['parameter_box']
    require(type(box) is list and len(box) == len(rhs), 'AFFINE_BOX_SHAPE')
    for interval in box:
        fields(interval, ['lower', 'upper'])
        require(q(interval['lower']) <= q(interval['upper']), 'AFFINE_EMPTY_BOX')
    g = fields(m['qoi'], ['offset', 'weights'])
    require(type(g['weights']) is list and len(g['weights']) == a['n'], 'AFFINE_QOI_SHAPE')
    for value in [g['offset'], *g['weights']]:
        q(value)
    from ..core.measures import measure_type
    measure_type(output_type(claim))
    require(q(claim['coordinate_radius']) >= 0, 'AFFINE_RADIUS')
    return claim


def family_bounds(claim, budget=None):
    budget = budget or Budget()
    validate_claim(claim, budget)
    bits = min(budget.limits.input_integer_bits, 4096)
    def q(value):
        return budget.fraction(rational(value, bits))
    m = claim['model']
    weights = [q(x) for x in m['qoi']['weights']]
    def total(values):
        result = q('0/1')
        for value in values:
            result = budget.fraction(result+value)
        return result
    coefficients = [total(budget.fraction(w*q(x)) for w,x in zip(weights,row))
                    for row in claim['candidate_coefficients']]
    error = budget.fraction(total(map(abs,weights))*q(claim['coordinate_radius']))
    lower = upper = q(m['qoi']['offset'])
    for interval, coefficient in zip(m['parameter_box'], coefficients):
        a = budget.fraction(q(interval['lower'])*coefficient)
        b = budget.fraction(q(interval['upper'])*coefficient)
        lower, upper = budget.fraction(lower+min(a,b)), budget.fraction(upper+max(a,b))
    return {'coordinate_radius':q(claim['coordinate_radius']), 'qoi_radius':error,
            'report_lower':lower, 'report_upper':upper,
            'output_lower':budget.fraction(lower-error), 'output_upper':budget.fraction(upper+error)}


def check_coefficients(claim, claims, budget=None):
    budget = budget or Budget()
    validate_claim(claim, budget)
    m = claim['model']
    require(type(claims) is list and len(claims) == len(m['rhs_coefficients']), 'AFFINE_COEFFICIENT_COUNT')
    total = rational('0/1')
    for k, source in enumerate(claims):
        budget.tick()
        # Each source is a typed solver claim checked by the common elaborator.
        required = {'operator':m['operator'], 'rhs':m['rhs_coefficients'][k],
                    'candidate':claim['candidate_coefficients'][k]}
        require(canonical({name:source[name] for name in required}, budget.limits) ==
                canonical(required, budget.limits), 'AFFINE_COEFFICIENT_BINDING')
        radius = budget.fraction(rational(source['coordinate_radius'], min(budget.limits.input_integer_bits,4096)))
        require(radius >= 0, 'AFFINE_COEFFICIENT_RADIUS')
        interval = m['parameter_box'][k]
        magnitude = max(abs(rational(interval['lower'])),abs(rational(interval['upper'])))
        total = budget.fraction(total+budget.fraction(magnitude*radius))
    require(total <= rational(claim['coordinate_radius']), 'AFFINE_UNIFORM_BUDGET')
    return {'coefficient_coordinate_budget':format_q(total),
            **{name:format_q(value) for name,value in family_bounds(claim,budget).items()}}


def validate_mean_claim(claim, budget=None):
    budget = budget or Budget()
    fields(claim, ['format', 'family', 'statistics'])
    require(claim['format'] == MEAN_FORMAT, 'AFFINE_MEAN_FORMAT')
    validate_claim(claim['family'], budget)
    # The existing common formula checker owns statistical claim syntax.
    from ..core.proof_program import formula
    formula({'tag':'atom','profile':'bounded-iid/v1','claim':claim['statistics']},budget)
    return claim


def check_mean(claim, family_claim, statistical_claim, budget=None):
    budget = budget or Budget()
    validate_mean_claim(claim,budget)
    require(canonical(claim['family'],budget.limits) == canonical(family_claim,budget.limits) and
            canonical(claim['statistics'],budget.limits) == canonical(statistical_claim,budget.limits),
            'AFFINE_MEAN_BINDING')
    bounds = family_bounds(family_claim,budget)
    s = statistical_claim
    require(bounds['qoi_radius'] <= rational(s['numerical_error'],256), 'AFFINE_STATISTICAL_NUMERICAL_BUDGET')
    require(rational(s['support']['lower'],256) <= bounds['output_lower'] and
            bounds['output_upper'] <= rational(s['support']['upper'],256), 'AFFINE_STATISTICAL_SUPPORT')
    return {key:format_q(value) for key,value in bounds.items()}
