"""Exact witnesses for time-uniform, filtration-indexed mean coverage.

All probabilistic hypotheses are mathematical conditions in the Lean theorem.
This module does not recognize digest strings as evidence of a martingale.
"""
from ..core.budget import Budget
from ..core.codec import canonical
from ..core.errors import require
from ..core.measures import measure_type
from ..numerics.rational import rational
from ..numerics.exp_witness import exp_lower

FORMAT = 'scicert-sequential-claim/0.1'
FAMILY_FORMAT = 'scicert-sequential-family-claim/0.1'
ASSUMPTIONS = (
    'probability-measure', 'standard-borel-sample-space',
    'adapted-centered-observation-process', 'initial-subgaussian-variance-bound',
    'conditional-subgaussian-variance-bound-at-every-future-time',
    'uniform-per-observation-numerical-error-for-every-execution',
)


def fields(value, names):
    require(type(value) is dict and set(value) == set(names), 'SEQUENTIAL_FIELDS')
    return value


def q(value, budget):
    return budget.fraction(rational(value, min(256, budget.limits.input_integer_bits)))


def validate_claim(claim, budget=None):
    budget = budget or Budget()
    fields(claim, ['format', 'output_type', 'variance', 'intercept', 'slope', 'numerical_error', 'risk'])
    require(claim['format'] == FORMAT, 'SEQUENTIAL_FORMAT')
    measure_type(claim['output_type'])
    for name in ['variance', 'intercept', 'slope', 'numerical_error', 'risk']:
        q(claim[name], budget)
    return claim


def validate_witness(witness, budget=None):
    budget = budget or Budget()
    fields(witness, ['prefactor', 'decay', 'prefactor_degree', 'decay_degree'])
    q(witness['prefactor'], budget); q(witness['decay'], budget)
    for key in ['prefactor_degree', 'decay_degree']:
        require(type(witness[key]) is int and 0 <= witness[key] <= 32, 'SEQUENTIAL_DEGREE')
    return witness


def check_witness(claim, witness, budget=None):
    budget = budget or Budget()
    validate_claim(claim, budget); validate_witness(witness, budget)
    v, a, b, error, risk = (q(claim[k], budget) for k in ['variance', 'intercept', 'slope', 'numerical_error', 'risk'])
    p, r = q(witness['prefactor'], budget), q(witness['decay'], budget)
    require(v > 0, 'SEQUENTIAL_VARIANCE')
    require(a >= 0 and b > 0 and error >= 0, 'SEQUENTIAL_BOUNDARY')
    require(0 < risk <= 1, 'SEQUENTIAL_RISK')
    require(0 < p <= 1 and 0 < r < 1, 'SEQUENTIAL_GEOMETRIC')
    exp_lower(budget.fraction(a*b/v), witness['prefactor_degree'], budget.fraction(1/p), budget)
    exp_lower(budget.fraction(b*b/(2*v)), witness['decay_degree'], budget.fraction(1/r), budget)
    require(budget.fraction(2*p*r/(1-r)) <= risk, 'SEQUENTIAL_RISK_BUDGET')
    return True


def radius(claim, count, budget=None):
    """Native reference radius at a positive observation count, not a finite horizon."""
    budget = budget or Budget(); validate_claim(claim, budget)
    require(type(count) is int and count > 0, 'SEQUENTIAL_COUNT')
    return budget.fraction(q(claim['numerical_error'], budget)+q(claim['slope'], budget)+
                           q(claim['intercept'], budget)/count)


def validate_family(claim, budget=None):
    budget = budget or Budget()
    fields(claim, ['format', 'family', 'procedure'])
    require(claim['format'] == FAMILY_FORMAT, 'SEQUENTIAL_FAMILY_FORMAT')
    from ..numerics.affine_family import validate_claim as validate_numerical
    validate_numerical(claim['family'], budget); validate_claim(claim['procedure'], budget)
    return claim


def check_family(claim, family, procedure, budget=None):
    budget = budget or Budget(); validate_family(claim, budget)
    require(canonical(claim['family'], budget.limits) == canonical(family, budget.limits) and
            canonical(claim['procedure'], budget.limits) == canonical(procedure, budget.limits), 'SEQUENTIAL_PREMISE')
    from ..numerics.affine_family import output_type, family_bounds
    require(measure_type(procedure['output_type']) == measure_type(output_type(family)), 'SEQUENTIAL_OUTPUT_TYPE')
    require(family_bounds(family, budget)['qoi_radius'] <= q(procedure['numerical_error'], budget),
            'SEQUENTIAL_NUMERICAL_BUDGET')
    return True


PREDICTABLE_FORMAT = 'scicert-sequential-predictable-claim/0.1'
PREDICTABLE_ASSUMPTIONS = (
    'probability-measure', 'standard-borel-sample-space',
    'adapted-centered-observation-process',
    'initial-subgaussian-with-declared-first-predictable-proxy',
    'conditional-subgaussian-with-declared-prior-filtration-proxy-at-every-future-time',
    'uniform-per-observation-numerical-error-for-every-execution',
)


def validate_predictable(claim, budget=None):
    """Decode the deterministic geometric schedule; no observations are inputs."""
    budget = budget or Budget()
    fields(claim, ['format', 'output_type', 'initial_variance', 'variance_decay',
                   'multiplier', 'numerical_error', 'risk'])
    require(claim['format'] == PREDICTABLE_FORMAT, 'SEQUENTIAL_PREDICTABLE_FORMAT')
    measure_type(claim['output_type'])
    for name in ['initial_variance', 'variance_decay', 'multiplier', 'numerical_error', 'risk']:
        q(claim[name], budget)
    return claim


def check_predictable(claim, budget=None):
    budget = budget or Budget(); validate_predictable(claim, budget)
    require(q(claim['initial_variance'], budget) > 0, 'SEQUENTIAL_PREDICTABLE_VARIANCE')
    decay = q(claim['variance_decay'], budget)
    require(0 < decay < 1, 'SEQUENTIAL_PREDICTABLE_DECAY')
    require(q(claim['multiplier'], budget) > 0, 'SEQUENTIAL_PREDICTABLE_MULTIPLIER')
    require(q(claim['numerical_error'], budget) >= 0, 'SEQUENTIAL_PREDICTABLE_BOUNDARY')
    require(0 < q(claim['risk'], budget) <= 1, 'SEQUENTIAL_PREDICTABLE_RISK')
    return True


def predictable_recomputation(claim, count, budget=None):
    """Recompute every rational component of the shrinking boundary exactly.

    At count N the two-sided risk allocation is risk/(N*(N+1)).  If x is
    twice its reciprocal, bit_length(x.numerator) certifies exp(-L) <= 1/x.
    This avoids floating or unverified logarithm evaluation.
    """
    budget = budget or Budget(); check_predictable(claim, budget)
    require(type(count) is int and count > 0, 'SEQUENTIAL_PREDICTABLE_COUNT')
    v = q(claim['initial_variance'], budget); decay = q(claim['variance_decay'], budget)
    multiplier = q(claim['multiplier'], budget); risk = q(claim['risk'], budget)
    cumulative = budget.fraction(v*(1-decay**count)/(1-decay))
    return _predictable_boundary(count, cumulative, multiplier, risk, q(claim['numerical_error'], budget), budget)


def _predictable_boundary(count, cumulative, multiplier, risk, numerical_error, budget):
    time_risk = budget.fraction(risk/(count*(count+1)))
    reciprocal = budget.fraction(2/time_risk)
    log_bound = reciprocal.numerator.bit_length()
    statistical = budget.fraction((multiplier*cumulative/2+log_bound/multiplier)/count)
    total = budget.fraction(numerical_error+statistical)
    return {'count': count, 'cumulative_variance': cumulative, 'time_risk': time_risk,
            'log_bound': log_bound, 'statistical_radius': statistical, 'radius': total}


def predictable_prefixes(claim, count, budget=None):
    """Compute the same bounds incrementally for a finite observed prefix."""
    budget = budget or Budget()
    check_predictable(claim, budget)
    require(type(count) is int and count >= 0, 'SEQUENTIAL_PREDICTABLE_COUNT')
    proxy, decay, multiplier, risk, numerical_error = (
        q(claim[key], budget) for key in ('initial_variance', 'variance_decay', 'multiplier', 'risk', 'numerical_error')
    )
    cumulative = 0
    for index in range(1, count + 1):
        cumulative = budget.fraction(cumulative + proxy)
        yield _predictable_boundary(index, cumulative, multiplier, risk, numerical_error, budget)
        if index < count:
            proxy = budget.fraction(proxy * decay)


def predictable_radius(claim, count, budget=None):
    return predictable_recomputation(claim, count, budget)['radius']


def check_predictable_bound(claim, count, bound, budget=None):
    """Bind an external exact bound to host recomputation, never to outcomes."""
    budget = budget or Budget()
    expected = predictable_radius(claim, count, budget)
    require(q(bound, budget) == expected, 'SEQUENTIAL_PREDICTABLE_BOUND')
    return True
