"""Replace asymptotic accumulation receipts with instance-specific exact replay."""
from fractions import Fraction
from .mixle_discrete import exact_scalar
from ..core.budget import Budget
from ..core.codec import digest
from ..core.errors import require
from ..numerics.rational import format_q

SUM_FORMAT = 'scicert-exact-summation/0.2'
WEIGHTED_FORMAT = 'scicert-exact-weighted-summation/0.1'
_FIELDS = {'format', 'inputs', 'input_digest', 'exact_total', 'absolute_error', 'scope', 'authority'}


def _operand(value, budget):
    exact = exact_scalar(value)
    require(max(exact.numerator.bit_length(), exact.denominator.bit_length()) <= budget.limits.input_integer_bits,
            'RATIONAL_LIMIT')
    return budget.fraction(exact)


def _receipt(format_name, inputs, total, returned, scope, budget):
    error = budget.fraction(abs(total - returned))
    return {'format': format_name, 'inputs': inputs, 'input_digest': digest(inputs, budget.limits),
            'exact_total': format_q(total), 'absolute_error': format_q(error), 'scope': scope,
            'authority': 'exact-rational-replay'}


def summation_record(values, returned):
    budget = Budget()
    total = Fraction(0)
    inputs = []
    for value in values:
        exact = _operand(value, budget)
        total = budget.fraction(total + exact)
        inputs.append(format_q(exact))
    computed = _operand(returned, budget)
    data = {'values': inputs, 'returned': format_q(computed)}
    scope = 'Exact mathematical sum of stored finite values; measurement/input uncertainty is separate'
    return _receipt(SUM_FORMAT, data, total, computed, scope, budget)


def weighted_summation_record(values, weights, returned):
    """Replay the exact sum of stored values times stored weights."""
    require(type(values) in (list, tuple) and type(weights) in (list, tuple) and len(values) == len(weights),
            'WEIGHTED_SUMMATION_SHAPE')
    budget = Budget()
    total = Fraction(0)
    stored_values, stored_weights = [], []
    for value, weight in zip(values, weights, strict=True):
        x = _operand(value, budget)
        w = _operand(weight, budget)
        total = budget.fraction(total + budget.fraction(x * w))
        stored_values.append(format_q(x))
        stored_weights.append(format_q(w))
    computed = _operand(returned, budget)
    inputs = {'values': stored_values, 'weights': stored_weights, 'returned': format_q(computed)}
    scope = 'Exact weighted sum of stored finite operands and absolute difference from the supplied result'
    return _receipt(WEIGHTED_FORMAT, inputs, total, computed, scope, budget)


def check_summation(record):
    require(type(record) is dict and set(record) == _FIELDS
            and type(record['format']) is str and record['format'] in (SUM_FORMAT, WEIGHTED_FORMAT),
            'SUMMATION_WITNESS')
    require(all(type(record[field]) is str for field in ('exact_total', 'absolute_error', 'scope', 'authority')),
            'SUMMATION_WITNESS')
    data = record['inputs']
    fields = {'values', 'returned'}
    if record['format'] == WEIGHTED_FORMAT:
        fields.add('weights')
    require(type(data) is dict and set(data) == fields and type(data['values']) is list, 'SUMMATION_WITNESS')
    require(type(record['input_digest']) is str and record['input_digest'] == digest(data), 'HASH_MISMATCH')
    actual = weighted_summation_record(**data) if record['format'] == WEIGHTED_FORMAT else summation_record(**data)
    require(record == actual, 'SUMMATION_WITNESS')
    return actual
