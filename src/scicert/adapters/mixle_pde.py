"""Import held-out POD diagnostics and replay the stored matrix arithmetic."""
from fractions import Fraction
import re

from ..core.budget import Budget
from ..core.codec import decode, digest, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q, rational
from .mixle_discrete import exact_scalar

POD_SOURCE = 'scicert-mixle-pod-projection/0.1'

def heldout_surrogate_record(errors,*,basis_digest,heldout_manifest):
    values=[exact_scalar(e) for e in errors];require(values and all(e>=0 for e in values),'SURROGATE_ERROR_RANGE')
    return {'format':'scicert-heldout-surrogate/0.2','basis':basis_digest,'heldout_manifest':heldout_manifest,'maximum_observed_error':format_q(max(values)),'authority':'heldout-diagnostic','uniform_error_bound_proved':False}


def _dot(left, right, budget):
    total = Fraction(0)
    for a, b in zip(left, right, strict=True):
        total = budget.fraction(total + budget.fraction(a * b))
    return total


def replay_heldout_projection(source, *, expected_source, limits=None):
    """Recompute the exact errors of U(Uᵀv) on the declared held-out snapshots."""
    value = decode(source, limits)
    require(type(expected_source) is str and raw_digest(source) == expected_source, 'MIXLE_SOURCE_BINDING')
    require(type(value) is dict and set(value) == {'format', 'modes', 'fit_snapshot_digests', 'heldout_snapshots'}
            and value['format'] == POD_SOURCE, 'POD_SOURCE_FIELDS')
    modes, fitted, heldout = (value[key] for key in ('modes', 'fit_snapshot_digests', 'heldout_snapshots'))
    require(type(modes) is list and modes and type(modes[0]) is list and 0 < len(modes[0]) <= len(modes)
            and all(type(row) is list and len(row) == len(modes[0]) for row in modes), 'POD_BASIS_SHAPE')
    require(type(fitted) is list and fitted and all(type(item) is str and re.fullmatch(r'sha256:[0-9a-f]{64}', item)
            for item in fitted) and len(set(fitted)) == len(fitted), 'POD_FIT_MANIFEST')
    require(type(heldout) is list and heldout and all(type(snapshot) is list and len(snapshot) == len(modes)
            for snapshot in heldout), 'POD_SNAPSHOT_SHAPE')
    budget = Budget(limits)

    def parse(values):
        return [budget.fraction(rational(item, budget.limits.input_integer_bits)) for item in values]

    basis = [parse(row) for row in modes]
    columns = list(zip(*basis, strict=True))
    observed = set(fitted)
    results = []
    total_error = maximum_error = total_norm = Fraction(0)
    for snapshot in heldout:
        content = digest(snapshot, limits)
        require(content not in observed, 'POD_SNAPSHOT_REUSE')
        observed.add(content)
        field = parse(snapshot)
        coefficients = [_dot(column, field, budget) for column in columns]
        residual = [budget.fraction(entry - _dot(mode, coefficients, budget))
                    for mode, entry in zip(basis, field, strict=True)]
        squared = _dot(residual, residual, budget)
        results.append({'snapshot': content, 'error_squared': format_q(squared)})
        total_error = budget.fraction(total_error + squared)
        total_norm = budget.fraction(total_norm + _dot(field, field, budget))
        maximum_error = max(maximum_error, squared)
    relative_error = budget.fraction(total_error / total_norm) if total_norm else Fraction(0)
    return {'format': 'scicert-heldout-surrogate/0.3', 'source_sha256': expected_source,
            'basis': digest(modes, limits), 'fit_manifest': digest(fitted, limits),
            'per_snapshot': results, 'total_error_squared': format_q(total_error),
            'relative_error_squared': format_q(relative_error),
            'maximum_observed_error_squared': format_q(maximum_error),
            'authority': 'heldout-diagnostic', 'split_scope': 'declared-snapshot-roster',
            'uniform_error_bound_proved': False}
