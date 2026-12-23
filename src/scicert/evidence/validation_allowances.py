"""Bind deterministic validation allowances to a separately adopted task.

The host selects the original request bytes. Source programs cannot select a
different request by changing their threshold digest. Supporting records
describe the provenance and interpretation of each numerical allowance.
"""
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.rational import rational
from .quantitative_validation import evaluate_interval_validation, evaluate_real_validation
from .replicated_validation import REQUEST_FORMAT as REPLICATION_REQUEST, verify_replicated_validation


FORMAT = 'scicert-validation-allowance-request/1'
BASIS = 'scicert-validation-allowance-basis/1'
CHANNELS = ('measurement_uncertainty', 'structural_discrepancy', 'tolerance')
PROFILE = {'scicert-real-quantitative-validation/0.1': evaluate_real_validation,
           'scicert-interval-quantitative-validation/0.1': evaluate_interval_validation}


def _basis(identity, attachments, subject, unit, allowances):
    require(type(identity) is str, 'VALIDATION_ALLOWANCE_BASIS')
    raw = attachments.get(identity)
    require(type(raw) is bytes and raw_digest(raw) == identity, 'VALIDATION_ALLOWANCE_BASIS')
    doc = decode(raw)
    require(type(doc) is dict and set(doc) == {'format', 'subject', 'unit', 'interpretation',
            'allowances', 'support_digest'} and doc['format'] == BASIS, 'VALIDATION_ALLOWANCE_BASIS')
    require(doc['subject'] == subject and canonical(doc['unit']) == canonical(unit)
            and canonical(doc['allowances']) == canonical(allowances), 'VALIDATION_ALLOWANCE_BINDING')
    require(doc['interpretation'] == 'deterministic-absolute-bound', 'VALIDATION_ALLOWANCE_INTERPRETATION')
    support_id = doc['support_digest']
    require(type(support_id) is str, 'VALIDATION_ALLOWANCE_SUPPORT')
    support = attachments.get(support_id)
    require(type(support) is bytes and support and raw_digest(support) == support_id, 'VALIDATION_ALLOWANCE_SUPPORT')
    return support_id


def verify_adopted_validation(value, *, request, attachments, proof_backend=None, budget=None):
    """Verify point or censored data under the exact independent protocol and bounds."""
    original = value if type(value) is bytes else None
    if original is not None:
        value = decode(original, budget.limits if budget is not None else None)
    require(type(request) is bytes, 'VALIDATION_ALLOWANCE_REQUEST')
    target = decode(request)
    if type(target) is dict and target.get('format') == REPLICATION_REQUEST:
        require(proof_backend is None, 'UNSUPPORTED_LEAN_BACKEND')
        return verify_replicated_validation(value, request=request, selection=target,
                                            attachments=attachments, budget=budget)
    require(type(target) is dict and set(target) == {
        'format', 'version', 'intended_use', 'validation_profile', 'threshold', 'threshold_unit',
        'threshold_basis', 'observations'} and target['format'] == FORMAT, 'VALIDATION_ALLOWANCE_REQUEST')
    require(type(value) is dict and value.get('format') in PROFILE
            and value['format'] == target['validation_profile'], 'VALIDATION_ALLOWANCE_PROFILE')
    protocol = value.get('protocol')
    require(type(protocol) is dict and protocol.get('threshold_digest') == raw_digest(request)
            and protocol.get('version') == target['version'] and protocol.get('intended_use') == target['intended_use'],
            'VALIDATION_ALLOWANCE_PROTOCOL')
    threshold = target['threshold']
    unit = target['threshold_unit']
    require(type(unit) is list and len(unit) == 7 and all(type(x) is int for x in unit), 'VALIDATION_ALLOWANCE_UNIT')
    require(rational(threshold) >= 0 and type(value.get('discrepancy')) is dict
            and value['discrepancy'].get('threshold') == threshold, 'VALIDATION_ALLOWANCE_THRESHOLD')
    attachments = {} if attachments is None else attachments
    supports = {_basis(target['threshold_basis'], attachments, target['intended_use'], unit, {'threshold': threshold})}
    inventory = target['observations']
    observations = value.get('observations')
    require(type(inventory) is dict and inventory and type(observations) is list
            and len(inventory) == len(observations), 'VALIDATION_ALLOWANCE_INVENTORY')
    seen, cells = set(), set()
    for row in observations:
        require(type(row) is dict and type(row.get('id')) is str, 'VALIDATION_ALLOWANCE_INVENTORY')
        identifier = row['id']
        require(identifier not in seen and identifier in inventory, 'VALIDATION_ALLOWANCE_INVENTORY')
        seen.add(identifier)
        item = inventory[identifier]
        require(type(item) is dict and set(item) == {'basis', 'partition', 'measurement'}, 'VALIDATION_ALLOWANCE_INVENTORY')
        require(item['partition'] in ('calibration', 'validation', 'replication'), 'VALIDATION_ALLOWANCE_PARTITION')
        # Bind the complete measurement definition, including the source cell,
        # operator, calibration, covariance, bias groups, units and all allowances.
        require(raw_digest(canonical(row)) == item['measurement'], 'VALIDATION_ALLOWANCE_MEASUREMENT')
        require(canonical(row.get('unit')) == canonical(unit), 'VALIDATION_ALLOWANCE_UNIT')
        values = {c: row.get(c) for c in CHANNELS}
        require(all(rational(v) >= 0 for v in values.values()), 'VALIDATION_ALLOWANCE_RANGE')
        supports.add(_basis(item['basis'], attachments, identifier, unit, values))
    result = PROFILE[value['format']](value, attachments=attachments)
    for witness in result['observation_records']:
        require(witness['partition'] == inventory[witness['id']]['partition'], 'VALIDATION_ALLOWANCE_PARTITION')
        locator = witness['source_locator']
        cell = (witness['source_digest'], locator['row_key_column'], locator['row_key'], locator['column'])
        require(cell not in cells, 'VALIDATION_DUPLICATE_OBSERVATION')
        cells.add(cell)
    checked = {**result, 'adopted_request_sha256': raw_digest(request), 'allowance_support': sorted(supports),
               'allowance_interpretation': 'deterministic-absolute-bound',
               'request_adoption_chronology_authenticated': False, 'probabilistic_coverage_established': False}
    if proof_backend is None:
        return checked
    packet = canonical(value, budget.limits if budget is not None else None) if original is None else original
    return _attach_native_validation(checked, packet, request, attachments, proof_backend, budget=budget)


def _attach_native_validation(checked, packet, request, attachments, proof_backend, *, budget=None):
    """Attach the checked mathematical replay without changing the empirical verdict."""
    from ..core.adopted_validation_native import replay

    native = replay(packet, request, attachments, checked, proof_backend, budget=budget)
    kernel = native["kernel_evidence"]
    require(native["packet_sha256"] == raw_digest(packet) and
            native["request_sha256"] == checked["adopted_request_sha256"] and
            kernel.get("per_input_kernel_proof") is True and
            kernel["input_audits"].get(native["theorem"], {}).get("passed") is True,
            'VALIDATION_NATIVE_SCOPE')
    return {**checked, 'native_allowance_evidence': native, 'native_allowance_replay_established': True}
