"""Data-only boundary from Mixle candidates to the common exact representation.

A live operator.apply callback or a shape summary cannot bind an operator.
"""
from fractions import Fraction
from ..numerics.csr import CSR
from ..numerics.encoding import float_to_bits,float64_exact
from ..numerics.rational import rational,format_q
from ..core.codec import decode, raw_digest
from ..core.errors import require,VerificationError

_REVIEWED_SOURCE_REVISION = '8168dcb2f21d792d09308a414a813d0c94943c5a'
_EXPORT_FIELDS = {'format', 'producer_revision', 'operator', 'rhs', 'candidate',
                  'unit', 'frame', 'domain', 'receipt_sha256'}

def exact_scalar(value):
    if type(value) is str:return rational(value)
    if type(value) is int:return Fraction(value)
    if type(value) is float:return float64_exact(float_to_bits(value))
    raise VerificationError('ADAPTER_VALUE_TYPE','Use integers, rational strings or finite IEEE floats')

def import_dense_system(builder,matrix,rhs,candidate,*,unit=None,frame='mixle.coordinates',
                        domain='mixle.linear-state',producer_receipt=None):
    """Project dense producer data to the same canonical operator as explicit CSR."""
    require(type(matrix) is list and bool(matrix) and all(type(row) is list for row in matrix),'RAW_OPERATOR_REQUIRED')
    n=len(matrix);require(all(len(row)==n for row in matrix),'SHAPE')
    rows=[0];columns=[];values=[]
    for row in matrix:
        for j,value in enumerate(row):
            q=exact_scalar(value)
            if q:columns.append(j);values.append(format_q(q))
        rows.append(len(columns))
    operator = {'kind': 'csr/v1', 'n': n, 'rows': rows, 'columns': columns, 'values': values}
    return import_csr_system(builder, operator, rhs, candidate, unit=unit, frame=frame, domain=domain,
                             producer_receipt=producer_receipt)


def import_csr_system(builder, operator, rhs, candidate, *, unit=None, frame='mixle.coordinates',
                      domain='mixle.linear-state', producer_receipt=None):
    """Bind an explicit sparse operator and retain an optional raw producer receipt."""
    require(type(operator) is dict and all(type(key) is str for key in operator)
            and set(operator) == {'kind', 'n', 'rows', 'columns', 'values'}
            and type(operator['kind']) is str and operator['kind'] == 'csr/v1', 'RAW_OPERATOR_REQUIRED')
    n = operator['n']
    require(type(n) is int and n > 0 and type(rhs) in (list, tuple) and type(candidate) in (list, tuple)
            and len(rhs) == n and len(candidate) == n, 'SHAPE')
    require(type(operator['values']) is list, 'CSR_LENGTH')
    values = [value if type(value) is str else format_q(exact_scalar(value)) for value in operator['values']]
    matrix = CSR(n, operator['rows'], operator['columns'], values)
    right_hand_side = [format_q(exact_scalar(value)) for value in rhs]
    approximation = [format_q(exact_scalar(value)) for value in candidate]
    unit = [0] * 7 if unit is None else unit
    require(type(unit) is list and len(unit) == 7 and all(type(exponent) is int for exponent in unit), 'UNIT_TYPE')
    require(type(frame) is str and bool(frame) and type(domain) is str and bool(domain), 'SPACE_IDENTITY')
    require(producer_receipt is None or type(producer_receipt) is bytes, 'BYTE_INPUT_REQUIRED')

    space = builder.put('space', dimension=n, unit=unit, frame_id=frame, domain_id=domain, norm='euclidean/v1')
    operator_ref = builder.put('matrix', space=space, rows=matrix.rows, columns=matrix.columns,
                               values=values, encoding='csr-rational/v1')
    result = {
        'operator': operator_ref,
        'rhs': builder.put('vector', space=space, values=right_hand_side),
        'candidate': builder.put('vector', space=space, values=approximation),
        'legacy_authority': 'producer-only',
        'raw_operator_bound': True,
        'operator_digest': operator_ref['digest'],
    }
    if producer_receipt is not None:
        result['legacy_receipt'] = builder.attachment(producer_receipt)
    return result


def import_captured_csr_system(builder, export_raw, *, selected_export_digest, producer_receipt=None):
    """Import an adopted SciCert capture of a Mixle CSR candidate and optional receipt."""
    export = decode(export_raw)
    require(raw_digest(export_raw) == selected_export_digest, 'MIXLE_EXPORT_DIGEST')
    require(type(export) is dict and set(export) == _EXPORT_FIELDS and
            export['format'] == 'scicert-mixle-discrete-capture/1', 'MIXLE_EXPORT_FORMAT')
    require(export['producer_revision'] == _REVIEWED_SOURCE_REVISION, 'MIXLE_PRODUCER_REVISION')
    require(producer_receipt is None or type(producer_receipt) is bytes, 'BYTE_INPUT_REQUIRED')
    receipt_digest = None if producer_receipt is None else raw_digest(producer_receipt)
    require(export['receipt_sha256'] == receipt_digest, 'MIXLE_RECEIPT_DIGEST')

    result = import_csr_system(builder, export['operator'], export['rhs'], export['candidate'],
                               unit=export['unit'], frame=export['frame'], domain=export['domain'],
                               producer_receipt=producer_receipt)
    result['legacy_export'] = builder.attachment(export_raw, media_type='application/json')
    return result
