"""Bounded JSON and canonical content identities. No scientific claims are inferred."""
import hashlib,json
from .budget import Limits
from .errors import require,VerificationError
DOMAIN=b'scicert-core/0.2\0'
def _integer(token):
    require(token!='-0','NONCANONICAL_INTEGER')
    require(len(token)<=20,'INTEGER_LIMIT')
    n=int(token);require(-(2**63)<=n<2**63,'INTEGER_LIMIT');return n
def _float(_):raise VerificationError('FLOAT_TOKEN','Use canonical rational strings for mathematical values')
def _pairs(pairs):
    result={}
    for k,v in pairs:
        require(k not in result,'DUPLICATE_KEY',k[:128]);result[k]=v
    return result
def _validate_and_measure(value, limits, *, measure_bytes=False, report_text=False):
    # Reproduce the existing right-to-left validation order without
    # allocating a separate work item for every child of a wide container.
    end = object()
    pending = [(iter((value,)), 0)]
    nodes = encoded_bytes = 0
    while pending:
        items, depth = pending[-1]
        item = next(items, end)
        if item is end:
            pending.pop()
            continue
        nodes += 1
        require(nodes <= limits.nodes and depth <= limits.depth, 'RESOURCE_LIMIT')
        if item is None:
            encoded_bytes += 4
        elif type(item) is bool:
            encoded_bytes += 4 if item else 5
        elif type(item) is int:
            require(-(2**63) <= item < 2**63, 'INTEGER_LIMIT')
            if measure_bytes:
                encoded_bytes += len(str(item))
        elif type(item) is float:
            _float(item)
        elif type(item) is str:
            require(len(item) <= limits.string_chars, 'STRING_LIMIT')
            if report_text and not measure_bytes:
                # Proof logs can contain mathematical symbols and line breaks.
                # Escaped unpaired surrogates have no UTF-8 representation.
                try:
                    item.encode("utf-8", errors="strict")
                except UnicodeError as error:
                    raise VerificationError("UTF8_ERROR") from error
            else:
                require(item.isascii() and item.isprintable(), 'NONASCII_SEMANTIC_STRING')
            if measure_bytes:
                encoded_bytes += 2 + len(item) + item.count('"') + item.count('\\')
        elif type(item) is list:
            encoded_bytes += 2 + max(0, len(item) - 1)
            pending.append((reversed(item), depth + 1))
        elif type(item) is dict:
            require(all(type(key) is str for key in item), 'KEY_TYPE')
            encoded_bytes += 2 + len(item) + max(0, len(item) - 1)
            pending.append((reversed(item.values()), depth + 1))
            pending.append((reversed(item), depth + 1))
        else:
            raise VerificationError('VALUE_TYPE', f'Unsupported Python value type: {type(item).__name__}')
    return encoded_bytes


def validate_value(value, limits=None):
    _validate_and_measure(value, limits or Limits())
    return value

def _parse_document(raw, limits):
    limits=limits or Limits();require(type(raw) is bytes,'BYTE_INPUT_REQUIRED')
    require(len(raw)<=limits.bytes,'BYTE_LIMIT')
    try:source=raw.decode('utf-8',errors='strict')
    except UnicodeError as e:raise VerificationError('UTF8_ERROR') from e
    require(not source.startswith('\ufeff'),'BOM_FORBIDDEN')
    depth=0;quoted=False;escaped=False
    for ch in source:
        if quoted:
            if escaped:escaped=False
            elif ch=='\\':escaped=True
            elif ch=='"':quoted=False
        elif ch=='"':quoted=True
        elif ch in '[{':depth+=1;require(depth<=limits.depth,'DEPTH_LIMIT')
        elif ch in ']}':depth-=1
    try:value=json.loads(source,object_pairs_hook=_pairs,parse_int=_integer,parse_float=_float,parse_constant=_float)
    except VerificationError:raise
    except (ValueError,RecursionError) as e:raise VerificationError('JSON_SYNTAX') from e
    return value


def decode(raw, limits=None):
    return validate_value(_parse_document(raw, limits), limits)


def decode_proof_report(raw, limits=None):
    """Read a pinned external report without normalizing its diagnostic text.

    Retain the original bytes for raw_digest. Semantic claims, requests and
    bundle identities must still go through decode and canonical.
    """
    limits = limits or Limits()
    report = _parse_document(raw, limits)
    require(isinstance(report, dict), "PROOF_REPORT_OBJECT")
    _validate_and_measure(report, limits, report_text=True)
    return report


def canonical(value, limits=None):
    limits = limits or Limits()
    require(_validate_and_measure(value, limits, measure_bytes=True) <= limits.bytes, 'BYTE_LIMIT')
    raw = json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=True, allow_nan=False).encode('ascii')
    require(len(raw) <= limits.bytes, 'BYTE_LIMIT')
    return raw

def digest(value,limits=None):return 'sha256:'+hashlib.sha256(DOMAIN+canonical(value,limits)).hexdigest()
def raw_digest(raw):return 'sha256:'+hashlib.sha256(raw).hexdigest()
def read_limited(stream,limits=None):
    limits=limits or Limits();return decode(stream.read(limits.bytes+1),limits)
def ingress(value,limits=None):
    """Python objects take exactly the same validation route as file bytes."""
    return decode(value if type(value) is bytes else canonical(value,limits),limits)
