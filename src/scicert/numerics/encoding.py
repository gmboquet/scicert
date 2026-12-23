import re,struct
from ..core.errors import require
from .ieee import decode_ieee

def float64_exact(bits):
    require(type(bits) is str and re.fullmatch('[0-9a-f]{16}',bits) is not None,'FLOAT_BITS')
    decoded = decode_ieee(int(bits, 16), format="binary64")
    require(decoded.finite, 'NONFINITE_FLOAT')
    return decoded.value

def float_to_bits(value):
    require(type(value) is float,'FLOAT_VALUE_TYPE');bits=struct.pack('>d',value).hex();float64_exact(bits);return bits
