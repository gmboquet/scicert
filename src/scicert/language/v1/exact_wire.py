"""Bounded decimal wire conversion for the full exact runtime bit budget.

Convert only nine decimal digits at a time. Python's process-wide integer
string guard remains untouched, including when the host sets it to its minimum.
"""
from fractions import Fraction
import re

from .ast import LanguageError

MAX_BITS = 16_384
MAX_DIGITS = 4_933  # ceil(MAX_BITS * log10(2))
MAX_TEXT = 2 * MAX_DIGITS + 2  # signed numerator, slash, denominator
_RATIONAL = re.compile(r'-?(?:0|[1-9][0-9]*)/[1-9][0-9]*\Z')
_BASE = 1_000_000_000


def decimal_integer(value: int) -> str:
    """Format an already bounded integer without a whole-integer conversion."""
    if type(value) is not int:
        raise LanguageError('EXACT_WIRE_VALUE', 'exact wire integers require an integer')
    if value.bit_length() > MAX_BITS:
        raise LanguageError('EXACT_WIRE_RESOURCE_LIMIT', 'exact integer exceeds the wire bit budget')
    negative = value < 0
    value = abs(value)
    chunks = []
    while value >= _BASE:
        value, remainder = divmod(value, _BASE)
        chunks.append(remainder)
    return ('-' if negative else '') + str(value) + ''.join(f'{part:09d}' for part in reversed(chunks))


def format_rational(value: Fraction) -> str:
    if type(value) is not Fraction:
        raise LanguageError('EXACT_WIRE_VALUE', 'exact wire rationals require a Fraction')
    return decimal_integer(value.numerator) + '/' + decimal_integer(value.denominator)


def _parse_integer(text: str) -> int:
    negative = text.startswith('-')
    digits = text[1:] if negative else text
    if len(digits) > MAX_DIGITS:
        raise LanguageError('INPUT_RESOURCE_LIMIT', 'input rational exceeds host bit budget')
    value = 0
    for start in range(0, len(digits), 9):
        chunk = digits[start:start + 9]
        value = value * (10 ** len(chunk)) + int(chunk)
        if value.bit_length() > MAX_BITS:
            raise LanguageError('INPUT_RESOURCE_LIMIT', 'input rational exceeds host bit budget')
    return -value if negative else value


def parse_rational(text: str) -> Fraction:
    """Parse ASCII n/d text; bound both raw parts before normalization."""
    if type(text) is not str or len(text) > MAX_TEXT or _RATIONAL.fullmatch(text) is None:
        raise LanguageError('INPUT_VALUE', 'exact numeric input requires a bounded n/d rational string')
    numerator, denominator = text.split('/')
    return Fraction(_parse_integer(numerator), _parse_integer(denominator))
