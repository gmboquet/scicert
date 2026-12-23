"""Exact binary32/binary64 decoding and directed rational rounding.

Only finite IEEE endpoints are admitted by default for an enclosure.  The
optional nonfinite mode is useful for describing overflow explicitly; it does
not turn an infinity or NaN into a finite numerical bound.  All rounding is
performed with integers and ``Fraction``; host floating-point arithmetic is
never used.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import re
from typing import Any

from ..core.errors import require
from .rational import format_q, rational


@dataclass(frozen=True)
class _Format:
    name: str
    precision: int
    exponent_bits: int
    fraction_bits: int
    bias: int
    hex_digits: int

    @property
    def bits(self) -> int:
        return 1 + self.exponent_bits + self.fraction_bits

    @property
    def emin(self) -> int:
        return 1 - self.bias

    @property
    def emax(self) -> int:
        return self.bias

    @property
    def subnormal_exponent(self) -> int:
        return self.emin - (self.precision - 1)

    @property
    def exponent_mask(self) -> int:
        return (1 << self.exponent_bits) - 1


_FORMATS = {
    "binary32": _Format("binary32", 24, 8, 23, 127, 8),
    "binary64": _Format("binary64", 53, 11, 52, 1023, 16),
}


@dataclass(frozen=True)
class IEEEValue:
    """One decoded IEEE datum, retaining its bits and the sign of zero."""

    format: str
    bits: int
    kind: str
    value: Fraction | None
    negative: bool

    @property
    def finite(self) -> bool:
        return self.kind == "finite"

    def hex(self) -> str:
        return f"0x{self.bits:0{_format(self.format).hex_digits}x}"


@dataclass(frozen=True)
class IEEEEnclosure:
    """The tight downward/upward IEEE enclosure of one exact rational."""

    lower: IEEEValue
    upper: IEEEValue

    @property
    def format(self) -> str:
        return self.lower.format

    def as_dict(self) -> dict[str, str]:
        return {
            "format": self.format,
            "lower": self.lower.hex(),
            "upper": self.upper.hex(),
        }


def _format(name: Any) -> _Format:
    require(type(name) is str and name in _FORMATS, "IEEE_FORMAT")
    return _FORMATS[name]


def _power_of_two(exponent: int) -> Fraction:
    if exponent >= 0:
        return Fraction(1 << exponent)
    return Fraction(1, 1 << -exponent)


def _scaled_integer(significand: int, exponent: int) -> Fraction:
    if exponent >= 0:
        return Fraction(significand << exponent)
    return Fraction(significand, 1 << -exponent)


def decode_ieee(bits: Any, *, format: str) -> IEEEValue:
    """Decode one IEEE bit pattern without converting through a host float."""
    profile = _format(format)
    require(type(bits) is int and 0 <= bits < (1 << profile.bits), "IEEE_BITS")
    negative = bool(bits >> (profile.bits - 1))
    exponent = (bits >> profile.fraction_bits) & profile.exponent_mask
    fraction = bits & ((1 << profile.fraction_bits) - 1)
    sign = -1 if negative else 1
    if exponent == profile.exponent_mask:
        if fraction == 0:
            return IEEEValue(profile.name, bits, "infinity", None, negative)
        return IEEEValue(profile.name, bits, "nan", None, negative)
    if exponent == 0:
        if fraction == 0:
            return IEEEValue(profile.name, bits, "finite", Fraction(0), negative)
        value = _scaled_integer(fraction, profile.subnormal_exponent)
    else:
        significand = (1 << (profile.precision - 1)) | fraction
        value = _scaled_integer(
            significand, exponent - profile.bias - (profile.precision - 1))
    return IEEEValue(profile.name, bits, "finite", sign * value, negative)


def _parse_bits(value: Any, profile: _Format) -> int:
    require(type(value) is str and
            re.fullmatch(rf"0x[0-9a-f]{{{profile.hex_digits}}}", value) is not None,
            "IEEE_BITS")
    return int(value[2:], 16)


def _floor_exponent(value: Fraction) -> int:
    """Return e such that 2**e <= value < 2**(e+1), exactly."""
    exponent = value.numerator.bit_length() - value.denominator.bit_length()
    while value < _power_of_two(exponent):
        exponent -= 1
    while value >= _power_of_two(exponent + 1):
        exponent += 1
    return exponent


def round_ieee(value: Any, *, format: str, direction: str) -> IEEEValue:
    """Round an exact rational toward ``down`` or ``up``, including overflow."""
    profile = _format(format)
    require(type(value) is Fraction, "IEEE_VALUE_TYPE")
    require(type(direction) is str and direction in {"down", "up"}, "IEEE_DIRECTION")
    if value == 0:
        # A Fraction has no signed zero; canonical rational zero rounds to +0.
        return decode_ieee(0, format=profile.name)

    negative = value < 0
    sign_bit = 1 << (profile.bits - 1) if negative else 0
    magnitude = abs(value)
    maximum = _scaled_integer(
        (1 << profile.precision) - 1, profile.emax - (profile.precision - 1))
    if magnitude > maximum:
        overflow = (direction == "up") != negative
        if overflow:
            bits = sign_bit | (profile.exponent_mask << profile.fraction_bits)
        else:
            bits = sign_bit | ((profile.exponent_mask - 1) << profile.fraction_bits) | (
                (1 << profile.fraction_bits) - 1)
        return decode_ieee(bits, format=profile.name)

    exponent = _floor_exponent(magnitude)
    quantum_exponent = (profile.subnormal_exponent if exponent < profile.emin else
                        exponent - (profile.precision - 1))
    scaled = magnitude / _power_of_two(quantum_exponent)
    significand = scaled.numerator // scaled.denominator
    away_from_zero = (direction == "up") != negative
    if away_from_zero and scaled.denominator != 1:
        significand += 1

    if significand == 0:
        # Directed rounding of a negative value toward +infinity can produce -0.
        return decode_ieee(sign_bit, format=profile.name)
    if significand == (1 << profile.precision):
        # Rounding up at a binade boundary carries into the next binade.
        significand >>= 1
        exponent += 1
    if significand >= (1 << (profile.precision - 1)):
        normal_exponent = max(exponent, profile.emin)
        exponent_field = normal_exponent + profile.bias
        fraction = significand - (1 << (profile.precision - 1))
    else:
        exponent_field = 0
        fraction = significand
    bits = sign_bit | (exponent_field << profile.fraction_bits) | fraction
    return decode_ieee(bits, format=profile.name)


def enclose_ieee(value: Any, *, format: str,
                 require_finite: bool = True) -> IEEEEnclosure:
    """Construct tight directed endpoints, rejecting nonfinite bounds by default."""
    enclosure = IEEEEnclosure(
        round_ieee(value, format=format, direction="down"),
        round_ieee(value, format=format, direction="up"),
    )
    if require_finite:
        require(enclosure.lower.finite and enclosure.upper.finite,
                "IEEE_FINITE_REQUIRED")
    return enclosure


def verify_ieee_enclosure(value: Any, witness: Any, *,
                          require_finite: bool = True) -> IEEEEnclosure:
    """Independently recompute and compare a canonical outward-rounded witness."""
    require(type(witness) is dict and set(witness) == {"format", "lower", "upper"},
            "IEEE_ENCLOSURE_FIELDS")
    profile = _format(witness["format"])
    lower = decode_ieee(_parse_bits(witness["lower"], profile), format=profile.name)
    upper = decode_ieee(_parse_bits(witness["upper"], profile), format=profile.name)
    if require_finite:
        require(lower.finite and upper.finite, "IEEE_FINITE_REQUIRED")
    else:
        require(lower.kind != "nan" and upper.kind != "nan", "IEEE_NAN")
    if lower.finite and upper.finite:
        require(lower.value <= upper.value, "IEEE_ENCLOSURE_ORDER")
    expected = enclose_ieee(value, format=profile.name, require_finite=require_finite)
    require(lower.bits == expected.lower.bits and upper.bits == expected.upper.bits,
            "IEEE_OUTWARD_ROUNDING")
    return IEEEEnclosure(lower, upper)


@dataclass(frozen=True)
class IEEEArithmeticWitness:
    """An exact finite-operand addition or multiplication and its enclosure."""

    format: str
    operation: str
    left: IEEEValue
    right: IEEEValue
    exact: Fraction
    enclosure: IEEEEnclosure

    @property
    def lower(self) -> IEEEValue:
        return self.enclosure.lower

    @property
    def upper(self) -> IEEEValue:
        return self.enclosure.upper

    def as_dict(self) -> dict[str, str]:
        return {
            "format": self.format,
            "operation": self.operation,
            "left": self.left.hex(),
            "right": self.right.hex(),
            "exact": format_q(self.exact),
            "lower": self.lower.hex(),
            "upper": self.upper.hex(),
        }


# Even binary64 subnormal multiplication needs only 2149 denominator bits.
# Keep parsing bounded before converting a supplied decimal integer.
_IEEE_EXACT_RESULT_MAX_BITS = 4096
_IEEE_ARITHMETIC_FIELDS = {
    "format", "operation", "left", "right", "exact", "lower", "upper",
}


def _finite_arithmetic_operand(value: IEEEValue) -> IEEEValue:
    require(value.kind != "nan", "IEEE_NAN")
    require(value.finite, "IEEE_OPERAND_FINITE")
    return value


def _exact_ieee_operation(left: IEEEValue, right: IEEEValue,
                          operation: Any) -> Fraction:
    require(type(operation) is str and operation in {"add", "multiply"},
            "IEEE_OPERATION")
    if operation == "add":
        return left.value + right.value
    return left.value * right.value


def _zero_ieee_operation_enclosure(profile: _Format, operation: str,
                                   left: IEEEValue, right: IEEEValue) -> IEEEEnclosure:
    """Apply IEEE signed-zero rules separately in each rounding direction."""
    sign_bit = 1 << (profile.bits - 1)
    if operation == "multiply":
        negative = left.negative != right.negative
        lower_negative = upper_negative = negative
    elif left.negative and right.negative:
        # Only -0 + -0 can have a zero exact result with two negative operands.
        lower_negative = upper_negative = True
    elif left.value == 0 and right.value == 0 and not (
            left.negative or right.negative):
        lower_negative = upper_negative = False
    else:
        # Opposite-sign cancellation and mixed-sign zeros are -0 downward and
        # +0 upward.  Fraction itself intentionally carries no zero sign.
        lower_negative, upper_negative = True, False
    return IEEEEnclosure(
        decode_ieee(sign_bit if lower_negative else 0, format=profile.name),
        decode_ieee(sign_bit if upper_negative else 0, format=profile.name),
    )


def _enclose_ieee_operation(profile: _Format, operation: str, left: IEEEValue,
                            right: IEEEValue, exact: Fraction,
                            require_finite: bool) -> IEEEEnclosure:
    if exact == 0:
        return _zero_ieee_operation_enclosure(profile, operation, left, right)
    return enclose_ieee(exact, format=profile.name, require_finite=require_finite)


def enclose_ieee_arithmetic(left: Any, right: Any, *, format: str,
                            operation: str,
                            require_finite: bool = True) -> IEEEArithmeticWitness:
    """Construct a canonical exact-operation and directed-rounding witness.

    Operands are integer bit patterns, never host floats.  Finite endpoints are
    required by default; ``require_finite=False`` only permits explicit infinity
    endpoints for overflow, and never admits nonfinite operands or NaN endpoints.
    """
    require(type(require_finite) is bool, "IEEE_FINITE_FLAG")
    profile = _format(format)
    require(type(operation) is str and operation in {"add", "multiply"},
            "IEEE_OPERATION")
    decoded_left = _finite_arithmetic_operand(decode_ieee(left, format=profile.name))
    decoded_right = _finite_arithmetic_operand(decode_ieee(right, format=profile.name))
    exact = _exact_ieee_operation(decoded_left, decoded_right, operation)
    enclosure = _enclose_ieee_operation(
        profile, operation, decoded_left, decoded_right, exact, require_finite)
    return IEEEArithmeticWitness(
        profile.name, operation, decoded_left, decoded_right, exact, enclosure)


def verify_ieee_arithmetic(witness: Any, *,
                           require_finite: bool = True) -> IEEEArithmeticWitness:
    """Decode and independently recompute every field of an arithmetic witness."""
    require(type(require_finite) is bool, "IEEE_FINITE_FLAG")
    require(type(witness) is dict and set(witness) == _IEEE_ARITHMETIC_FIELDS,
            "IEEE_ARITHMETIC_FIELDS")
    profile = _format(witness["format"])
    operation = witness["operation"]
    require(type(operation) is str and operation in {"add", "multiply"},
            "IEEE_OPERATION")
    left = _finite_arithmetic_operand(decode_ieee(
        _parse_bits(witness["left"], profile), format=profile.name))
    right = _finite_arithmetic_operand(decode_ieee(
        _parse_bits(witness["right"], profile), format=profile.name))
    supplied_exact = rational(
        witness["exact"], max_bits=_IEEE_EXACT_RESULT_MAX_BITS)
    exact = _exact_ieee_operation(left, right, operation)
    require(supplied_exact == exact, "IEEE_EXACT_RESULT")

    lower = decode_ieee(_parse_bits(witness["lower"], profile), format=profile.name)
    upper = decode_ieee(_parse_bits(witness["upper"], profile), format=profile.name)
    if require_finite:
        require(lower.finite and upper.finite, "IEEE_FINITE_REQUIRED")
    else:
        require(lower.kind != "nan" and upper.kind != "nan", "IEEE_NAN")
    if lower.finite and upper.finite:
        require(lower.value <= upper.value, "IEEE_ENCLOSURE_ORDER")
    expected = _enclose_ieee_operation(
        profile, operation, left, right, exact, require_finite)
    require(lower.bits == expected.lower.bits and upper.bits == expected.upper.bits,
            "IEEE_OUTWARD_ROUNDING")
    return IEEEArithmeticWitness(
        profile.name, operation, left, right, exact, IEEEEnclosure(lower, upper))
