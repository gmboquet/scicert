"""Algebra of quantity kinds identified by a catalog digest and an entry in that catalog."""
from fractions import Fraction
from dataclasses import dataclass
import re

from .ast import LanguageError


def validate(factors):
    if type(factors) is not tuple or not factors:
        raise LanguageError("QUANTITY_KIND", "expected a nonempty tuple of quantity-kind factors")
    previous = None
    for factor in factors:
        if type(factor) is not tuple or len(factor) != 3:
            raise LanguageError("QUANTITY_KIND", "each factor requires a catalog, member and signed power")
        catalog, member, power = factor
        if (type(catalog) is not str or not re.fullmatch(r"sha256:[0-9a-f]{64}", catalog)
                or type(member) is not str or not member or member.strip() != member or not member.isprintable()
                or type(power) is not int or not 0 < abs(power) <= 127):
            raise LanguageError("QUANTITY_KIND", "invalid catalog identity, member or nonzero quantity-kind power")
        key = catalog, member
        if previous is not None and previous >= key:
            raise LanguageError("QUANTITY_KIND", "quantity-kind factors must be unique and sorted by catalog and member")
        previous = key
    return factors


def single(catalog, member):
    return validate(((catalog, member, 1),))


def combine(left, right, exponent):
    """Multiply kind expressions, raising the right operand to an integer power."""
    powers = {(catalog, member): power for catalog, member, power in left}
    for catalog, member, power in right:
        key = catalog, member
        powers[key] = powers.get(key, 0) + exponent * power
    result = tuple((*key, power) for key, power in sorted(powers.items()) if power)
    return validate(result) if result else ()


def from_wire(items):
    if type(items) is not list or not all(type(item) is dict and item.keys() == {"catalog","member","power"} for item in items):
        raise LanguageError("QUANTITY_KIND", "quantity kinds require an array of catalog, member and power objects")
    return validate(tuple((item["catalog"],item["member"],item["power"]) for item in items))


def to_wire(factors):
    return [{"catalog":catalog,"member":member,"power":power} for catalog,member,power in factors]


@dataclass(frozen=True)
class KindedQuantity:
    reference_value: Fraction
    dimension: tuple
    kinds: tuple

    def __post_init__(self):
        if (type(self.reference_value) is not Fraction or type(self.dimension) is not tuple or len(self.dimension) != 7
                or any(type(axis) is not int or abs(axis) > 127 for axis in self.dimension)):
            raise LanguageError("QUANTITY_VALUE", "expected an exact magnitude and seven bounded dimension exponents")
        validate(self.kinds)
