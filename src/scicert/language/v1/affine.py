"""Exact coordinates in named affine lines shared by the source checker and interpreter."""
from dataclasses import dataclass
from fractions import Fraction

from scicert.core import measures
from scicert.core.errors import VerificationError

from .ast import LanguageError
from .types import Type, quantity_type, unit_info


def point_chart(symbol):
    """Return SI axes, scale and offset for a named coordinate chart."""
    if type(symbol) is not str:
        raise LanguageError("UNIT_SYNTAX", "a coordinate chart requires a unit string")
    if symbol in ("degC", "degF"):
        axes, _ = unit_info("K")
        if symbol == "degC":
            return axes, Fraction(1), Fraction(5463, 20)
        return axes, Fraction(5, 9), Fraction(45967, 180)
    axes, scale = unit_info(symbol)
    return axes, scale, Fraction(0)


def point_type(dimension, origin):
    try:
        _, axes, origin = measures.measure_type({"kind":"point", "dimension":list(dimension), "origin":origin})
    except (VerificationError, TypeError) as error:
        raise LanguageError("AFFINE_POINT_TYPE", "a point requires seven SI axes and a named origin digest") from error
    return Type("AffinePoint", (axes, origin))


def _measure(typ):
    if typ.name == "AffinePoint":
        return {"kind":"point", "dimension":list(typ.args[0]), "origin":typ.args[1]}
    if typ.name == "Quantity" and len(typ.args) == 1:
        return {"kind":"difference", "dimension":list(typ.args[0])}
    raise LanguageError("AFFINE_POINT_OPERATION", "translate points with a dimensioned difference")


def arithmetic_type(operator, left, right):
    try:
        result = measures.infer({"+":"add", "-":"sub"}[operator], _measure(left), _measure(right))
    except VerificationError as error:
        raise LanguageError(error.code, "the operation requires compatible dimensions and origins") from error
    if result["kind"] == "difference":
        return quantity_type(result["dimension"])
    return point_type(result["dimension"], result["origin"])


@dataclass(frozen=True)
class AffinePoint:
    reference_value: Fraction
    dimension: tuple
    origin: str

    def __post_init__(self):
        if type(self.reference_value) is not Fraction or type(self.dimension) is not tuple:
            raise LanguageError("AFFINE_POINT_TYPE", "a point requires an exact coordinate and immutable axes")
        point_type(self.dimension, self.origin)

    @classmethod
    def from_coordinate(cls, number, unit, origin):
        axes, scale, offset = point_chart(unit)
        return cls(number * scale + offset, axes, origin)

    def coordinate(self, unit):
        axes, scale, offset = point_chart(unit)
        if axes != self.dimension:
            raise LanguageError("MEASURE_DIMENSION", "the requested coordinate chart has different dimensions")
        return (self.reference_value - offset) / scale
