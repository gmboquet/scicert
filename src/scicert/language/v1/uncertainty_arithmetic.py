"""Exact range of a bounded affine expression with shared error factors.

Each factor is one unknown value in [-1, 1] throughout the expression.
Distinct factors may vary freely together. This is a worst-case set bound
with no statistical independence assumption. Only the caller can establish
the completeness of the cause list and the identities of shared factors.
"""
from fractions import Fraction

from .ast import LanguageError
from .exact_wire import format_rational as wire
from .runtime import Quantity


MAX_TERMS = 256
MAX_BITS = 4096
MAX_LABEL = 512
_FIELDS = {"name", "cause", "factor", "effect", "dimension"}
_ZERO = Fraction(0)


def _bounded(value):
    if type(value) is not Fraction:
        raise LanguageError("UNCERTAINTY_VALUE", "Use exact rational SI values for the center and signed effects")
    if max(value.numerator.bit_length(), value.denominator.bit_length()) > MAX_BITS:
        raise LanguageError("UNCERTAINTY_LIMIT", "Rational error arithmetic exceeds the bit limit")
    return value


def _quantity(value, dimension):
    value = _bounded(value)
    try:
        return Quantity(value, dimension)
    except ValueError as error:
        raise LanguageError("UNCERTAINTY_DIMENSION", str(error)) from None


def _label(value):
    if (type(value) is not str or not 0 < len(value) <= MAX_LABEL
            or not value.isprintable() or value != value.strip()):
        raise LanguageError("UNCERTAINTY_LABEL", "Give each term, cause and factor a bounded nonempty label")
    return value


def _terms(contributions, dimension):
    if type(contributions) is not list:
        raise LanguageError("UNCERTAINTY_TERMS", "Supply a list of error contributions")
    if len(contributions) > MAX_TERMS:
        raise LanguageError("UNCERTAINTY_LIMIT", "Use at most 256 contributions per expression")
    terms = {}
    for item in contributions:
        if type(item) is not dict or item.keys() != _FIELDS:
            raise LanguageError("UNCERTAINTY_TERMS", "Supply each term's name, cause, factor, effect and dimension")
        name = _label(item["name"])
        if name in terms:
            raise LanguageError("UNCERTAINTY_DUPLICATE", f"Repeated error term {name}")
        cause, factor, effect = _label(item["cause"]), _label(item["factor"]), item["effect"]
        # Validate even unidentified and zero effects. Neither can hide a
        # dimension mismatch. None remains distinct from a proven zero.
        quantity = _quantity(_ZERO if effect is None else effect, item["dimension"])
        if quantity.dimension != dimension:
            raise LanguageError("UNCERTAINTY_DIMENSION",
                                f"{name} has dimension {quantity.dimension}, expected {dimension}")
        terms[name] = (cause, factor, effect)
    return sorted(terms.items())


def _reduce(terms):
    # Take absolute values only after summing every signed coefficient of
    # the same factor. Preserve an exact zero as evidence of cancellation.
    unknown, incomplete, signed = [], set(), {}
    for name, (_, factor, effect) in terms:
        if effect is None:
            unknown.append(name)
            incomplete.add(factor)
        else:
            signed[factor] = _bounded(signed.get(factor, _ZERO) + effect)
    effects, radius = {}, _ZERO
    for factor, value in sorted(signed.items()):
        if factor not in incomplete:
            effects[factor] = wire(value)
            radius = _bounded(radius + abs(value))
    return {"effects_si": effects, "radius_si": None if unknown else wire(radius),
            "unidentified": unknown, "unidentified_factors": sorted(incomplete)}, None if unknown else radius


def enclose(center, contributions, dimension):
    """Reduce the full expression and each cause separately in canonical order.

    A constant expression has no contributions. Supply an explicit None
    for each unidentified effect. Per-cause envelopes are diagnostic only.
    Adding their radii would discard cancellations across causes.
    """
    base = _quantity(center, dimension)
    terms = _terms(contributions, base.dimension)
    total, radius = _reduce(terms)
    bounds = None if radius is None else [wire(_bounded(base.value - radius)), wire(_bounded(base.value + radius))]
    groups, rows = {}, []
    for name, data in terms:
        cause, factor, effect = data
        groups.setdefault(cause, []).append((name, data))
        rows.append({"name": name, "cause": cause, "factor": factor,
                     "effect_si": None if effect is None else wire(effect), "dimension": list(base.dimension)})
    by_cause = {}
    for cause, members in sorted(groups.items()):
        summary, _ = _reduce(members)
        by_cause[cause] = {**summary, "terms": [name for name, _ in members]}
    return {"center_si": wire(base.value), "dimension": list(base.dimension), "bounds_si": bounds,
            **total, "terms": rows, "by_cause": by_cause}
