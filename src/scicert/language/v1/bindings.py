"""Closed, host-owned foreign computations for the admitted 1.0 fragment.

Only the contracts constructed in this module are admitted.  Source names and
contract identities are exact lookup keys; they are never interpreted as import
paths.  Every fixed implementation is followed by a separate exact reference
check of its result.  The checks concern computational correspondence only:
returning a ``MathematicalObject`` is not a proof, an observation verification,
or empirical/physical qualification.  Scientific evidence and producer packets
continue to use their existing constructors and independent verifiers.
"""
from __future__ import annotations

from collections.abc import Callable, Mapping
from fractions import Fraction
import math
from types import MappingProxyType
from typing import Any

from .ast import LanguageError
from .runtime import ForeignBinding
from .types import (
    INTEGER,
    RATIONAL,
    MathematicalObject,
    Type,
    array_type,
    function_type,
    matches_value,
)


REGISTRY_FORMAT = "scicert-language-foreign-bindings/1"
MAX_ELEMENTS = 65_536
MAX_EXACT_BITS = 16_384

_RATIONAL_ARRAY = array_type(RATIONAL)
_Arguments = Mapping[str, MathematicalObject]
_Implementation = Callable[[_Arguments], Any]
_Reference = Callable[[_Arguments, Any], None]


def _fail(code: str, message: str) -> None:
    raise LanguageError(code, message)


def _number(value: Any) -> Fraction:
    """Return an admitted exact number, enforcing the registry's bit budget."""
    if type(value) is int:
        value = Fraction(value)
    if type(value) is not Fraction:
        _fail("FOREIGN_EXACT_VALUE", "Foreign arithmetic requires exact rational values")
    if max(abs(value.numerator).bit_length(), value.denominator.bit_length()) > MAX_EXACT_BITS:
        _fail("FOREIGN_RESOURCE_LIMIT", "Foreign exact arithmetic exceeds its bit budget")
    return value


def _add(left: Any, right: Any) -> Fraction:
    return _number(_number(left) + _number(right))


def _subtract(left: Any, right: Any) -> Fraction:
    return _number(_number(left) - _number(right))


def _multiply(left: Any, right: Any) -> Fraction:
    return _number(_number(left) * _number(right))


def _divide(left: Any, right: Any) -> Fraction:
    denominator = _number(right)
    if denominator == 0:
        _fail("FOREIGN_DOMAIN", "Foreign exact division requires a nonzero denominator")
    return _number(_number(left) / denominator)


def _check_resource(value: Any, depth: int = 0) -> None:
    if depth > 64:
        _fail("FOREIGN_RESOURCE_LIMIT", "Foreign value nesting exceeds its budget")
    if type(value) in (Fraction, int):
        _number(value)
    elif type(value) is tuple:
        if len(value) > MAX_ELEMENTS:
            _fail("FOREIGN_RESOURCE_LIMIT", "Foreign array exceeds its element budget")
        for item in value:
            _check_resource(item, depth + 1)


def _canonical_value(value: Any) -> Any:
    if type(value) is int:
        return Fraction(value)
    if type(value) is tuple:
        return tuple(_canonical_value(item) for item in value)
    return value


def _arguments(signature: Type, arguments: _Arguments) -> _Arguments:
    if not isinstance(arguments, Mapping):
        _fail("FOREIGN_ARGUMENTS", "Foreign arguments must be a mapping of typed objects")
    parameters, _, _, names = signature.args
    if set(arguments) != set(names) or any(type(name) is not str for name in arguments):
        _fail("FOREIGN_ARGUMENTS", "Foreign argument names must exactly match the admitted signature")
    admitted = {}
    for name, expected in zip(names, parameters):
        envelope = arguments[name]
        if type(envelope) is not MathematicalObject or envelope.type != expected:
            _fail("FOREIGN_ARGUMENT_TYPE", f"Foreign argument {name} has the wrong typed envelope")
        value = envelope.value
        if not matches_value(expected, value):
            _fail("FOREIGN_ARGUMENT_TYPE", f"Foreign argument {name} differs from its declared type")
        _check_resource(value)
        value = _canonical_value(value)
        admitted[name] = MathematicalObject(expected, value)
    return MappingProxyType(admitted)


def _result(signature: Type, value: Any) -> MathematicalObject:
    expected = signature.args[1]
    if type(value) is not MathematicalObject or value.type != expected:
        _fail("FOREIGN_RESULT_TYPE", "Foreign implementation returned the wrong typed envelope")
    if not matches_value(expected, value.value):
        _fail("FOREIGN_RESULT_TYPE", "Foreign result differs from its declared exact type")
    _check_resource(value.value)
    return value


def _handler(
    name: str,
    signature: Type,
    implementation: _Implementation,
    reference: _Reference,
) -> Callable[[_Arguments], MathematicalObject]:
    """Close over two fixed host functions; neither is supplied at invocation."""
    def admitted_handler(arguments: _Arguments) -> MathematicalObject:
        try:
            checked_arguments = _arguments(signature, arguments)
            produced = implementation(checked_arguments)
            candidate = _result(
                signature,
                produced if type(produced) is MathematicalObject
                else MathematicalObject(signature.args[1], produced),
            )
            reference(checked_arguments, candidate.value)
            # A reference check cannot mutate the immutable exact result, but a
            # second envelope check keeps this boundary fail-closed by construction.
            return _result(signature, candidate)
        except LanguageError:
            raise
        except Exception as error:
            raise LanguageError(
                "FOREIGN_EXECUTION_FAILED",
                f"Admitted binding {name} failed closed: {type(error).__name__}",
            ) from error

    return admitted_handler


def _values(arguments: _Arguments, name: str) -> tuple[Fraction, ...]:
    value = arguments[name].value
    if type(value) is not tuple:
        _fail("FOREIGN_ARGUMENT_TYPE", f"{name} must be a one-dimensional exact array")
    return value


def _scalar(arguments: _Arguments, name: str) -> Fraction:
    return _number(arguments[name].value)


def _integer(arguments: _Arguments, name: str) -> int:
    value = _scalar(arguments, name)
    if value.denominator != 1:
        _fail("FOREIGN_ARGUMENT_TYPE", f"{name} must be an exact integer")
    return value.numerator


def _sequential_sum(values: tuple[Fraction, ...]) -> Fraction:
    total = Fraction(0)
    for value in values:
        total = _add(total, value)
    return total


def _pairwise_sum(values: tuple[Fraction, ...]) -> Fraction:
    """Independent accumulation used by statistical reference checks."""
    level = list(values)
    if not level:
        return Fraction(0)
    while len(level) > 1:
        following = []
        for index in range(0, len(level) - 1, 2):
            following.append(_add(level[index], level[index + 1]))
        if len(level) % 2:
            following.append(level[-1])
        level = following
    return level[0]


def _nonempty(arguments: _Arguments, name: str) -> tuple[Fraction, ...]:
    values = _values(arguments, name)
    if not values:
        _fail("EMPTY_REDUCTION", f"{name} must be nonempty")
    return values


def _same_length(left: tuple[Fraction, ...], right: tuple[Fraction, ...]) -> None:
    if len(left) != len(right):
        _fail("ARRAY_SHAPE", "Paired foreign arrays must have equal lengths")


def _mean(arguments: _Arguments) -> Fraction:
    values = _nonempty(arguments, "values")
    return _divide(_sequential_sum(values), Fraction(len(values)))


def _check_mean(arguments: _Arguments, produced: Any) -> None:
    values = _nonempty(arguments, "values")
    expected = _divide(_pairwise_sum(values), Fraction(len(values)))
    if produced != expected:
        _fail("FOREIGN_RESULT_MISMATCH", "Mean differs from independent exact accumulation")


def _variance(arguments: _Arguments) -> Fraction:
    values = _nonempty(arguments, "values")
    center = _divide(_sequential_sum(values), Fraction(len(values)))
    squared = tuple(_multiply(_subtract(value, center), _subtract(value, center)) for value in values)
    return _divide(_sequential_sum(squared), Fraction(len(values)))


def _check_variance(arguments: _Arguments, produced: Any) -> None:
    values = _nonempty(arguments, "values")
    # E[X^2] - E[X]^2 is an independent exact identity for population variance.
    center = _divide(_pairwise_sum(values), Fraction(len(values)))
    second = _divide(_pairwise_sum(tuple(_multiply(value, value) for value in values)), Fraction(len(values)))
    expected = _subtract(second, _multiply(center, center))
    if produced != expected or produced < 0:
        _fail("FOREIGN_RESULT_MISMATCH", "Population variance failed its independent exact identity")


def _covariance(arguments: _Arguments) -> Fraction:
    left, right = _nonempty(arguments, "left"), _nonempty(arguments, "right")
    _same_length(left, right)
    left_center = _divide(_sequential_sum(left), Fraction(len(left)))
    right_center = _divide(_sequential_sum(right), Fraction(len(right)))
    products = tuple(
        _multiply(_subtract(x, left_center), _subtract(y, right_center))
        for x, y in zip(left, right)
    )
    return _divide(_sequential_sum(products), Fraction(len(left)))


def _check_covariance(arguments: _Arguments, produced: Any) -> None:
    left, right = _nonempty(arguments, "left"), _nonempty(arguments, "right")
    _same_length(left, right)
    count = Fraction(len(left))
    left_center = _divide(_pairwise_sum(left), count)
    right_center = _divide(_pairwise_sum(right), count)
    cross = _divide(_pairwise_sum(tuple(_multiply(x, y) for x, y in zip(left, right))), count)
    expected = _subtract(cross, _multiply(left_center, right_center))
    if produced != expected:
        _fail("FOREIGN_RESULT_MISMATCH", "Population covariance failed its independent exact identity")


def _affine(arguments: _Arguments) -> tuple[Fraction, ...]:
    values = _values(arguments, "values")
    scale, offset = _scalar(arguments, "scale"), _scalar(arguments, "offset")
    return tuple(_add(_multiply(scale, value), offset) for value in values)


def _check_affine(arguments: _Arguments, produced: Any) -> None:
    values = _values(arguments, "values")
    scale, offset = _scalar(arguments, "scale"), _scalar(arguments, "offset")
    if type(produced) is not tuple or len(produced) != len(values):
        _fail("FOREIGN_RESULT_MISMATCH", "Affine observation result has the wrong length")
    for source, transformed in zip(values, produced):
        if _subtract(transformed, offset) != _multiply(scale, source):
            _fail("FOREIGN_RESULT_MISMATCH", "Affine observation result failed its exact pointwise check")


def _residuals(arguments: _Arguments) -> tuple[Fraction, ...]:
    observed, predicted = _values(arguments, "observed"), _values(arguments, "predicted")
    _same_length(observed, predicted)
    return tuple(_subtract(actual, estimate) for actual, estimate in zip(observed, predicted))


def _check_residuals(arguments: _Arguments, produced: Any) -> None:
    observed, predicted = _values(arguments, "observed"), _values(arguments, "predicted")
    _same_length(observed, predicted)
    if type(produced) is not tuple or len(produced) != len(observed):
        _fail("FOREIGN_RESULT_MISMATCH", "Observation residuals have the wrong length")
    for actual, estimate, residual in zip(observed, predicted, produced):
        if _add(residual, estimate) != actual:
            _fail("FOREIGN_RESULT_MISMATCH", "Observation residual failed its exact reconstruction check")


def _gcd(arguments: _Arguments) -> Fraction:
    return Fraction(math.gcd(_integer(arguments, "left"), _integer(arguments, "right")))


def _check_gcd(arguments: _Arguments, produced: Any) -> None:
    left, right = abs(_integer(arguments, "left")), abs(_integer(arguments, "right"))
    # A separate Euclidean loop avoids treating math.gcd's return value as its
    # own validator.  The bit bound also bounds this loop for admitted inputs.
    iterations = 0
    while right:
        if iterations >= MAX_ELEMENTS:
            _fail("FOREIGN_RESOURCE_LIMIT", "Euclidean reference iteration budget exhausted")
        left, right = right, left % right
        iterations += 1
    if produced != Fraction(left) or produced < 0:
        _fail("FOREIGN_RESULT_MISMATCH", "GCD differs from the independent Euclidean result")


def _isqrt(arguments: _Arguments) -> Fraction:
    value = _integer(arguments, "value")
    if value < 0:
        _fail("FOREIGN_DOMAIN", "Integer square root requires a nonnegative input")
    return Fraction(math.isqrt(value))


def _check_isqrt(arguments: _Arguments, produced: Any) -> None:
    value = _integer(arguments, "value")
    if value < 0 or type(produced) is not Fraction or produced.denominator != 1 or produced < 0:
        _fail("FOREIGN_RESULT_MISMATCH", "Integer square root result is outside its domain")
    root = produced.numerator
    # Validate the defining inequalities rather than recomputing with isqrt.
    if not (root * root <= value < (root + 1) * (root + 1)):
        _fail("FOREIGN_RESULT_MISMATCH", "Integer square root failed its defining inequalities")


def _contract(
    name: str,
    parameters: tuple[tuple[str, Type], ...],
    result: Type,
    implementation: _Implementation,
    reference: _Reference,
) -> ForeignBinding:
    signature = function_type(
        tuple(parameter_type for _, parameter_type in parameters),
        result,
        ("pure",),
        tuple(parameter_name for parameter_name, _ in parameters),
    )
    return ForeignBinding(
        name,
        signature,
        _handler(name, signature, implementation, reference),
        f"scicert.language.v1/{name}/1",
    )


_CONTRACTS = (
    _contract("science.math.gcd", (("left", INTEGER), ("right", INTEGER)), INTEGER, _gcd, _check_gcd),
    _contract("science.math.isqrt", (("value", INTEGER),), INTEGER, _isqrt, _check_isqrt),
    _contract("science.stats.mean", (("values", _RATIONAL_ARRAY),), RATIONAL, _mean, _check_mean),
    _contract(
        "science.stats.population_variance", (("values", _RATIONAL_ARRAY),), RATIONAL,
        _variance, _check_variance,
    ),
    _contract(
        "science.stats.population_covariance",
        (("left", _RATIONAL_ARRAY), ("right", _RATIONAL_ARRAY)), RATIONAL,
        _covariance, _check_covariance,
    ),
    _contract(
        "science.observation.affine_transform",
        (("values", _RATIONAL_ARRAY), ("scale", RATIONAL), ("offset", RATIONAL)),
        _RATIONAL_ARRAY, _affine, _check_affine,
    ),
    _contract(
        "science.observation.residuals",
        (("observed", _RATIONAL_ARRAY), ("predicted", _RATIONAL_ARRAY)),
        _RATIONAL_ARRAY, _residuals, _check_residuals,
    ),
)

# The mapping and every value in it are immutable.  There is deliberately no
# registration, dotted-name resolution, callable selection, or verdict argument.
BINDINGS: Mapping[str, ForeignBinding] = MappingProxyType({binding.name: binding for binding in _CONTRACTS})
CONTRACT_NAMES: tuple[str, ...] = tuple(BINDINGS)
CONTRACT_COUNT = len(CONTRACT_NAMES)


def get_binding(name: str, *, contract_identity: str | None = None) -> ForeignBinding:
    """Resolve one exact admitted source name and optional expected identity."""
    if type(name) is not str or name not in BINDINGS:
        _fail("UNKNOWN_FOREIGN_BINDING", f"No host-owned binding is admitted for {name!r}")
    binding = BINDINGS[name]
    if contract_identity is not None and (
        type(contract_identity) is not str or contract_identity != binding.identity
    ):
        _fail("FOREIGN_CONTRACT_IDENTITY", "Source contract identity differs from the admitted binding")
    return binding


def invoke(
    name: str,
    arguments: _Arguments,
    *,
    contract_identity: str | None = None,
) -> MathematicalObject:
    """Invoke only a fixed admitted handler after exact name/identity checks.

    This is a typed execution convenience for hosts and tests.  It returns no
    verdict and performs no evidence construction or scientific qualification.
    """
    return get_binding(name, contract_identity=contract_identity).handler(arguments)


__all__ = [
    "BINDINGS",
    "CONTRACT_COUNT",
    "CONTRACT_NAMES",
    "MAX_ELEMENTS",
    "MAX_EXACT_BITS",
    "REGISTRY_FORMAT",
    "get_binding",
    "invoke",
]
