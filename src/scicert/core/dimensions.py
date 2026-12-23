"""Common exact rational SI exponent vectors for scientific profiles."""
from .budget import Budget
from .errors import require
from .types import unit_type
from ..numerics.rational import format_q, rational


def exponents(value, budget):
    require(type(value) is list and len(value) == 7, 'SCIENTIFIC_DIMENSION_ARITY')
    result = []
    for entry in value:
        budget.tick()
        result.append(budget.fraction(rational(entry, min(budget.limits.input_integer_bits, 256))))
    return tuple(result)


def rational_exponents(value, budget=None):
    """Return the canonical seven-axis rational dimension used by all profiles."""
    budget = budget or Budget()
    normalized = [f"{entry}/1" if type(entry) is int else entry for entry in value] if type(value) is list else value
    return exponents(normalized, budget)


def integer_wire_exponents(value, budget=None):
    """Lift the historical bounded integer wire without changing its meaning.

    Keeping this adapter here prevents general declarations from growing a second
    dimension implementation.  The return value is rational even though the
    source wire is integral; fractional dimensions remain available through
    ``rational_exponents``.
    """
    budget = budget or Budget()
    unit_type(value)
    return rational_exponents(value, budget)


def display_exponents(value, budget=None):
    """Stable external representation of a canonical rational dimension."""
    return [format_q(entry) for entry in rational_exponents(value, budget)]
