"""Exact uniform subdivision on an integer microsecond clock."""

from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require


def partition_microseconds(
    start: int, end: int, parts: int, *, budget: Budget | None = None
) -> tuple[tuple[int, ...], tuple[Fraction, ...]]:
    """Return ordered boundary microseconds and exact child duration shares.

    The parent interval must be positive and contain an integer number of
    microseconds per child. Epoch-relative boundaries may be negative. Each
    share is the child duration divided by the parent duration. These shares
    split an integrated input under a uniform-rate or proportional-allocation
    assumption. A time-varying rate requires its own integral on every child.
    """
    work = budget if budget is not None else Budget()
    require(type(start) is int and type(end) is int and type(parts) is int,
            "UNIFORM_SUBSTEPS_ARGUMENT", "Expected integer boundaries and child count")
    require(all(value.bit_length() <= work.limits.input_integer_bits for value in (start, end, parts)),
            "INTEGER_LIMIT", "Uniform subdivision arguments exceed the integer input limit")
    require(start < end, "UNIFORM_SUBSTEPS_INTERVAL", "Expected a positive parent interval")
    require(parts > 0, "UNIFORM_SUBSTEPS_PARTS", "Expected a positive child count")
    require(parts + 1 <= work.limits.objects,
            "RESOURCE_LIMIT", "Uniform subdivision exceeds the boundary count limit")

    elapsed = work.fraction(end - start)
    step, remainder = divmod(elapsed, parts)
    require(remainder == 0, "UNIFORM_SUBSTEPS_FRACTIONAL_CLOCK",
            "Uniform subdivision requires a whole number of microseconds per child")

    share = work.fraction(Fraction(1, parts))
    boundaries = tuple(work.fraction(start + index * step) for index in range(parts + 1))
    return boundaries, (share,) * parts
