"""Exact completed-prefix accounting for independently witnessed resource counters."""

from dataclasses import dataclass

from ..core.budget import Budget
from ..core.errors import require


@dataclass(frozen=True)
class BudgetBoundary:
    index: int
    counter: int
    increment: int
    cumulative: int


@dataclass(frozen=True)
class CumulativeBudgetPrefix:
    status: str
    boundaries: tuple[BudgetBoundary, ...]
    selected_index: int | None
    first_missing_index: int | None
    first_over_cap_index: int | None


def _counter(value, work):
    require(type(value) is int and value >= 0 and value.bit_length() <= work.limits.input_integer_bits,
            "CUMULATIVE_BUDGET_COUNTER")
    return value


def cumulative_budget_prefix(cap, initial, readings, *, budget=None):
    """Return the affordable completed prefix under a prespecified exact cap.

    The initial reading precedes the first completed unit. Supply readings in
    the complete adopted boundary order, using None for an unavailable meter.
    Differences and selection stop at the first unavailable boundary. Known
    readings, including later ones, must still be monotonically ordered.
    The caller binds counter identity, nonoverlapping scope and credentials.
    """
    work = budget or Budget()
    cap, initial = _counter(cap, work), _counter(initial, work)
    require(type(readings) in (list, tuple) and len(readings) <= work.limits.objects,
            "CUMULATIVE_BUDGET_ROSTER")
    previous = initial
    complete = []
    first_missing = first_over = selected = None
    for index, row in enumerate(readings):
        work.tick()
        if row is None:
            if first_missing is None:
                first_missing = index
            continue
        value = _counter(row, work)
        require(value >= previous, "CUMULATIVE_BUDGET_COUNTER_DECREASE")
        if first_missing is None:
            cumulative = work.fraction(value - initial)
            complete.append(BudgetBoundary(index, value, work.fraction(value - previous), cumulative))
            if cumulative <= cap:
                selected = index
            elif first_over is None:
                first_over = index
        previous = value
    status = "OPEN_MISSING_BOUNDARY" if first_missing is not None else (
        "BUDGET_EXHAUSTED" if first_over is not None else "COMPLETE")
    return CumulativeBudgetPrefix(status, tuple(complete), selected, first_missing, first_over)
