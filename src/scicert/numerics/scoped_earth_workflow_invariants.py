"""Exact host checks for bounded Earth-workflow arithmetic witnesses.

The checks cover only the supplied rational calculations. Source provenance,
floating-point execution and field validity require separate evidence.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Any

from ..core.budget import Budget
from ..core.errors import require
from .rational import format_q, rational


def _q(value: Any, budget: Budget) -> Fraction:
    return budget.fraction(rational(value, budget.limits.input_integer_bits))


def _totals(groups: list[tuple[Fraction, Fraction]], budget: Budget) -> tuple[Fraction, Fraction]:
    """Check each product and running total before any later cancellation."""
    total_count = weighted_total = Fraction()
    for value, count in groups:
        total_count = budget.fraction(total_count + count)
        contribution = budget.fraction(value * count)
        weighted_total = budget.fraction(weighted_total + contribution)
    return total_count, weighted_total


def verify_periodic_two_cell_balance(request: Any, *, budget: Budget | None = None) -> dict[str, Any]:
    """Check one exact two-cell periodic finite-volume mass update."""
    budget = budget or Budget()
    require(type(request) is dict and set(request) == {
        'format', 'left_before', 'right_before', 'flux_left_to_right',
        'flux_right_to_left', 'step_over_width', 'left_after', 'right_after',
    } and request['format'] == 'scicert-periodic-two-cell-balance-request/1',
            'SCOPED_PERIODIC_FIELDS')
    left, right, forward, backward, scale, new_left, new_right = (
        _q(request[key], budget) for key in (
            'left_before', 'right_before', 'flux_left_to_right',
            'flux_right_to_left', 'step_over_width', 'left_after', 'right_after'))
    require(scale > 0, 'SCOPED_PERIODIC_STEP')
    net_flux = budget.fraction(forward - backward)
    transfer = budget.fraction(scale * net_flux)
    expected_left = budget.fraction(left - transfer)
    expected_right = budget.fraction(right + transfer)
    require(new_left == expected_left and new_right == expected_right,
            'SCOPED_PERIODIC_TRANSITION')
    initial = budget.fraction(left + right)
    final = budget.fraction(new_left + new_right)
    require(final == initial, 'SCOPED_PERIODIC_MASS')
    return {'format': 'scicert-periodic-two-cell-balance-review/1',
            'status': 'EXACT_PERIODIC_BALANCE_VERIFIED',
            'initial_inventory': format_q(initial),
            'final_inventory': format_q(final),
            'scope': 'Exact rational algebra for the supplied two-cell flux update only.',
            'full_scicert_certificate': False,
            'checked_rational_peak_bits': budget.arithmetic_peak_bits,
            'verification_steps': budget.steps}


def verify_two_group_weighted_mean(request: Any, *, budget: Budget | None = None) -> dict[str, Any]:
    """Check two integral observation counts. A single empty group has zero weight."""
    budget = budget or Budget()
    require(type(request) is dict and set(request) == {
        'format', 'first_mean', 'second_mean', 'first_count', 'second_count', 'claimed_mean',
    } and request['format'] == 'scicert-two-group-weighted-mean-request/1',
            'SCOPED_WEIGHTED_FIELDS')
    first, second, first_count, second_count, claimed = (
        _q(request[key], budget) for key in (
            'first_mean', 'second_mean', 'first_count', 'second_count', 'claimed_mean'))
    require(first_count.denominator == second_count.denominator == 1
            and min(first_count, second_count) >= 0 and max(first_count, second_count) > 0,
            'SCOPED_WEIGHTED_COUNTS')
    total_count, weighted_total = _totals([(first, first_count), (second, second_count)], budget)
    expected = budget.fraction(weighted_total / total_count)
    require(claimed == expected, 'SCOPED_WEIGHTED_MEAN')
    return {'format': 'scicert-two-group-weighted-mean-review/1',
            'status': 'EXACT_WEIGHTED_MEAN_VERIFIED',
            'mean': format_q(expected),
            'weighted_total': format_q(weighted_total),
            'count': format_q(total_count),
            'scope': 'Exact rational aggregation of the two supplied observation groups only.',
            'full_scicert_certificate': False,
            'checked_rational_peak_bits': budget.arithmetic_peak_bits,
            'verification_steps': budget.steps}


def verify_monthly_seasonal_aggregation(request: Any, *, budget: Budget | None = None) -> dict[str, Any]:
    """Check the weighted mean and full-range amplitude of 12 observed months."""
    budget = budget or Budget()
    require(type(request) is dict and set(request) == {
        'format', 'months', 'claimed_weighted_mean', 'claimed_amplitude_percent',
    } and request['format'] == 'scicert-monthly-seasonal-aggregation-request/1',
            'SCOPED_SEASONAL_FIELDS')
    raw_months = request['months']
    require(type(raw_months) is list and len(raw_months) == 12, 'SCOPED_SEASONAL_MONTHS')
    groups = []
    for raw in raw_months:
        require(type(raw) is dict and set(raw) == {'mean', 'count'}, 'SCOPED_SEASONAL_MONTH')
        value, count = _q(raw['mean'], budget), _q(raw['count'], budget)
        require(count.denominator == 1 and count >= 0, 'SCOPED_SEASONAL_COUNT')
        groups.append((value, count))
    total_count, weighted_total = _totals(groups, budget)
    require(total_count > 0, 'SCOPED_SEASONAL_ZERO_COUNT')
    # Empty months have no observed mean and cannot define either extreme.
    require(all(count > 0 for _, count in groups), 'SCOPED_SEASONAL_COUNT')
    mean = budget.fraction(weighted_total / total_count)
    require(mean > 0, 'SCOPED_SEASONAL_MEAN_DOMAIN')
    values = [value for value, _ in groups]
    spread = budget.fraction(max(values) - min(values))
    scaled_spread = budget.fraction(100 * spread)
    amplitude = budget.fraction(scaled_spread / mean)
    require(_q(request['claimed_weighted_mean'], budget) == mean,
            'SCOPED_SEASONAL_MEAN_MISMATCH')
    require(_q(request['claimed_amplitude_percent'], budget) == amplitude,
            'SCOPED_SEASONAL_AMPLITUDE_MISMATCH')
    return {'format': 'scicert-monthly-seasonal-aggregation-review/1',
            'status': 'EXACT_SEASONAL_ARITHMETIC_VERIFIED',
            'months': 12, 'count': format_q(total_count),
            'weighted_mean': format_q(mean),
            'amplitude_percent': format_q(amplitude),
            'scope': 'Exact arithmetic on the supplied 12 monthly means and positive observation counts only.',
            'full_scicert_certificate': False,
            'checked_rational_peak_bits': budget.arithmetic_peak_bits,
            'verification_steps': budget.steps}
