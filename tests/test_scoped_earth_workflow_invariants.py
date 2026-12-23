"""Exact controls and resource boundaries for the three scoped host checks."""
import pytest

from scicert.core.budget import Budget, Limits
from scicert.core.errors import VerificationError
from scicert.numerics.scoped_earth_workflow_invariants import (
    verify_monthly_seasonal_aggregation,
    verify_periodic_two_cell_balance,
    verify_two_group_weighted_mean,
)


PERIODIC = {
    "format": "scicert-periodic-two-cell-balance-request/1",
    "left_before": "11/3", "right_before": "1/3",
    "flux_left_to_right": "3/2", "flux_right_to_left": "1/2",
    "step_over_width": "1/3", "left_after": "10/3", "right_after": "2/3",
}
WEIGHTED = {
    "format": "scicert-two-group-weighted-mean-request/1",
    "first_mean": "3/2", "second_mean": "5/4",
    "first_count": "2/1", "second_count": "4/1", "claimed_mean": "4/3",
}
SEASONAL = {
    "format": "scicert-monthly-seasonal-aggregation-request/1",
    "months": [{"mean": "1/1", "count": "1/1"} for _ in range(11)]
              + [{"mean": "3/1", "count": "11/1"}],
    "claimed_weighted_mean": "2/1", "claimed_amplitude_percent": "100/1",
}


def test_periodic_transfer_requires_local_updates_even_if_mass_is_conserved():
    result = verify_periodic_two_cell_balance(PERIODIC)
    assert result["initial_inventory"] == result["final_inventory"] == "4/1"
    assert result["full_scicert_certificate"] is False
    with pytest.raises(VerificationError, match="SCOPED_PERIODIC_TRANSITION"):
        verify_periodic_two_cell_balance(dict(PERIODIC, left_after="11/3", right_after="1/3"))
    with pytest.raises(VerificationError, match="SCOPED_PERIODIC_STEP"):
        verify_periodic_two_cell_balance(dict(PERIODIC, step_over_width="0/1"))


def test_two_group_mean_and_totals_scale_with_integer_counts():
    for factor in [1, 7]:
        result = verify_two_group_weighted_mean(dict(
            WEIGHTED, first_count=f"{2 * factor}/1", second_count=f"{4 * factor}/1"))
        assert result["mean"] == "4/3"
        assert result["count"] == f"{6 * factor}/1"
        assert result["weighted_total"] == f"{8 * factor}/1"
        assert result["full_scicert_certificate"] is False
    empty = dict(WEIGHTED, first_count="0/1", claimed_mean="5/4")
    assert verify_two_group_weighted_mean(empty)["weighted_total"] == "5/1"


@pytest.mark.parametrize("first,second", [("0/1", "0/1"), ("1/2", "1/1"), ("1/1", "-1/1")])
def test_two_group_counts_are_observation_counts(first, second):
    with pytest.raises(VerificationError, match="SCOPED_WEIGHTED_COUNTS"):
        verify_two_group_weighted_mean(dict(WEIGHTED, first_count=first, second_count=second))


def test_annual_mean_uses_counts_and_amplitude_uses_observed_months():
    # The last month has the same weight as the other eleven combined.
    result = verify_monthly_seasonal_aggregation(SEASONAL)
    assert result["count"] == "22/1"
    assert result["weighted_mean"] == "2/1"
    assert result["amplitude_percent"] == "100/1"
    assert result["full_scicert_certificate"] is False
    months = SEASONAL["months"][:11] + [{"mean": "100/1", "count": "0/1"}]
    with pytest.raises(VerificationError, match="SCOPED_SEASONAL_COUNT"):
        verify_monthly_seasonal_aggregation(dict(
            SEASONAL, months=months, claimed_weighted_mean="1/1", claimed_amplitude_percent="9900/1"))


@pytest.mark.parametrize("check,request_data,error", [
    (verify_periodic_two_cell_balance, dict(PERIODIC, extra=True), "SCOPED_PERIODIC_FIELDS"),
    (verify_periodic_two_cell_balance, dict(PERIODIC, left_before="2/2"), "NONREDUCED_RATIONAL"),
    (verify_two_group_weighted_mean, dict(WEIGHTED, claimed_mean="1/1"), "SCOPED_WEIGHTED_MEAN"),
    (verify_two_group_weighted_mean, dict(WEIGHTED, first_mean=True), "RATIONAL_TYPE"),
    (verify_monthly_seasonal_aggregation, dict(SEASONAL, months=[]), "SCOPED_SEASONAL_MONTHS"),
    (verify_monthly_seasonal_aggregation, dict(SEASONAL, months=[{"mean": "1/1"}] * 12),
     "SCOPED_SEASONAL_MONTH"),
    (verify_monthly_seasonal_aggregation, dict(SEASONAL, months=[{"mean": "1/1", "count": "0/1"}] * 12),
     "SCOPED_SEASONAL_ZERO_COUNT"),
    (verify_monthly_seasonal_aggregation, dict(SEASONAL, months=[{"mean": "1/1", "count": "1/2"}] * 12),
     "SCOPED_SEASONAL_COUNT"),
    (verify_monthly_seasonal_aggregation, dict(SEASONAL, months=[{"mean": "0/1", "count": "1/1"}] * 12),
     "SCOPED_SEASONAL_MEAN_DOMAIN"),
    (verify_monthly_seasonal_aggregation, dict(SEASONAL, claimed_weighted_mean="3/1"),
     "SCOPED_SEASONAL_MEAN_MISMATCH"),
    (verify_monthly_seasonal_aggregation, dict(SEASONAL, claimed_amplitude_percent="50/1"),
     "SCOPED_SEASONAL_AMPLITUDE_MISMATCH"),
])
def test_malformed_or_incorrect_witness(check, request_data, error):
    with pytest.raises(VerificationError) as raised:
        check(request_data)
    assert raised.value.code == error


@pytest.mark.parametrize("check,request_data,peak", [
    # The two inventories fit individually, but their sum 14 requires four bits.
    (verify_periodic_two_cell_balance, dict(
        PERIODIC, left_before="7/1", right_before="7/1", left_after="7/1", right_after="7/1",
        flux_left_to_right="0/1", flux_right_to_left="0/1", step_over_width="1/1"), 4),
    # A 14-unit net flux contracts to a transfer of 2.
    (verify_periodic_two_cell_balance, dict(
        PERIODIC, left_before="1/1", right_before="-1/1", left_after="-1/1", right_after="1/1",
        flux_left_to_right="7/1", flux_right_to_left="-7/1", step_over_width="1/7"), 4),
    # Multiplication alone yields an eight-unit transfer.
    (verify_periodic_two_cell_balance, dict(
        PERIODIC, left_before="4/1", right_before="-4/1", left_after="-4/1", right_after="4/1",
        flux_left_to_right="4/1", flux_right_to_left="0/1", step_over_width="2/1"), 4),
    # The mean fits in three bits but its weighted total 98 needs seven.
    (verify_two_group_weighted_mean, dict(
        WEIGHTED, first_mean="7/1", second_mean="7/1", first_count="7/1", second_count="7/1",
        claimed_mean="7/1"), 7),
    # Products cancel exactly. Their individual widths must still be recorded.
    (verify_two_group_weighted_mean, dict(
        WEIGHTED, first_mean="-7/1", second_mean="7/1", first_count="7/1", second_count="7/1",
        claimed_mean="0/1"), 6),
    # The total count still matters when every observation is zero.
    (verify_two_group_weighted_mean, dict(
        WEIGHTED, first_mean="0/1", second_mean="0/1", first_count="7/1", second_count="7/1",
        claimed_mean="0/1"), 4),
    # Scaling the range gives 200 before division by the mean.
    (verify_monthly_seasonal_aggregation, SEASONAL, 8),
])
def test_arithmetic_budget_applies_before_cancellation_and_to_reported_totals(check, request_data, peak):
    with pytest.raises(VerificationError, match="ARITHMETIC_LIMIT"):
        check(request_data, budget=Budget(Limits(arithmetic_bits=peak - 1)))
    budget = Budget(Limits(arithmetic_bits=peak))
    result = check(request_data, budget=budget)
    assert result["checked_rational_peak_bits"] == budget.arithmetic_peak_bits == peak
    assert result["verification_steps"] == budget.steps
    with pytest.raises(VerificationError, match="RESOURCE_LIMIT"):
        check(request_data, budget=Budget(Limits(steps=budget.steps - 1)))
