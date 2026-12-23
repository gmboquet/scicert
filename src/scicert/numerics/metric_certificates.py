"""Exact finite-vector metric checks for source-bound numerical workflows.

These functions verify arithmetic on supplied rational vectors. They do not
establish that the vectors came from physical observations or a paper's model.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Any

from ..core.budget import Budget
from ..core.errors import require
from .rational import format_q, rational


def verify_mean_squared_error(
    observations: Any,
    predictions: Any,
    claimed_mse: str,
    *,
    budget: Budget | None = None,
) -> dict[str, Any]:
    """Check an exact MSE identity against complete canonical rational vectors."""
    budget = budget or Budget()
    require(type(observations) is list and type(predictions) is list,
            "METRIC_VECTOR_TYPE")
    require(0 < len(observations) == len(predictions) <= 100000,
            "METRIC_VECTOR_LENGTH")
    total = Fraction()
    for observed, predicted in zip(observations, predictions, strict=True):
        o = budget.fraction(rational(observed, budget.limits.input_integer_bits))
        p = budget.fraction(rational(predicted, budget.limits.input_integer_bits))
        residual = budget.fraction(p - o)
        total = budget.fraction(total + residual * residual)
    mse = budget.fraction(total / len(observations))
    claim = budget.fraction(rational(claimed_mse, budget.limits.input_integer_bits))
    require(claim == mse, "METRIC_MSE_MISMATCH")
    return {"format": "scicert-exact-mse-check/1", "status": "ARITHMETIC_VERIFIED",
            "count": len(observations), "squared_error_sum": format_q(total),
            "mean_squared_error": format_q(mse),
            "scope": "exact arithmetic on supplied rational vectors only",
            "checked_rational_peak_bits": budget.arithmetic_peak_bits,
            "verification_steps": budget.steps}


def verify_ensemble_crps(
    observation: Any,
    ensemble: Any,
    claimed_crps: str,
    *,
    budget: Budget | None = None,
) -> dict[str, Any]:
    """Check finite-ensemble empirical CRPS using exact rational arithmetic.

    CRPS = mean |member-observation| - sum_{i<j}|member_i-member_j|/m².
    Missing members, weights and spatial/temporal aggregation require a
    separate scientific contract; this certificate checks one finite case.
    """
    budget = budget or Budget()
    require(type(ensemble) is list and 0 < len(ensemble) <= 10000,
            "METRIC_ENSEMBLE_LENGTH")
    observed = budget.fraction(rational(observation, budget.limits.input_integer_bits))
    members = sorted(budget.fraction(rational(value, budget.limits.input_integer_bits))
                     for value in ensemble)
    count = len(members)
    absolute_sum = Fraction()
    pair_sum = Fraction()
    for index, member in enumerate(members):
        absolute_sum = budget.fraction(absolute_sum + abs(member - observed))
        pair_sum = budget.fraction(pair_sum + (2 * index - count + 1) * member)
    crps = budget.fraction(absolute_sum / count - pair_sum / (count * count))
    claim = budget.fraction(rational(claimed_crps, budget.limits.input_integer_bits))
    require(claim == crps, "METRIC_CRPS_MISMATCH")
    return {"format": "scicert-exact-ensemble-crps-check/1",
            "status": "ARITHMETIC_VERIFIED", "ensemble_count": count,
            "absolute_deviation_sum": format_q(absolute_sum),
            "unordered_pair_distance_sum": format_q(pair_sum),
            "crps": format_q(crps),
            "scope": "one unweighted finite ensemble and observation; source, units, missingness and aggregation unverified",
            "checked_rational_peak_bits": budget.arithmetic_peak_bits,
            "verification_steps": budget.steps}


def verify_crps_skill_score(
    model_crps: Any,
    reference_crps: Any,
    claimed_crpss: str,
    *,
    budget: Budget | None = None,
) -> dict[str, Any]:
    """Check CRPSS = 1 - model CRPS / reference CRPS for supplied scores."""
    budget = budget or Budget()
    model = budget.fraction(rational(model_crps, budget.limits.input_integer_bits))
    reference = budget.fraction(rational(reference_crps, budget.limits.input_integer_bits))
    require(model >= 0 and reference > 0, "METRIC_CRPS_SKILL_DOMAIN")
    score = budget.fraction(1 - model / reference)
    claim = budget.fraction(rational(claimed_crpss, budget.limits.input_integer_bits))
    require(score == claim, "METRIC_CRPS_SKILL_MISMATCH")
    return {"format": "scicert-exact-crps-skill-check/1",
            "status": "ARITHMETIC_VERIFIED", "model_crps": format_q(model),
            "reference_crps": format_q(reference), "crps_skill_score": format_q(score),
            "scope": "exact ratio on supplied nonnegative model and positive reference CRPS only",
            "checked_rational_peak_bits": budget.arithmetic_peak_bits,
            "verification_steps": budget.steps}
