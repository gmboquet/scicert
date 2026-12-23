"""Finite-population bounds for protected decision studies that sample whole blocks within cells."""
from fractions import Fraction

from ..core.codec import canonical, raw_digest
from ..core.errors import require
from ..numerics.finite_population import lower_success_count
from ..numerics.rational import format_q, rational
from . import promotion_panel


def partial(p):
    """Whether the registered finite-panel draw leaves any block unopened."""
    if not promotion_panel.enabled(p):
        return False
    test = p["paired_skill_test"]
    panel = test["finite_panel"]
    if panel["rule"] == promotion_panel.STRATIFIED:
        return any(s["sample_blocks"] < len(s["blocks"]) for s in panel["strata"])
    return panel["sample_blocks"] < len(set(test["case_blocks"].values()))


def cell_strata(p):
    """Pair cells with strata by their entire block inventories, independent of either order."""
    test = p["paired_skill_test"]
    panel = test["finite_panel"]
    require(panel["rule"] == promotion_panel.STRATIFIED, "DECISION_SAMPLING_STRATIFIED")
    blocks = test["case_blocks"]
    strata = {frozenset(row["blocks"]): row for row in panel["strata"]}
    unassigned = set(blocks)
    result = []
    for cell in p["decision_transfer"]["cells"]:
        names = cell["cases"]
        require(set(names) <= unassigned, "DECISION_SAMPLING_CELL_STRATA")
        unassigned.difference_update(names)
        members = frozenset(blocks[name] for name in names)
        require(members in strata, "DECISION_SAMPLING_CELL_STRATA")
        result.append((cell, strata.pop(members)))
    require(not strata and not unassigned, "DECISION_SAMPLING_CELL_STRATA")
    return result


def validate(p):
    """Complete panels retain their existing family-weighted decision semantics."""
    if partial(p):
        cell_strata(p)


def _bounded(value):
    require(max(value.numerator.bit_length(), value.denominator.bit_length()) <= 2048, "PROMOTION_ARITHMETIC_LIMIT")
    return value


def _sum(values):
    total = Fraction()
    for value in values:
        total = _bounded(total + value)
    return total


def _delta(row, metric):
    before, after = (rational(row[arm + "_" + metric], 2048) for arm in ("baseline", "candidate"))
    require(0 <= before <= 1 and 0 <= after <= 1, "DECISION_SAMPLING_SCORE")
    return _bounded(after - before)


def _range(total, unknown, population):
    # Scores are normalized to [0,1], so every unseen paired difference is in [-1,1].
    return (_bounded((total - unknown) / population), _bounded((total + unknown) / population))


def _cell_report(cell, stratum, assignment, observed, margin, alpha):
    roster = {block: [] for block in stratum["blocks"]}
    for name in cell["cases"]:
        roster[assignment[name]].append(name)

    gains, brier_deltas = [], []
    for members in roster.values():
        scores = [observed[c] for c in members if c in observed]
        if scores:
            require(len(scores) == len(members), "DECISION_SAMPLING_WHOLE_BLOCK")
            gains.append(_bounded(_sum(_delta(row, "utility") for row in scores) / len(scores)))
            brier_deltas.append(_bounded(_sum(_delta(row, "uncertainty_loss") for row in scores) / len(scores)))
    n, population = len(gains), len(roster)
    require(n == stratum["sample_blocks"], "DECISION_SAMPLING_SAMPLE_SIZE")
    unknown = population - n
    gain_total, brier_total = _sum(gains), _sum(brier_deltas)
    gain_range = _range(gain_total, unknown, population)
    brier_range = _range(brier_total, unknown, population)

    sampled = [c for c in cell["cases"] if c in observed]
    informative = [observed[c] for c in sampled if observed[c]["informative_opportunity"]]
    successes = sum(row["candidate"]["criterion_satisfied"] and row["candidate"]["answer"]["action"] != "abstain"
                    and rational(row["candidate_utility"], 2048) > 0 for row in informative)
    # The informative estimand counts cases. Every unopened case could be an informative failure.
    max_opportunities = len(informative) + len(cell["cases"]) - len(sampled)
    success_lower = Fraction(successes, max_opportunities) if max_opportunities else None

    wins = sum(value > margin for value in gains)
    cell_alpha = alpha * rational(stratum["alpha_share"], 128)
    win_lower = lower_success_count(population, n, wins, cell_alpha)
    # On the exact one-sided confidence event, each additional population win
    # contributes at least the margin instead of the worst possible gain (-1).
    gain_confidence_lower = _bounded(gain_range[0] + (win_lower - wins) * (1 + margin) / population)
    required_success = rational(cell["minimum_informative_success_fraction"])
    checks = {"mean_utility_gain": gain_range[0] >= rational(cell["minimum_mean_utility_gain"]),
              "mean_brier_increase": brier_range[1] <= rational(cell["maximum_mean_brier_increase"]),
              "informative_success": success_lower >= required_success if success_lower is not None else required_success == 0}
    return {**cell, "stratum": stratum["name"], "population_blocks": population, "sample_blocks": n,
            "sampled_cases": sampled, "sample_mean_block_gain": format_q(_bounded(gain_total / n)),
            "sample_mean_block_brier_increase": format_q(_bounded(brier_total / n)),
            "population_mean_block_gain_range": [format_q(v) for v in gain_range],
            "population_mean_block_brier_increase_range": [format_q(v) for v in brier_range],
            "minimum_block_gain": format_q(margin), "sample_winning_blocks": wins,
            "lower_confidence_bound_on_winning_blocks": win_lower, "test_level": format_q(cell_alpha),
            "population_mean_block_gain_confidence_lower": format_q(gain_confidence_lower),
            "informative_opportunities": len(informative), "informative_successes": successes,
            "informative_success_fraction_lower": None if success_lower is None else format_q(success_lower),
            "checks": checks, "met": all(checks.values())}


def assess(p, rows):
    """Check full-roster thresholds with worst-case completions of every unopened block.

    The caller binds rows to the frozen uniform draw and supplies the original
    cells and case-to-block mapping for the whole registered population.
    """
    require(partial(p), "DECISION_SAMPLING_REQUIRED")
    by_case = {row["case"]: row for row in rows}
    test = p["paired_skill_test"]
    frame = test["case_blocks"]
    require(len(rows) == len(by_case) and by_case.keys() <= frame.keys(), "DECISION_SAMPLING_CASES")
    # Accept the full protocol, or its projection only when every selected case was scored.
    provided_cases = set(p["cases"])
    require(provided_cases == frame.keys() or provided_cases == by_case.keys(), "DECISION_SAMPLING_CASES")
    # A union bound across cells and all registered harnesses makes the lower
    # confidence bounds jointly interpretable even when the two arms are dependent.
    alpha = rational(test["alpha"], 128)
    harnesses = 2 if "decision_harnesses" in p else 1
    margin = rational(test["minimum_block_gain"], 128)
    cells = [_cell_report(cell, stratum, frame, by_case, margin, alpha / harnesses)
             for cell, stratum in cell_strata(p)]
    design = p["decision_transfer"]
    return {"design": raw_digest(canonical(design)), "axes": design["axes"], "cells": cells,
            "sampling_design": raw_digest(canonical(test)), "all_cells_meet_requirements": all(c["met"] for c in cells),
            "simultaneous_gain_confidence_level": format_q(1 - alpha), "harness_count": harnesses,
            "scope": "finite registered cells, equal-weight blocks for gain and Brier change, informative success by case",
            "threshold_basis": "worst-case completion of every unsampled block and case",
            "confidence_scope": "joint gain bounds for all registered cells and harnesses under the frozen uniform block draw",
            "population_representativeness_established": False, "unsampled_measurement_context_verified": False}
