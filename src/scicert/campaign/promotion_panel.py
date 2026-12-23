"""Design-based inference for a prospectively frozen finite population of blocks.

A win is fixed by the committed measurement, both forecasts and the margin.
Uniform sampling is over whole blocks, independently of their sizes and scores.
"""
from bisect import bisect_left, bisect_right
from fractions import Fraction
from math import comb, prod
from secrets import randbelow

from ..core.codec import canonical, raw_digest
from ..core.errors import require
from ..numerics import rank_sampling
from ..numerics.finite_population import hypergeometric_upper_tail as _tail, lower_success_count, subset_from_rank
from ..numerics.rational import format_q, rational

NULL = "at-most-registered-count-of-winning-blocks-in-the-frozen-panel/v1"
RULE = "uniform-block-subset-without-replacement/v1"
STRATIFIED = "stratified-uniform-block-subsets-without-replacement/v1"
SCHEMA = ("CREATE TABLE IF NOT EXISTS promotion_panel_draws (protocol TEXT PRIMARY KEY REFERENCES "
          "promotion_freezes(id), rank TEXT NOT NULL, draw_id TEXT NOT NULL)")


def enabled(p):
    return "finite_panel" in p.get("paired_skill_test", {})


def validate(plan, cases):
    # Use the registered case order. Object-key ordering in JSON is immaterial.
    config = plan["finite_panel"]
    require(type(config) is dict and plan["null"] == NULL and "sequential_rule" not in plan, "PROMOTION_PANEL_DESIGN")
    population = set(plan["case_blocks"][case] for case in cases)
    maximum = config.get("maximum_winning_blocks")
    require(type(maximum) is int and 0 <= maximum <= len(population), "PROMOTION_PANEL_DESIGN")
    if config.get("rule") == RULE:
        require(set(config) == {"rule", "sample_blocks", "maximum_winning_blocks"} and
                type(config["sample_blocks"]) is int and 1 <= config["sample_blocks"] <= len(population), "PROMOTION_PANEL_DESIGN")
        return
    require(set(config) == {"rule", "strata", "maximum_winning_blocks"} and config["rule"] == STRATIFIED
            and type(config["strata"]) is list and config["strata"], "PROMOTION_PANEL_DESIGN")
    names, covered = set(), set()
    total = Fraction()
    for row in config["strata"]:
        require(type(row) is dict and set(row) == {"name", "blocks", "sample_blocks", "alpha_share"}, "PROMOTION_PANEL_STRATUM")
        name, members, draws = row["name"], row["blocks"], row["sample_blocks"]
        require(type(name) is str and name and name == name.strip() and name not in names and
                type(members) is list and all(type(b) is str for b in members) and len(set(members)) == len(members)
                and covered.isdisjoint(members) and type(draws) is int and 1 <= draws <= len(members), "PROMOTION_PANEL_STRATUM")
        share = rational(row["alpha_share"], 128)
        require(0 < share <= 1, "PROMOTION_PANEL_ALPHA_SHARE")
        total += share
        names.add(name)
        covered.update(members)
    require(covered == population, "PROMOTION_PANEL_STRATA_COVERAGE")
    require(total == 1, "PROMOTION_PANEL_ALPHA_SHARE")


def _roster(p):
    groups = p["paired_skill_test"]["case_blocks"]
    return list(dict.fromkeys(groups[case] for case in p["cases"]))


def _selection(roster, n, rank):
    """Unrank a uniform combination in registered order, without enumerating subsets."""
    require(type(rank) is int and 0 <= rank < comb(len(roster), n), "PROMOTION_PANEL_DRAW")
    return subset_from_rank(roster, n, rank)


def _wire_rank(rank):
    # The canonical evidence codec has signed 64-bit integers. Keep all earlier receipt bytes.
    return rank if rank < 2**63 else str(rank)


def _rank_value(rank, maximum_bits):
    if type(rank) is str:
        require(len(rank) <= len(str(1 << maximum_bits)) and rank.isascii() and rank.isdecimal()
                and rank[0] != "0", "PROMOTION_PANEL_DRAW")
        rank = int(rank)
        require(rank >= 2**63, "PROMOTION_PANEL_DRAW")
    require(type(rank) is int and 0 <= rank < 1 << maximum_bits, "PROMOTION_PANEL_DRAW")
    return rank


def _draw(p, key, rank):
    roster = _roster(p)
    config = p["paired_skill_test"]["finite_panel"]
    rank = _rank_value(rank, len(roster))
    if config["rule"] == STRATIFIED:
        remaining = rank
        strata, selected = [], []
        for row in config["strata"]:
            members, size = row["blocks"], row["sample_blocks"]
            remaining, digit = divmod(remaining, comb(len(members), size))
            subset = _selection(members, size, digit)
            strata.append({"name": row["name"], "subset_rank": _wire_rank(digit), "selected_blocks": subset})
            selected.extend(subset)
        require(remaining == 0, "PROMOTION_PANEL_DRAW")
        return {"rule": STRATIFIED, "protocol": key, "population_blocks": len(roster), "sample_blocks": len(selected),
                "subset_rank": _wire_rank(rank), "selected_blocks": selected, "strata": strata}
    n = config["sample_blocks"]
    return {"rule": RULE, "protocol": key, "population_blocks": len(roster), "sample_blocks": n,
            "subset_rank": _wire_rank(rank), "selected_blocks": _selection(roster, n, rank)}


def _choices(p):
    config = p["paired_skill_test"]["finite_panel"]
    if config["rule"] == STRATIFIED:
        return prod(comb(len(row["blocks"]), row["sample_blocks"]) for row in config["strata"])
    return comb(len(_roster(p)), config["sample_blocks"])


def _records_entropy(p):
    from .frame_proof import RANK_RULE
    return p.get("frame_proof", {}).get("rule") == RANK_RULE


def issue(p, key):
    choices = _choices(p)
    if _records_entropy(p):
        rank, trace = rank_sampling.draw(choices)
        return {**_draw(p, key, rank), "entropy": trace}
    return _draw(p, key, randbelow(choices))


def replay_draw(p, key, draw):
    require(type(draw) is dict, "PROMOTION_PANEL_DRAW")
    expected = _draw(p, key, draw.get("subset_rank"))
    if _records_entropy(p):
        trace = draw.get("entropy")
        rank = rank_sampling.replay(_choices(p), trace)
        require(_wire_rank(rank) == expected["subset_rank"], "PROMOTION_PANEL_ENTROPY_RANK")
        expected["entropy"] = trace
    return expected


def record(con, draw):
    con.execute("INSERT INTO promotion_panel_draws VALUES (?,?,?)",
                (draw["protocol"], str(draw["subset_rank"]), raw_digest(canonical(draw))))


def frozen(con, p, key, receipt):
    row = con.execute("SELECT rank,draw_id FROM promotion_panel_draws WHERE protocol=?", (key,)).fetchone()
    if not enabled(p):
        require(row is None and "panel_draw" not in receipt, "PROMOTION_PANEL_HISTORY")
        return None
    draw = receipt.get("panel_draw")
    require(type(draw) is dict and row is not None, "PROMOTION_PANEL_HISTORY")
    expected = replay_draw(p, key, draw)
    require(canonical(draw) == canonical(expected) and row == (str(expected["subset_rank"]), raw_digest(canonical(expected))),
            "PROMOTION_PANEL_HISTORY")
    return expected


def project(p, key, draw):
    """Select entire blocks and condition the registered descriptive weights on the sample."""
    if not enabled(p):
        require(draw is None, "PROMOTION_PANEL_DRAW")
        return p
    require(type(draw) is dict and canonical(draw) == canonical(replay_draw(p, key, draw)),
            "PROMOTION_PANEL_DRAW")
    selected = set(draw["selected_blocks"])
    groups = p["paired_skill_test"]["case_blocks"]
    cases = [c for c in p["cases"] if groups[c] in selected]
    chosen = set(cases)
    if "decision_scoring" in p:
        projection = {**p, "cases": cases}
        for section in ("confirmation", "decision_scoring"):
            projection[section] = {**p[section], "cases": [r for r in p[section]["cases"] if r["case"] in chosen]}
        if "decision_transfer" in p and len(chosen) < len(p["cases"]):
            design = p["decision_transfer"]
            sampled_cells = [{**cell, "cases": [c for c in cell["cases"] if c in chosen]} for cell in design["cells"]]
            selected_design = {**design, "sites": {c: design["sites"][c] for c in cases}, "cells": sampled_cells}
            if "case_conditions" in design:
                selected_design["case_conditions"] = {c: design["case_conditions"][c] for c in cases}
            projection["decision_transfer"] = selected_design
        return projection
    rows = [r for r in p["observed_scoring"]["cases"] if r["case"] in chosen]
    mass = sum(rational(r["weight"]) for r in rows)
    return {**p, "cases": cases,
            "confirmation": {**p["confirmation"], "cases": [r for r in p["confirmation"]["cases"] if r["case"] in chosen]},
            "observed_scoring": {**p["observed_scoring"], "cases": [
                {**r, "weight": format_q(rational(r["weight"]) / mass)} for r in rows]}}


def evidence(plan, means, margin):
    all_blocks = len(set(plan["case_blocks"].values()))
    sample = len(means)
    config = plan["finite_panel"]
    if config.get("rule") == STRATIFIED:
        return _stratified_evidence(plan, means, margin)
    require(sample == config["sample_blocks"], "PROMOTION_PANEL_SAMPLE_SIZE")
    wins = sum(v > margin for v in means.values())
    alpha = rational(plan["alpha"])
    maximum = config["maximum_winning_blocks"]
    p_value = _tail(all_blocks, maximum, sample, wins)
    # Invert the nested exact upper-tail tests. The first count not rejected
    # is a one-sided lower confidence bound for the fixed number of wins.
    low = lower_success_count(all_blocks, sample, wins, alpha)
    return {"rule": RULE, "null": NULL, "population_blocks": all_blocks, "sample_blocks": sample,
            "wins": wins, "maximum_winning_blocks_under_null": maximum, "minimum_block_gain": plan["minimum_block_gain"],
            "ordered_blocks": list(means), "block_mean_gains": {k:format_q(v) for k,v in means.items()},
            "p_value_upper": format_q(p_value), "alpha": plan["alpha"], "at_or_below_alpha": p_value <= alpha,
            "lower_confidence_bound_on_winning_blocks": low, "confidence_level": format_q(1-alpha),
            "inference_scope": "the finite signed population of blocks at this freeze",
            "randomness_source": "operating-system uniform subset rank in the committing host transaction",
            "population_representativeness_established": False, "external_randomness_attested": False}


def _composite_p_value(tables, maximum):
    """Maximize the weighted Bonferroni p-value over every count vector in the null.

    For candidate level v, the least feasible total count is the sum of
    the first indices with stratum p/share >= v. Each table is nondecreasing.
    This avoids enumerating the Cartesian product of possible count vectors.
    """
    levels = sorted({v for table in tables for v in table})
    low, high = 0, len(levels) - 1
    while low < high:
        mid = (low + high + 1) // 2
        feasible = sum(bisect_left(table, levels[mid]) for table in tables) <= maximum
        if feasible:
            low = mid
        else:
            high = mid - 1
    return levels[low]


def _stratified_evidence(plan, means, margin):
    config = plan["finite_panel"]
    N = len(set(plan["case_blocks"].values()))
    require(set(means) <= set(plan["case_blocks"].values()), "PROMOTION_PANEL_SAMPLE_SIZE")
    alpha = rational(plan["alpha"])
    stratum_reports, tables = [], []
    total_lower = wins = 0
    estimate = variance = gain_lower = Fraction()
    variance_estimable = True
    for row in config["strata"]:
        population, n = len(row["blocks"]), row["sample_blocks"]
        values = [means[b] for b in row["blocks"] if b in means]
        require(len(values) == n and all(-1 <= v <= 1 for v in values), "PROMOTION_PANEL_SAMPLE_SIZE")
        share = rational(row["alpha_share"])
        observed = sum(v > margin for v in values)
        table = [min(Fraction(1), _tail(population, k, n, observed)/share) for k in range(population + 1)]
        tables.append(table)
        lower = bisect_right(table, alpha)
        total_lower += lower
        wins += observed
        observed_sum = sum(values, Fraction())
        mean = observed_sum / n
        population_weight = Fraction(population, N)
        estimate += population_weight * mean
        # At least this many unsampled gains exceed the margin on the
        # simultaneous confidence event. Every other utility gain is >= -1.
        gain_lower += observed_sum - (population-n) + max(0, lower-observed) * (1+margin)
        if n < population:
            if n == 1:
                variance_estimable = False
            else:
                sample_variance = sum((v-mean)**2 for v in values) / (n-1)
                variance += population_weight**2 * Fraction(population-n, population*n) * sample_variance
        stratum_reports.append({"name": row["name"], "population_blocks": population, "sample_blocks": n,
                                "wins": observed, "test_level": format_q(alpha*share), "sample_mean_gain": format_q(mean),
                                "lower_confidence_bound_on_winning_blocks": lower})

    maximum = config["maximum_winning_blocks"]
    p_value = _composite_p_value(tables, maximum)
    observed_total = sum(means.values(), Fraction())
    unknown = N - len(means)
    return {"rule": STRATIFIED, "null": NULL, "population_blocks": N, "sample_blocks": len(means), "wins": wins,
            "ordered_blocks": list(means), "block_mean_gains": {k:format_q(v) for k,v in means.items()},
            "maximum_winning_blocks_under_null": maximum, "minimum_block_gain": plan["minimum_block_gain"],
            "strata": stratum_reports, "p_value_upper": format_q(p_value), "alpha": plan["alpha"],
            "at_or_below_alpha": p_value <= alpha, "confidence_level": format_q(1-alpha),
            "lower_confidence_bound_on_winning_blocks": total_lower,
            "population_mean_block_gain_estimate": format_q(estimate),
            "design_variance_estimate": format_q(variance) if variance_estimable else None,
            "population_mean_block_gain_range": [format_q((observed_total-unknown)/N), format_q((observed_total+unknown)/N)],
            "population_mean_block_gain_confidence_lower": format_q(gain_lower/N),
            "inference_scope": "equal-weight blocks in the finite signed stratified population",
            "randomness_source": "operating-system uniform product rank in the committing host transaction",
            "population_representativeness_established": False, "external_randomness_attested": False}


def authorities(freeze):
    """Keep withdrawals of *unsampled* custody in scope for the population claim."""
    return {raw_digest(canonical(freeze["panel_draw"])),
            *(key for proof in freeze["evidence_scope"]["case_custody"] for key in proof["authority_dependencies"])}
