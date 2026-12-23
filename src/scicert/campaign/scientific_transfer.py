"""Prospective physical-error and interval-score requirements on a finite grid of protected cases."""
from fractions import Fraction
from math import prod

from ..core.codec import canonical, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q, rational
from ..policy.observed_training import symbol_scale


RULE = "protected-factorial-measurement-comparison/v1"


def _label(value):
    return type(value) is str and 0 < len(value) <= 128 and value.strip() == value


def validate(design, cases):
    """Every declared combination has observations and every case contributes exactly once."""
    code = "TRANSFER_DESIGN"
    require(type(design) is dict and set(design) == {"rule", "axes", "cells", "interval_coverage", "error_unit"}
            and design["rule"] == RULE and _label(design["error_unit"]), code)
    symbol_scale(design["error_unit"], difference=True)
    require(0 < rational(design["interval_coverage"], 128) < 1, code)
    axes, cells = design["axes"], design["cells"]
    require(type(axes) is dict and axes and type(cells) is list and 2 <= len(cells) <= len(cases), code)
    for name, levels in axes.items():
        require(_label(name) and type(levels) is list and levels and all(_label(v) for v in levels)
                and len(set(levels)) == len(levels), code)
    require(prod(len(v) for v in axes.values()) == len(cells), "TRANSFER_GRID_COVERAGE")
    seen, assigned = set(), set()
    for cell in cells:
        require(type(cell) is dict and set(cell) == {"levels", "cases", "minimum_mean_mae_gain",
                                                     "maximum_mean_interval_score_increase"}, code)
        levels, members = cell["levels"], cell["cases"]
        require(type(levels) is dict and levels.keys() == axes.keys()
                and all(levels[k] in axes[k] for k in axes), code)
        coordinate = tuple(levels[k] for k in axes)
        require(coordinate not in seen, "TRANSFER_GRID_COVERAGE")
        seen.add(coordinate)
        require(type(members) is list and members and all(type(case) is str for case in members)
                and len(set(members)) == len(members) and assigned.isdisjoint(members), "TRANSFER_CASE_COVERAGE")
        assigned.update(members)
        require(rational(cell["minimum_mean_mae_gain"], 128) >= 0, code)
        rational(cell["maximum_mean_interval_score_increase"], 128)
    require(assigned == set(cases), "TRANSFER_CASE_COVERAGE")


def check_plan(design, plan):
    require("interval_scoring" in plan and design["interval_coverage"] == plan["interval_scoring"]["coverage"]
            and symbol_scale(plan["error_unit"], difference=True)[0] == symbol_scale(design["error_unit"], difference=True)[0],
            "TRANSFER_SCORING_RULE")
    for row in plan["cases"]:
        require(design["axes"].keys().isdisjoint((row["locator"]["column"], row["locator"]["measurement_column"])),
                "TRANSFER_METADATA_COLUMNS")
    require(len({row["family"] for row in plan["cases"]}) == len(plan["cases"]), "TRANSFER_FAMILY_REUSE")


def check_scoring(p):
    design = p["transfer_design"]
    validate(design, p["cases"])
    check_plan(design, p["observed_scoring"])
    # Inference from a sampled population has different semantics. This rule scores every named family.
    panel = p.get("paired_skill_test", {}).get("finite_panel")
    if panel:
        from .promotion_panel import STRATIFIED
        blocks = p["paired_skill_test"]["case_blocks"]
        complete = (all(s["sample_blocks"] == len(s["blocks"]) for s in panel["strata"])
                    if panel["rule"] == STRATIFIED else panel["sample_blocks"] == len(set(blocks.values())))
        require(complete, "TRANSFER_COMPLETE_SUITE_REQUIRED")


def check_governing(scope, p):
    if "transfer_design" in scope:
        require(p.get("transfer_design") == scope["transfer_design"], "TRANSFER_OWNER_DESIGN_CHANGED")


def case_cells(design):
    return {case: (index, cell) for index, cell in enumerate(design["cells"]) for case in cell["cases"]}


def calibration_metrics(index, size):
    weight = Fraction(1, size)
    return [(f"transfer:{index}:mae_gain", "mae_gain", weight),
            (f"transfer:{index}:score_increase", "score_increase", weight)]


def _bounded(value):
    require(max(abs(value.numerator).bit_length(), value.denominator.bit_length()) <= 2048, "PROMOTION_ARITHMETIC_LIMIT")
    return value


def assess(p, comparison):
    """Compare case-paired errors in declared units, giving one vote to each protected family."""
    design = p["transfer_design"]
    plan = p["observed_scoring"]
    factor = symbol_scale(plan["error_unit"], difference=True)[1] / symbol_scale(design["error_unit"], difference=True)[1]
    rows = {row["case"]: row for row in comparison["cases"]}
    families = {row["case"]: row["family"] for row in plan["cases"]}
    calibrated = comparison.get("calibrated_comparison")
    cells = []
    for index, cell in enumerate(design["cells"]):
        members = cell["cases"]
        totals = {arm: {"mean_absolute_error": Fraction(), "mean_interval_score": Fraction(),
                        "empirical_coverage": Fraction()} for arm in ("baseline", "candidate")}
        for name in members:
            row = rows[name]
            for arm, metrics in totals.items():
                interval = row[arm + "_interval"]
                for metric, value in (("mean_absolute_error", rational(row[arm + "_absolute_error"], 2048)),
                                      ("mean_interval_score", rational(interval["score"], 2048))):
                    metrics[metric] = _bounded(metrics[metric] + factor * value / len(members))
                if interval["observation_position"] == "covered":
                    metrics["empirical_coverage"] += Fraction(1, len(members))
        baseline, candidate = totals["baseline"], totals["candidate"]
        gain = _bounded(baseline["mean_absolute_error"] - candidate["mean_absolute_error"])
        loss = _bounded(candidate["mean_interval_score"] - baseline["mean_interval_score"])
        lower, upper = gain, loss
        if calibrated is not None:
            mae, score = calibration_metrics(index, len(members))
            metrics = calibrated["metrics"]
            lower = _bounded(factor * rational(metrics[mae[0]]["lower"], 2048))
            upper = _bounded(factor * rational(metrics[score[0]]["upper"], 2048))
        checks = {"mean_mae_gain": lower >= rational(cell["minimum_mean_mae_gain"], 128),
                  "mean_interval_score_increase": upper <= rational(cell["maximum_mean_interval_score_increase"], 128)}
        cells.append({**cell, "families": [families[name] for name in members],
                      "reported": {arm: {k: format_q(v) for k, v in stats.items()} for arm, stats in totals.items()},
                      "reported_mean_mae_gain": format_q(gain), "reported_mean_interval_score_increase": format_q(loss),
                      "mean_mae_gain_lower": format_q(lower), "mean_interval_score_increase_upper": format_q(upper),
                      "checks": checks, "met": all(checks.values())})
    return {"rule": RULE, "design": raw_digest(canonical(design)), "axes": design["axes"],
            "error_unit": design["error_unit"], "interval_coverage": design["interval_coverage"],
            "cells": cells, "all_cells_meet_requirements": all(cell["met"] for cell in cells),
            "basis": "shared-instrument-calibration" if calibrated else "reported-measurements",
            "scope": "equal-family means within every declared cell of the protected roster",
            "population_generalization_established": False}


def comparison_conditions(study, job, p):
    """Remove case identities, retaining the scientific question and paired scoring conditions."""
    design, plan = study["transfer_design"], p["observed_scoring"]
    dimension, scale = symbol_scale(plan["error_unit"], difference=True)
    design_scale = symbol_scale(design["error_unit"], difference=True)[1]
    criterion_scale = rational(study.get("measured_study", {}).get("absolute_error_scale_to_si", "1/1"))
    interval = plan["interval_scoring"]
    axes = {k: sorted(v) for k, v in design["axes"].items()}
    requirements = sorted(({"levels": cell["levels"],
                            **{k: format_q(design_scale * rational(cell[k])) for k in
                               ("minimum_mean_mae_gain", "maximum_mean_interval_score_increase")}}
                           for cell in design["cells"]), key=canonical)
    return {"target": study["target"], "execution": plan["checkpoint_execution"], "semantics": plan["semantics"],
            "error_dimension": list(dimension), "error_scale_si": format_q(scale * rational(plan["error_scale"])),
            "owner_maximum_error_si": format_q(criterion_scale * rational(study["criteria"]["threshold"])),
            "interval_scoring": {"rule": interval["rule"], "coverage": interval["coverage"],
                                 "scale_si": format_q(scale * rational(interval["scale"])),
                                 "maximum_weighted_score_increase_si": format_q(scale * rational(interval["maximum_weighted_score_increase"]))},
            "physical_thresholds_si": {k: format_q(scale * rational(plan[k])) for k in
                                       ("minimum_weighted_mae_gain", "maximum_case_error_increase")},
            "utility_thresholds": {k: p[k] for k in ("minimum_mean_utility_gain", "maximum_mean_uncertainty_loss_increase",
                                                       "maximum_case_utility_drop")},
            "calibration_rule": plan.get("measurement_calibration", {}).get("rule"),
            "axes": axes, "requirements_si": requirements,
            "harness": p["harness_digest"], "alternate_harness": job["alternate_harness"], "environment": job["environment"],
            "inference_allowance": p["inference_budget"], "tool_allowance": p["tool_budget"], "training_allowance": study["compute"]}


def summarize_campaign(history, reviews):
    """Summarize verified reviews in generation order, including unsuccessful attempts and their costs."""
    rows, reasons = [], []
    work, previous_conditions = {}, None
    seen_families, seen_sources = set(), set()
    preceding_protocol = None
    final_selected = False
    attributed = True
    for entry, assessment in reviews:
        generation = entry["generation"]
        row = {k: entry.get(k) for k in ("attempt", "generation", "pre", "post", "status", "costs", "reason", "receipt")}
        diagnostic = entry.get("review_diagnostic") or entry.get("fit_replay", {}).get("current_replay_diagnostic")
        if diagnostic:
            row["review_diagnostic"] = diagnostic
        rows.append(row)
        counts = work.setdefault(generation, dict.fromkeys(history["all_declared_costs"], 0))
        if row["costs"] is not None:
            for metric, cost in row["costs"].items():
                counts[metric] += cost
        if entry["status"] != "completed":
            if entry["status"] == "pending":
                reasons.append("pending training attempt")
            continue
        final_selected = bool(assessment and assessment["currently_selected"])
        if assessment is None or "owner_transfer_design" not in assessment:
            reasons.append("completed update lacks a current review against a pretraining transfer design")
            row["promotion_status"] = assessment["promotion_status"] if assessment else None
            if assessment:
                row["protocol"] = assessment["protocol"]
            attributed = False
            preceding_protocol = None
            continue
        evidence = assessment["promotion_scores"]["scientific_transfer"]
        conditions = assessment["transfer_comparison_conditions"]
        row.update(protocol=assessment["protocol"], report=assessment["report"], promotion_status=assessment["promotion_status"],
                   promotion_reasons=assessment["promotion_reasons"], scientific_protocol=entry["scientific_protocol"]["scientific_protocol"],
                   transfer=evidence, comparison_conditions=raw_digest(canonical(conditions)),
                   inference_allowance=conditions["inference_allowance"], tool_allowance=conditions["tool_allowance"],
                   ablation=assessment["ablation"], harness_effects=assessment["factorial_mean_utility_differences"],
                   observations_excluded_from_trainer_materials=assessment["evaluation_observations_excluded_from_trainer_materials"])
        if not row["observations_excluded_from_trainer_materials"]:
            reasons.append("evaluation observations were not reserved under sealed training custody")
        if previous_conditions is not None and conditions != previous_conditions:
            row["changed_conditions"] = sorted(k for k in conditions if conditions[k] != previous_conditions[k])
            reasons.append("scientific comparison or compute conditions changed")
        previous_conditions = conditions
        if generation > 1:
            prior = entry.get("governing_selection") or {}
            if not prior.get("current") or prior.get("protocol") != preceding_protocol:
                reasons.append("successor lacks the preceding independent selection")
        preceding_protocol = assessment["protocol"]
        study = entry["scientific_protocol"]
        roster = study["promotion_roster"]
        families = {r["family"] for r in roster}
        sources = {source for r in roster for source in r["members"]}
        custody = study.get("evaluation_custody", {}).get("observations", {})
        sources.update(custody[r["source"]] for r in roster if custody.get(r["source"]))
        if families & seen_families or sources & seen_sources:
            reasons.append("protected families or materials reused across updates")
        seen_families.update(families)
        seen_sources.update(sources)
        if not (assessment["transfer_evidence_current"] and entry["fit_replay"]["parameter_transition_verified"]):
            reasons.append("training or protected comparison evidence is no longer eligible")
        if assessment["promotion_status"] != "PROMOTED":
            reasons.append("independent selection did not promote every completed update")
        if not evidence["all_cells_meet_requirements"] or any(rational(c["mean_mae_gain_lower"], 2048) <= 0 for c in evidence["cells"]):
            reasons.append("a required cell failed its criterion or lacked a strict physical-error improvement")
        effects = assessment["factorial_mean_utility_differences"]
        attributed = bool(attributed and assessment["reviewed_reference_harness_gain_on_adopted_suite"]
                          and effects and rational(effects["checkpoint_gain_alternate_harness"]) > 0)
    if history["completed_updates"] < 2:
        reasons.append("fewer than two completed updates")
    costs = list(work.values())
    if any(any(after[k] > before[k] for k in after) for before, after in zip(costs, costs[1:])):
        reasons.append("a later generation used more recorded training resources")
    if not final_selected:
        reasons.append("final completed checkpoint is not currently selected")
    if not history["ancestry_current"]:
        reasons.append("training ancestry is no longer eligible")
    return {"format": "scicert-campaign-transfer-assessment/1", "campaign": history["campaign"],
            "attempts": rows, "completed_updates": history["completed_updates"], "all_declared_costs": history["all_declared_costs"],
            "declared_costs_by_generation": [{"generation": g, "counters": counters} for g, counters in work.items()],
            "repeated_improvement_on_declared_cells": not reasons,
            "positive_weight_gain_under_both_harnesses_on_every_update": not reasons and attributed,
            "reasons": list(dict.fromkeys(reasons)), "scope": "recorded campaign updates and their distinct protected families",
            "unreported_attempts_excluded": False, "external_compute_independently_measured": False,
            "population_generalization_established": False, "scientific_qualification_established": False}


def summarize_verified_transfer(history, reviews):
    """Use the same fit and campaign predicates for trainer and release review."""
    from . import decision_campaign, decision_fit

    eligible = [(entry, review if entry["status"] == "completed"
                 and entry.get("fit_replay", {}).get("parameter_transition_verified") is True else None)
                for entry, review in reviews]
    result = summarize_campaign(history, eligible)
    if any(entry.get("fit_replay", {}).get("profile") == decision_fit.PROFILE for entry, _ in eligible):
        result["scientific_decisions"] = decision_campaign.summarize(history, eligible, result["declared_costs_by_generation"])
    return result
