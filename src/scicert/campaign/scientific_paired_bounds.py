"""Paired bounds on an identified, signed table after a frozen scientific study."""

from fractions import Fraction as Q

from ..core.budget import Budget
from ..core.codec import canonical, decode, digest, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q, rational
from .bounded_paired_effect import Unit, paired_effect
from .resources import address, label

PLAN = "scicert-bounded-scientific-comparison/1"
SCORE = "scicert-bounded-scientific-endpoints/1"
RESULT = "scicert-bounded-scientific-comparison-result/1"
KINDS = {"physical", "component", "skill", "transfer", "harm", "cost"}
COMPARISONS = {"successive", "directed_veto", "directed_ordinary",
               "model_only", "warning_only", "procedure_only", "permuted"}


def _object(raw, limit=8_000_000):
    require(type(raw) is bytes and 0 < len(raw) <= limit, "SCIENTIFIC_PAIRED_OBJECT")
    record = decode(raw)
    require(type(record) is dict and canonical(record) == raw, "SCIENTIFIC_PAIRED_OBJECT")
    return record


def _shape(item, fields, code):
    require(type(item) is dict and item.keys() == set(fields.split()), code)


def _band(band):
    require(type(band) is list and len(band) == 2, "SCIENTIFIC_PAIRED_BAND")
    lo, hi = map(rational, band)
    require(lo <= hi, "SCIENTIFIC_PAIRED_BAND")
    return lo, hi


def _registered(raw, rule, assessment):
    require(address(rule) and raw_digest(raw) == rule, "SCIENTIFIC_PAIRED_RULE")
    plan = _object(raw)
    _shape(plan, "format assessment independence alpha units metrics contrasts", "SCIENTIFIC_PAIRED_PLAN")
    require(plan["format"] == PLAN and plan["assessment"] == assessment and address(assessment)
            and address(plan["independence"]), "SCIENTIFIC_PAIRED_ASSESSMENT")
    units, metrics, contrasts = (plan[name] for name in ("units", "metrics", "contrasts"))
    require(type(units) is list and 1 <= len(units) <= 4096 and type(metrics) is dict and 1 <= len(metrics) <= 64
            and type(contrasts) is list and 1 <= len(contrasts) <= 128, "SCIENTIFIC_PAIRED_PLAN")
    alpha = rational(plan["alpha"])
    require(0 < alpha < 1, "SCIENTIFIC_PAIRED_ALPHA")
    roster = {}
    for row in units:
        _shape(row, "unit support cohort weight", "SCIENTIFIC_PAIRED_UNIT")
        unit = row["unit"]
        require(address(unit) and unit not in roster and address(row["support"]) and label(row["cohort"])
                and rational(row["weight"]) > 0, "SCIENTIFIC_PAIRED_UNIT")
        roster[unit] = row
    for name, metric in metrics.items():
        _shape(metric, "kind orientation unit support quantities basis", "SCIENTIFIC_PAIRED_METRIC")
        require(label(name) and metric["kind"] in KINDS and metric["orientation"] in {"minimize", "maximize"}
                and label(metric["unit"]) and address(metric["support"]) and address(metric["basis"]),
                "SCIENTIFIC_PAIRED_METRIC")
        _band(metric["quantities"])
    choices, aliases, spent = set(), set(), Q(0)
    for row in contrasts:
        _shape(row, "id generation comparison cohort metric alpha beta margin power_gap max_width minimum_units",
               "SCIENTIFIC_PAIRED_CONTRAST")
        require(label(row["id"]) and row["id"] not in aliases and type(row["generation"]) is int
                and row["generation"] in (1, 2) and row["comparison"] in COMPARISONS and row["metric"] in metrics
                and any(unit["cohort"] == row["cohort"] for unit in roster.values()),
                "SCIENTIFIC_PAIRED_CONTRAST")
        key = tuple(row[name] for name in ("generation", "comparison", "cohort", "metric"))
        require(key not in choices, "SCIENTIFIC_PAIRED_DUPLICATE_CONTRAST")
        aliases.add(row["id"])
        choices.add(key)
        piece = rational(row["alpha"])
        require(0 < piece < 1 and 0 < rational(row["beta"]) < 1 and rational(row["power_gap"]) > 0
                and rational(row["max_width"]) >= 0 and type(row["minimum_units"]) is int
                and 2 <= row["minimum_units"] <= 4096, "SCIENTIFIC_PAIRED_CONTRAST")
        spent += piece
    require(spent <= alpha, "SCIENTIFIC_PAIRED_ALPHA")
    return plan, roster, spent


def _assessed(row, load, opened, roster, metrics, budget):
    if row["status"] != "MEASURED":
        return {}
    try:
        raw = load(row["result"])
    except FileNotFoundError:
        return {}
    if raw is None:
        return {}
    require(type(raw) is bytes and raw_digest(raw) == row["result"], "SCIENTIFIC_PAIRED_SCORE_ORIGINAL")
    packet = _object(raw)
    _shape(packet, "format token rule assessment model units", "SCIENTIFIC_PAIRED_SCORE")
    require((packet["format"], packet["token"], packet["rule"], packet["assessment"], packet["model"]) ==
            (SCORE, row["token"], opened["rule"], opened["assessment"], row["model"]),
            "SCIENTIFIC_PAIRED_SCORE_SCOPE")
    by_unit = packet["units"]
    require(type(by_unit) is dict and by_unit.keys() <= roster.keys(), "SCIENTIFIC_PAIRED_SCORE_UNIT")
    result = {}
    for ident, reading in by_unit.items():
        _shape(reading, "support endpoints", "SCIENTIFIC_PAIRED_SCORE_UNIT")
        value = reading["endpoints"]
        require(reading["support"] == roster[ident]["support"] and type(value) is dict and value.keys() <= metrics.keys(),
                "SCIENTIFIC_PAIRED_SCORE_SUPPORT")
        result[ident] = {}
        for name, band in value.items():
            budget.tick()
            lo, hi = _band(band)
            acceptable_lo, acceptable_hi = _band(metrics[name]["quantities"])
            require(acceptable_lo <= lo <= hi <= acceptable_hi, "SCIENTIFIC_PAIRED_SCORE_RANGE")
            result[ident][name] = lo, hi
    return result


def _arms(which, generation):
    comparisons = {
        "successive": ((generation, "C"), (1, "unchanged") if generation == 1 else (1, "C")),
        "directed_veto": ((generation, "C"), (generation, "B")),
        "directed_ordinary": ((generation, "C"), (generation, "A")),
        "model_only": ((generation, "physics"), (generation, "unchanged")),
        "warning_only": ((generation, "warning"), (generation, "unchanged")),
        "procedure_only": ((generation, "procedure"), (generation, "unchanged")),
        "permuted": ((generation, "C"), (generation, "permuted")),
    }
    return comparisons[which]


def _contrast(rule, roster, plan, seeds, rows, measurements, budget):
    metric, cohort = rule["metric"], rule["cohort"]
    definition = plan["metrics"][metric]
    lo, hi = _band(definition["quantities"])
    width = hi - lo
    selected = {name: unit for name, unit in roster.items() if unit["cohort"] == cohort}
    weight = sum((rational(unit["weight"]) for unit in selected.values()), Q(0))
    left, right = _arms(rule["comparison"], rule["generation"])
    runs = [(seed, rows[(seed, *left)], rows[(seed, *right)]) for seed in seeds]
    points = []
    for key, unit in selected.items():
        total_low = total_high = Q(0)
        for seed, better, worse in runs:
            a = measurements[better["token"]].get(key, {}).get(metric)
            b = measurements[worse["token"]].get(key, {}).get(metric)
            if a is None or b is None:
                value = None
                break
            if definition["orientation"] == "minimize":
                a, b = b, a
            total_low = budget.fraction(total_low + a[0] - b[1])
            total_high = budget.fraction(total_high + a[1] - b[0])
        else:
            # Candidate seeds see the same independent scientific unit. They are repeated measures.
            value = total_low / len(seeds), total_high / len(seeds)
        points.append(Unit(key, rational(unit["weight"]) / weight, (-width, width), value))
    changed = {kind: any(a[kind] != b[kind] for _, a, b in runs) for kind in ("model", "procedure")}
    scored = paired_effect(points, design=digest(rule), independence=plan["independence"],
                           effect_margin=rational(rule["margin"]), alpha=rational(rule["alpha"]),
                           beta=rational(rule["beta"]), power_gap=rational(rule["power_gap"]),
                           maximum_observation_width=rational(rule["max_width"]), minimum_units=rule["minimum_units"],
                           budget=budget)
    return {"rule": rule, "kind": definition["kind"], "unit": definition["unit"], "change_scope": changed,
            "score": scored, "protected_pair_subjects": [{"seed": seed, "candidate": a["result"], "control": b["result"]}
                                                        for seed, a, b in runs]}


def assess_opened(opened, raw_plan, *, read_score, budget=None):
    """Compute scope-limited effects after the ordinary independent table release.

    The host caller supplies the result of Adjudication.close and an authorized
    reader for exact sealed score artifacts. It is not a held-original reader.
    """
    require(type(opened) is dict and address(opened.get("sealed")) and address(opened.get("opening"))
            and callable(read_score), "SCIENTIFIC_PAIRED_OPENING")
    plan, roster, spent = _registered(raw_plan, opened["rule"], opened["assessment"])
    budget = Budget() if budget is None else budget
    subjects = opened["rows"]
    require(type(subjects) is list and subjects and len(subjects) <= 4096, "SCIENTIFIC_PAIRED_TABLE")
    rows = {(row["seed"], row["generation"], row["arm"]): row for row in subjects}
    require(len(rows) == len(subjects) and len({r["token"] for r in subjects}) == len(subjects)
            and all(all(address(row[key]) for key in ("token", "model", "procedure", "result")) for row in subjects),
            "SCIENTIFIC_PAIRED_TABLE")
    seeds = sorted({row["seed"] for row in subjects})
    needed = {(seed, *entry) for seed in seeds for rule in plan["contrasts"]
              for entry in _arms(rule["comparison"], rule["generation"])}
    require(needed <= rows.keys(), "SCIENTIFIC_PAIRED_INCOMPLETE_TABLE")
    live = [row for key, row in rows.items() if key in needed]
    measurements = {row["token"]: _assessed(row, read_score, opened, roster, plan["metrics"], budget) for row in live}
    results = [_contrast(rule, roster, plan, seeds, rows, measurements, budget) for rule in plan["contrasts"]]
    science = [row for row in results if row["kind"] in ("physical", "skill")
               and row["rule"]["comparison"] in ("successive", "directed_veto", "directed_ordinary")]
    needed_effects = {(g, c, m) for g in (1, 2)
                      for c in ("successive", "directed_veto", "directed_ordinary") for m in ("physical", "skill")}
    observed_effects = {(r["rule"]["generation"], r["rule"]["comparison"], r["kind"]) for r in science}
    complete = needed_effects <= observed_effects and {r["kind"] for r in results} == KINDS
    gains = (complete and all(row["score"]["disposition"] == "CONDITIONAL_EXCEEDS_MARGIN" for row in results)
             and all(row["change_scope"] == {"model": True, "procedure": False} for row in science))
    body = {"format": RESULT, "opening": opened["opening"], "signed_table": opened["sealed"],
            "plan": opened["rule"], "assessment": opened["assessment"], "independence": plan["independence"],
            "alpha": plan["alpha"], "allocated": format_q(spent), "results": results,
            "complete_contrast_family": complete, "successive_model_effects_supported_conditionally": gains,
            "improvement": "CONDITIONAL_SCIENTIFIC_CONTRASTS" if gains else "INCONCLUSIVE",
            "checkpoint_learning_established": False, "operational_release_authorized": False,
            "scientific_validation_established": False}
    return {**body, "identity": digest(body)}
