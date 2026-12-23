"""Reconcile released paired statistics with the signed scientific decision journal."""

from dataclasses import dataclass

from ..core.codec import canonical, decode, digest, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q, rational
from .bounded_paired_effect import FORMAT as EFFECT
from .resources import address, label, natural
from .scientific_paired_bounds import KINDS, RESULT as PAIRED, _registered

_PREFIX = "SCIENTIFIC_DECISION_MATCHED_"


@dataclass(frozen=True)
class Matched:
    assessment: str
    independence: str
    # (charter constraint, registered contrast ID, signed ticks per metric unit)
    guards: tuple[tuple[str, str, int], ...]

    def statement(self, limits):
        require(address(self.assessment) and address(self.independence)
                and type(self.guards) is tuple and len(self.guards) == len(limits)
                and all(type(row) is tuple and len(row) == 3 for row in self.guards)
                and all(label(name) and label(contrast) and natural(scale) and scale > 0
                        for name, contrast, scale in self.guards)
                and {name for name, _, _ in self.guards} == limits.keys()
                and len({contrast for _, contrast, _ in self.guards}) == len(limits), _PREFIX + "ENROLLMENT")
        return {"assessment": self.assessment, "independence": self.independence,
                "guards": [list(guard) for guard in self.guards]}


def _digest_body(document, schema):
    require(type(document) is dict and document.get("format") == schema
            and document.get("identity") == digest({k: v for k, v in document.items() if k != "identity"}),
            _PREFIX + "ORIGINAL_IDENTITY")


def _range(value):
    require(type(value) is list and len(value) == 2, _PREFIX + "EFFECT_BAND")
    lo, hi = map(rational, value)
    require(lo <= hi, _PREFIX + "EFFECT_BAND")
    return lo, hi


def _paired(raw, plan, roster, subject):
    require(type(raw) is bytes and 0 < len(raw) <= 16_000_000, _PREFIX + "PAIRED_REPORT")
    report = decode(raw)
    _digest_body(report, PAIRED)
    require(canonical(report) == raw and report["plan"] == subject["rule"] and report["assessment"] == subject["matched"]["assessment"]
            and report["independence"] == subject["matched"]["independence"] and report["alpha"] == plan["alpha"]
            and report.get("checkpoint_learning_established") is False
            and report.get("operational_release_authorized") is False
            and report.get("scientific_validation_established") is False
            and all(map(address, (report["opening"], report["signed_table"]))), _PREFIX + "PAIRED_SCOPE")
    rows = report["results"]
    require(type(rows) is list and len(rows) == len(plan["contrasts"]), _PREFIX + "MATCHED_ROSTER")
    summaries, dependencies = [], {raw_digest(raw), report["identity"], report["opening"], report["signed_table"]}
    matched_seeds = None
    dependencies.update(unit["support"] for unit in roster.values())
    for row, rule in zip(rows, plan["contrasts"], strict=True):
        metric = plan["metrics"][rule["metric"]]
        require(type(row) is dict and row["rule"] == rule and row["kind"] == metric["kind"]
                and row["unit"] == metric["unit"], _PREFIX + "MATCHED_ROSTER")
        score = row["score"]
        _digest_body(score, EFFECT)
        require(score["design"] == digest(rule) and score["independence_subject"] == subject["matched"]["independence"]
                and score["effect_margin"] == rule["margin"] and score["alpha"] == rule["alpha"]
                and score["beta"] == rule["beta"] and score["minimum_units"] == rule["minimum_units"]
                and score["maximum_observation_width"] == rule["max_width"] and score["power_gap"] == rule["power_gap"],
                _PREFIX + "MATCHED_RULE")
        change = row["change_scope"]
        require(type(change) is dict and change.keys() == {"model", "procedure"}
                and all(type(x) is bool for x in change.values()), _PREFIX + "MATCHED_SCOPE")
        expected_units = {pin for pin, unit in roster.items() if unit["cohort"] == rule["cohort"]}
        require(type(score["unit_count"]) is int and score["unit_count"] == len(expected_units), _PREFIX + "MATCHED_UNITS")
        pair_subjects = row["protected_pair_subjects"]
        require(type(pair_subjects) is list and 1 <= len(pair_subjects) <= 128, _PREFIX + "PAIR_SUBJECT")
        seeds = set()
        for pair in pair_subjects:
            require(type(pair) is dict and pair.keys() == {"seed", "candidate", "control"}
                    and natural(pair["seed"]) and all(map(address, (pair["candidate"], pair["control"])))
                    and pair["seed"] not in seeds, _PREFIX + "PAIR_SUBJECT")
            seeds.add(pair["seed"])
            dependencies.update({pair["candidate"], pair["control"]})
        if matched_seeds is None:
            matched_seeds = seeds
        require(matched_seeds == seeds, _PREFIX + "MATCHED_SEEDS")
        effect, band, disposition = score["observed_effect"], score["confidence"], score["disposition"]
        margin = rational(rule["margin"])
        if effect is not None:
            _range(effect)
        confidence = _range(band) if band is not None else None
        units = score["units"]
        require(type(units) is list and
                (not units if disposition == "INCONCLUSIVE_BUDGET" else
                 len(units) == len(expected_units) and {unit["unit"] for unit in units} == expected_units),
                _PREFIX + "MATCHED_UNITS")
        supported = {"CONDITIONAL_EXCEEDS_MARGIN", "CONDITIONAL_AT_OR_BELOW_MARGIN", "INCONCLUSIVE_MARGIN"}
        if disposition in supported:
            require(band is not None and effect is not None and not score["missing_units"]
                    and not score["units_exceeding_measurement_budget"], _PREFIX + "MATCHED_SUPPORT")
            require(score["prospective_power_supported"] is True, _PREFIX + "MATCHED_SUPPORT")
            low, high = confidence
            calculated = ("CONDITIONAL_EXCEEDS_MARGIN" if low > margin else "CONDITIONAL_AT_OR_BELOW_MARGIN"
                          if high <= margin else "INCONCLUSIVE_MARGIN")
            require(calculated == disposition, _PREFIX + "MATCHED_MARGIN")
        else:
            require(disposition in {"INCONCLUSIVE_BUDGET", "INCONCLUSIVE_MISSING_PAIR", "INCONCLUSIVE_OBSERVATION_WIDTH",
                                    "INCONCLUSIVE_PROSPECTIVE_POWER"},
                    _PREFIX + "MATCHED_DISPOSITION")
        summaries.append({"contrast": rule["id"], "comparison": rule["comparison"], "cohort": rule["cohort"],
                          "generation": rule["generation"], "kind": row["kind"], "unit": row["unit"],
                          "effect": effect, "confidence": band, "margin": rule["margin"],
                          "disposition": disposition,
                          "matched_units": sum(unit["effect"] is not None for unit in units)})
        dependencies.update({score["identity"], metric["support"], metric["basis"]})
    primary = {"successive", "directed_veto", "directed_ordinary"}
    effects = {(row["generation"], row["comparison"], row["kind"]) for row in summaries}
    required = {(step, comparison, kind) for step in (1, 2) for comparison in primary for kind in ("physical", "skill")}
    complete = required <= effects and {row["kind"] for row in summaries} == KINDS
    gained = (complete and all(row["disposition"] == "CONDITIONAL_EXCEEDS_MARGIN" for row in summaries)
              and all(row["change_scope"] == {"model": True, "procedure": False} for row in rows
                      if row["rule"]["comparison"] in primary and row["kind"] in {"physical", "skill"}))
    require(report["complete_contrast_family"] is complete
            and report["successive_model_effects_supported_conditionally"] is gained, _PREFIX + "MATCHED_OUTCOME")
    return report, summaries, dependencies


def reconcile(raw_plan, raw_result, charter):
    """Inspect only released derived originals. The independent reviewer still owns custody and science."""
    selected = charter["matched"]
    plan, roster, _ = _registered(raw_plan, charter["rule"], selected["assessment"])
    require(plan["independence"] == selected["independence"], _PREFIX + "INDEPENDENCE")
    report, summaries, deps = _paired(raw_result, plan, roster, charter)
    by_id = {row["contrast"]: row for row in summaries}
    constraints = {}
    for name, contrast, ticks in selected["guards"]:
        row = by_id.get(contrast)
        require(row is not None and row["kind"] in {"harm", "cost"}, _PREFIX + "GUARD")
        # The paired calculation orients every effect so a positive value is favorable.
        # Reversing both endpoints gives signed worsening in the charter's ticks.
        band = row["confidence"]
        determined = row["disposition"] in {"CONDITIONAL_EXCEEDS_MARGIN", "CONDITIONAL_AT_OR_BELOW_MARGIN", "INCONCLUSIVE_MARGIN"}
        converted = tuple(-value * ticks for value in reversed(_range(band))) if band is not None and determined else None
        limit = charter["limits"][name]
        status = ("OPEN" if converted is None else "EXCEEDS" if converted[0] > limit
                  else "WITHIN" if converted[1] <= limit else "OPEN")
        upper_ticks = None if converted is None else -(-converted[1].numerator // converted[1].denominator)
        constraints[name] = {"contrast": contrast, "unit": row["unit"], "limit": limit, "status": status,
                             "worst_ticks": upper_ticks, "band_ticks": None if converted is None else list(map(format_q, converted))}
    deps.update({charter["rule"], selected["assessment"], selected["independence"]})
    issues = []
    if not report["successive_model_effects_supported_conditionally"]:
        issues.append("MATCHED_SUPERIORITY_UNRESOLVED")
    if any(row["status"] == "OPEN" for row in constraints.values()):
        issues.append("MATCHED_REGRESSION_BOUND_UNRESOLVED")
    return {"paired_original": raw_digest(raw_result), "signed_table": report["signed_table"],
            "opening": report["opening"], "contrasts": summaries,
            "guards": constraints, "supported_issues": issues, "dependencies": sorted(deps)}
