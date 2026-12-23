"""Review a fixed weighted synthesis under one selected joint finite law."""

from fractions import Fraction

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.risk import union
from ..numerics.rational import format_q, rational
from ..packages.source_synthesis import _dependence_groups, _labels, _sources
from .geolean_handoff_common import LIMITS, fields, original_reader


REQUEST = "scicert-dependent-meta-analysis-request/1"
RESULT = "scicert-dependent-meta-analysis-review/1"
ESTIMAND = "scicert-meta-analysis-estimand/1"
CONDITIONING = "scicert-meta-analysis-conditioning/1"
JOINT_LAW = "scicert-meta-analysis-joint-finite-law/1"
EFFECT_REPORT = "scicert-meta-analysis-effect-report/1"
_CODE = "META_ANALYSIS"


def review_dependent_meta_analysis(request_raw, *, adopted_digest, originals, budget=None):
    """Derive the exact conditional enclosure and dependence-aware failure bounds."""
    budget = budget or Budget(LIMITS)
    limits = budget.limits
    require(type(request_raw) is bytes and raw_digest(request_raw) == adopted_digest, _CODE + "_REQUEST")
    request = fields(decode(request_raw, limits), (
        "format", "estimand_sha256", "law_sha256", "conditioning_sha256", "corpus_sha256",
        "included_topics", "groups", "maximum_risk", "minimum_effect",
    ), _CODE + "_REQUEST")
    require(request["format"] == REQUEST and _labels(request["included_topics"], 32, minimum=1), _CODE + "_REQUEST")
    read = original_reader(originals, {adopted_digest}, prefix=_CODE)
    estimand_pin, law_pin, conditioning_pin = (
        request[key] for key in ("estimand_sha256", "law_sha256", "conditioning_sha256")
    )

    def original(pin, expected, names, code):
        row = fields(decode(read(pin, limits.bytes), limits), ("format", *names), code)
        require(row["format"] == expected, code)
        return row

    def q(value):
        return budget.fraction(rational(value, 256))

    maximum, threshold = q(request["maximum_risk"]), q(request["minimum_effect"])
    require(0 <= maximum < 1, _CODE + "_RISK")
    scope = original(estimand_pin, ESTIMAND, ("quantity", "unit", "population", "window"), _CODE + "_ESTIMAND")
    require(all(type(scope[key]) is str and 0 < len(scope[key]) <= 256 and bool(scope[key].strip())
                for key in ("quantity", "unit", "population", "window")), _CODE + "_ESTIMAND")
    context = original(conditioning_pin, CONDITIONING, ("estimand_sha256", "label"), _CODE + "_CONDITIONING")
    require(context["estimand_sha256"] == estimand_pin and type(context["label"]) is str
            and 0 < len(context["label"]) <= 256 and bool(context["label"].strip()), _CODE + "_CONDITIONING")

    corpus = _sources(decode(read(request["corpus_sha256"], limits.bytes), limits))
    included = [name for name, row in corpus.items()
                if row["state"] == "current" and row["topic"] in request["included_topics"]]
    groups = _dependence_groups(corpus, included)
    selected = request["groups"]
    require(type(selected) is list and 0 < len(selected) == len(groups), _CODE + "_GROUPS")
    weights = []
    for group, spec in zip(groups, selected, strict=True):
        row = fields(spec, ("studies", "weight"), _CODE + "_GROUPS")
        require(row["studies"] == group, _CODE + "_GROUPS")
        weight = q(row["weight"])
        require(0 < weight <= 1, _CODE + "_WEIGHTS")
        weights.append(weight)
    require(budget.fraction(sum(weights)) == 1, _CODE + "_WEIGHTS")

    law = original(law_pin, JOINT_LAW, ("estimand_sha256", "conditioning_sha256", "groups", "scenarios"),
                   _CODE + "_JOINT_LAW")
    scenarios = law["scenarios"]
    require(law["estimand_sha256"] == estimand_pin and law["conditioning_sha256"] == conditioning_pin
            and law["groups"] == groups and type(scenarios) is list and 1 <= len(scenarios) <= 64,
            _CODE + "_JOINT_LAW")
    masses, effects = [], []
    for scenario in scenarios:
        row = fields(scenario, ("mass", "effects"), _CODE + "_SCENARIO")
        mass, vector = q(row["mass"]), row["effects"]
        require(0 < mass <= 1 and type(vector) is list and len(vector) == len(groups), _CODE + "_SCENARIO")
        masses.append(mass)
        effects.append(tuple(map(q, vector)))
    require(len(set(effects)) == len(effects) and budget.fraction(sum(masses)) == 1, _CODE + "_JOINT_LAW")

    atoms, failures, per_study, group_bounds = [], set(), {}, []
    for index, group in enumerate(groups):
        bands = []
        for name in group:
            pin = corpus[name]["document_sha256"]
            report = original(pin, EFFECT_REPORT, (
                "study", "estimand_sha256", "law_sha256", "lower", "upper", "numerical_error",
            ), _CODE + "_REPORT")
            require((report["study"], report["estimand_sha256"], report["law_sha256"])
                    == (name, estimand_pin, law_pin), _CODE + "_REPORT")
            lo, hi, radius = (q(report[key]) for key in ("lower", "upper", "numerical_error"))
            require(lo <= hi and radius >= 0, _CODE + "_ENCLOSURE")
            lo, hi = budget.fraction(lo - radius), budget.fraction(hi + radius)
            bands.append((lo, hi))
            bad = [k for k, vector in enumerate(effects) if not lo <= vector[index] <= hi]
            failures.update(bad)
            charge = budget.fraction(sum((masses[k] for k in bad), Fraction()))
            event = raw_digest(canonical({"law": law_pin, "scenario_indices": bad}, limits))
            atoms.append({"experiment": law_pin, "conditioning": conditioning_pin, "parameter_scope": estimand_pin,
                          "event": event, "delta": charge, "certificate": pin})
            per_study[name] = {
                "report_sha256": pin, "expanded_bounds": [format_q(lo), format_q(hi)],
                "numerical_error": format_q(radius), "failure_event_sha256": event,
                "failure_scenario_indices": bad, "failure_probability": format_q(charge),
                "contrary_to_minimum": hi < threshold,
            }
        group_bounds.append((min(lo for lo, _ in bands), max(hi for _, hi in bands)))

    risk, distinct = union(atoms, budget=budget)
    require(risk <= maximum, _CODE + "_RISK")
    lower, upper = (budget.fraction(sum(budget.fraction(weight * band[side])
                                       for weight, band in zip(weights, group_bounds, strict=True))) for side in (0, 1))
    pooled_values = [budget.fraction(sum(budget.fraction(weight * value)
                                         for weight, value in zip(weights, vector, strict=True))) for vector in effects]
    pooled_failure = budget.fraction(sum((mass for mass, value in zip(masses, pooled_values, strict=True)
                                          if not lower <= value <= upper), Fraction()))
    joint_failure = budget.fraction(sum((masses[k] for k in sorted(failures)), Fraction()))
    require(pooled_failure <= joint_failure <= risk, _CODE + "_RISK_ACCOUNTING")
    return {
        "format": RESULT, "request_sha256": adopted_digest,
        "originals": {key: request[key] for key in ("estimand_sha256", "law_sha256", "conditioning_sha256", "corpus_sha256")},
        "estimand": scope, "conditioning": context, "minimum_effect": format_q(threshold),
        "groups": [{**row, "expanded_hull": list(map(format_q, bounds))}
                   for row, bounds in zip(selected, group_bounds, strict=True)],
        "studies": per_study, "source_roster": list(corpus.values()), "included_topics": request["included_topics"],
        "exclusions": [{"study": key, "reason": row["state"] if row["state"] != "current" else "outside-topic"}
                       for key, row in corpus.items() if key not in included],
        "pooled_bounds": [format_q(lower), format_q(upper)],
        "conditional_decision": ("MEETS_MINIMUM" if lower >= threshold else
                                 "BELOW_MINIMUM" if upper < threshold else "STRADDLES_MINIMUM"),
        "distinct_failure_events": {row["event"]: format_q(row["delta"]) for row in distinct},
        "conditional_distinct_event_union_upper": format_q(risk),
        "conditional_simultaneous_report_failure": format_q(joint_failure),
        "conditional_pooled_enclosure_failure": format_q(pooled_failure),
        "scope": "fixed-reported-intervals-under-selected-joint-finite-law",
        "independence_assumed": False, "independent_sample_size_established": False,
        "prospective_selection_established": False, "empirical_law_established": False,
        "native_proof_established": False, "scientific_qualification_established": False,
    }
