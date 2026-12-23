"""Execute and compare two declared observation transforms on the same decision cases."""
from fractions import Fraction

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q, rational
from ..policy import identification_reward as reward
from . import decision_transfer

FORMAT = "scicert-decision-observation-harness/1"
RULE = "executed-decision-harness-factorial/v1"
HARNESS_NAMES = ("reference", "alternate")


def validate(p):
    from .identification_promotion import TREE
    spec = p["decision_harnesses"]
    code = "DECISION_HARNESS_PLAN"
    require("decision_transfer" in p and p.get("decision_scoring", {}).get("rule") == TREE and type(spec) is dict
            and set(spec) == {"rule", *HARNESS_NAMES, "minimum_alternate_mean_utility_gain", "maximum_alternate_mean_brier_increase"}
            and spec["rule"] == RULE, code)
    for name in HARNESS_NAMES:
        reward._digest(spec[name])
    require(spec["reference"] == p["harness_digest"] and spec["reference"] != spec["alternate"]
            and 0 <= rational(spec["minimum_alternate_mean_utility_gain"], 128) <= 1
            and -1 <= rational(spec["maximum_alternate_mean_brier_increase"], 128) <= 1, code)
    public = {spec[k] for k in HARNESS_NAMES}
    for row in p["decision_scoring"]["cases"]:
        originals = row["protected_json"]
        require(public.isdisjoint(originals) and public.isdisjoint(originals.values()), "PROMOTION_IDENTIFICATION_REUSE")


def load(spec, features, files):
    """Open the exact signed harnesses and return their executable rational coefficients."""
    require(type(files) is dict, "DECISION_HARNESS_ORIGINAL")
    result = {}
    identity = {f: (Fraction(0), {f: Fraction(1)}) for f in features}
    for name in HARNESS_NAMES:
        pin = spec[name]
        raw = files.get(pin)
        require(type(raw) is bytes and 0 < len(raw) <= 524288 and raw_digest(raw) == pin, "DECISION_HARNESS_ORIGINAL")
        doc = decode(raw, reward.LIMITS)
        require(canonical(doc, reward.LIMITS) == raw and type(doc) is dict and set(doc) == {"format", "features", "transforms"}
                and doc["format"] == FORMAT and doc["features"] == features and type(doc["transforms"]) is dict
                and doc["transforms"].keys() == identity.keys(), "DECISION_HARNESS_DESCRIPTOR")
        affine = {}
        for dest in features:
            eq = doc["transforms"][dest]
            require(type(eq) is dict and set(eq) == {"terms", "offset"} and type(eq["terms"]) is dict
                    and eq["terms"].keys() <= identity.keys(), "DECISION_HARNESS_TRANSFORM")
            terms = {k: rational(v, 256) for k, v in eq["terms"].items()}
            require(all(terms.values()), "DECISION_HARNESS_TRANSFORM")
            affine[dest] = rational(eq["offset"], 256), terms
        require((affine == identity) == (name == "reference"), "DECISION_HARNESS_DISTINCT_LAWS")
        result[name] = affine
    return result


def _bounded(q):
    require(max(q.numerator.bit_length(), q.denominator.bit_length()) <= 2048, "DECISION_HARNESS_PRECISION")
    return q


def apply(affine, inputs):
    features, menu = inputs
    transformed = {}
    for dest, (value, terms) in affine.items():
        for src, coefficient in terms.items():
            value = _bounded(value + _bounded(coefficient * features[src]))
        transformed[dest] = value
    return transformed, menu


def assess(p, reference, alternate, *, full_protocol=None):
    """Compare checkpoint effects and the change in those effects under the second harness."""
    means = {}
    rows, changed = [], {}
    worst_drop = Fraction()
    for left, right in zip(reference["cases"], alternate["cases"], strict=True):
        require(left["case"] == right["case"], "DECISION_HARNESS_COVERAGE")
        row = {"case": left["case"]}
        for arm in ("baseline", "candidate"):
            for harness, scored in (("reference", left), ("alternate", right)):
                key = arm + "_" + harness
                row[key] = scored[arm + "_utility"]
                means[key] = _bounded(means.get(key, Fraction()) + rational(row[key], 2048))
        worst_drop = max(worst_drop, rational(row["baseline_alternate"], 2048) - rational(row["candidate_alternate"], 2048))
        changed[left["case"]] = {"features": right["changed_features"],
                                  "changed_predictions": [arm for arm in ("baseline", "candidate")
                                      if left[arm]["answer"] != right[arm]["answer"]
                                      or left[arm]["confidence"] != right[arm]["confidence"]]}
        rows.append(row)
    coverage = [{"levels": cell["levels"], "changed_input_cases": sum(bool(changed[c]["features"]) for c in cell["cases"]),
                 "case_count": len(cell["cases"])} for cell in p["decision_transfer"]["cells"]]
    means = {arm: _bounded(total / len(rows)) for arm, total in means.items()}
    br, cr = means["baseline_reference"], means["candidate_reference"]
    ba, ca = means["baseline_alternate"], means["candidate_alternate"]
    effects = {"checkpoint_gain_reference_harness": cr-br, "checkpoint_gain_alternate_harness": ca-ba,
               "harness_gain_baseline_checkpoint": ba-br, "harness_gain_candidate_checkpoint": ca-cr,
               "checkpoint_harness_interaction": (ca-ba)-(cr-br)}
    brier = decision_transfer._mean([rational(c["candidate_uncertainty_loss"], 2048) - rational(c["baseline_uncertainty_loss"], 2048)
                                     for c in alternate["cases"]])
    alt_cells = decision_transfer.assess_protocol(p if full_protocol is None else full_protocol, alternate["cases"])
    spec = p["decision_harnesses"]
    checks = {"alternate_utility_gain": ca-ba >= rational(spec["minimum_alternate_mean_utility_gain"], 128),
              "alternate_brier_increase": brier <= rational(spec["maximum_alternate_mean_brier_increase"], 128),
              "alternate_worst_case_utility_drop": worst_drop <= rational(p["maximum_case_utility_drop"], 128),
              "alternate_informative_success": alternate["meets_informative_fraction"],
              "alternate_beats_always_abstain": alternate["beats_always_abstain"],
              "alternate_transfer_cells": alt_cells["all_cells_meet_requirements"]}
    return {"reference": spec["reference"], "alternate": spec["alternate"], "rows": rows,
            "observed_harness_changes": {"cases": changed, "cells": coverage,
                "input_changed_in_every_cell": all(c["changed_input_cases"] > 0 for c in coverage)},
            "effects": {k: format_q(_bounded(v)) for k, v in effects.items()},
            "alternate_summary": {**alternate, "mean_utility_gain": format_q(ca-ba), "mean_brier_increase": format_q(_bounded(brier)),
                                  "worst_case_utility_drop": format_q(_bounded(worst_drop))},
            "alternate_transfer": alt_cells, "checks": checks, "alternate_requirements_met": all(checks.values())}
