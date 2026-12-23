"""Exact global calibration for a fixed search under a finite joint count law."""

from collections import Counter
from fractions import Fraction

from scicert.numerics.rational import format_q

from ._inference import exact, fields, identifier, positive, protocol, require


def _cell(row):
    mass = row["mass"]
    fields(mass, "value unit", "mass quantity")
    energy = exact(mass["value"], "mass energy")
    require(mass["unit"] == "GeV" and energy > 0, "positive rest energy in GeV")
    return identifier(row["channel"]), energy


def _count(value):
    require(type(value) is int and 0 <= value <= 10**9, "event count")
    return value


def _observations(model, rows):
    fields(model, "kind convention bins", "likelihood model")
    require(model["kind"] == "finite-joint-count-law"
            and model["convention"] == "rest-energy-mc2", "likelihood or mass convention")
    bins = model["bins"]
    require(type(bins) is list and 1 <= len(bins) <= 32, "search roster")
    require(type(rows) is list and len(rows) == len(bins), "complete search")
    seen, observed, background = set(), [], []
    for cell, row in zip(bins, rows):
        fields(cell, "channel mass", "registered bin")
        fields(row, "channel mass count background", "count row")
        key = _cell(cell)
        require(key not in seen and _cell(row) == key, "unique ordered bins")
        seen.add(key)
        observed.append(_count(row["count"]))
        background.append(exact(row["background"], "background"))
    return tuple(observed), background


def _calibrate(law, observed, background, alpha, budget):
    require(type(law) is list and 1 <= len(law) <= budget, "null support size")
    weights = {}
    for atom in law:
        fields(atom, "counts weight", "joint atom")
        vector = atom["counts"]
        require(type(vector) is list and len(vector) == len(observed), "joint count dimension")
        outcome = tuple(_count(count) for count in vector)
        require(outcome not in weights, "duplicate null outcome")
        weights[outcome] = positive(atom["weight"], 10**9, "null atom weight")
    total = sum(weights.values())
    for i, mean in enumerate(background):
        require(sum(row[i] * w for row, w in weights.items()) == mean * total,
                "background inconsistent with joint null mean")

    def excess(row):
        return [count - mean for count, mean in zip(row, background)]

    observed_scores = excess(observed)
    peak = max(observed_scores)
    winners = [i for i, score in enumerate(observed_scores) if score == peak]
    # A single draw supplies the whole search vector, preserving its dependence.
    # Inclusive upper tails retain every tie, including a tie at the cutoff.
    scores = Counter()
    for row, weight in weights.items():
        scores[max(excess(row))] += weight
    global_mass = sum(w for score, w in scores.items() if score >= peak)
    cumulative, rejection_mass = 0, 0
    for score in sorted(scores, reverse=True):
        cumulative += scores[score]
        if score > 0 and cumulative <= alpha * total:
            rejection_mass = cumulative
    return {
        "search_size": len(observed),
        "joint_support_size": len(weights),
        "peak_count_minus_background": format_q(peak),
        "peak_indices_zero_based": winners,
        "local_upper_tails_at_peaks": [
            format_q(Fraction(sum(w for row, w in weights.items() if row[i] >= observed[i]), total))
            for i in winners
        ],
        "global_upper_tail": format_q(Fraction(global_mass, total)),
        "risk_budget": format_q(alpha),
        "null_rejection_probability": format_q(Fraction(rejection_mass, total)),
        "tail_arithmetic_error": "0/1",
        "positive_excess": peak > 0,
        "tail_within_budget": global_mass <= alpha * total,
    }


def evaluate(inputs):
    fields(inputs, "counts likelihood_model discovery_method counting_operator assurance_plan protocol",
           "search inputs")
    selected, alpha = protocol(inputs, ["calibrated_tail", "excess_support"],
                               "detector_errors null_and_alternative background_and_selection_assumptions "
                               "resource_limits null_sampling_law global_tail_statement")
    require(inputs["counting_operator"] == "identity" and selected["detector_errors"] == "none",
            "counting observation model")
    require(inputs["discovery_method"] == "maximum-count-minus-background"
            and selected["global_tail_statement"] == "inclusive-global-tail-at-most-risk-budget"
            and selected["null_and_alternative"] == "specified-joint-null-vs-positive-excess-in-any-bin",
            "statistical target or method")
    assumptions = selected["background_and_selection_assumptions"]
    require(assumptions == [
        "known-joint-law", "no-fitted-nuisance", "fixed-search-roster", "one-complete-scan",
    ], "background or selection assumptions")
    limits = selected["resource_limits"]
    fields(limits, "max_outcomes", "search resources")
    budget = positive(limits["max_outcomes"], 1024, "null support budget")
    observed, background = _observations(inputs["likelihood_model"], inputs["counts"])
    evidence = _calibrate(selected["null_sampling_law"], observed, background, alpha, budget)
    within = evidence["tail_within_budget"]
    return {
        "calibrated_tail": {
            "decision": "SUPPORTED" if within else "REFUTED",
            "evidence": evidence,
            "assumptions": list(assumptions),
            "limits": ["Observed synthetic tail under the supplied joint law.",
                       "No posterior probability of the null or expected sensitivity."],
        },
        "excess_support": {
            "decision": "SUPPORTED" if within and evidence["positive_excess"] else "INCONCLUSIVE",
            "evidence": {"global_upper_tail": evidence["global_upper_tail"],
                         "risk_budget": evidence["risk_budget"], "positive_excess": evidence["positive_excess"]},
            "assumptions": list(assumptions) + ["error-free counts"],
            "limits": ["Only a synthetic search-scoped excess. Detector validity and physical identity are open."],
        },
    }
