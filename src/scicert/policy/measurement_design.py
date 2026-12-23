"""Finite expected value of sample information under explicit host-adopted inputs.

The supplied prior is already conditional on the retained world class. Each
design supplies a full joint predictive distribution over its ordered outcome
tuples given each retained world. No posterior probabilities are inferred
from interval compatibility, and no product of sensor marginals is assumed.
"""
from fractions import Fraction

from ..core.codec import raw_digest
from ..core.errors import require
from ..numerics.rational import format_q, rational
from .identification_reward import _digest, _facts, _fields, _read, _text

POLICY = "scicert-finite-measurement-design-policy/1"
ANSWER = "scicert-finite-measurement-design-answer/1"
NO_TEST = "no-measurement"
NO_ACTION = "do-nothing"


def _q(text):
    return rational(text, 96)


def _bounded(value):
    require(max(abs(value.numerator).bit_length(), value.denominator.bit_length()) <= 4096,
            "ARITHMETIC_LIMIT")
    return value


def _sum(values):
    total = Fraction(0)
    for value in values:
        total = _bounded(total + value)
    return total


def _labels(values, maximum):
    return (type(values) is list and 1 <= len(values) <= maximum and all(_text(k) for k in values)
            and len(values) == len(set(values)))


def _scope(task, policy, candidate):
    return {"format": "scicert-finite-measurement-design-result/1", "task": raw_digest(task),
            "design_policy": raw_digest(policy), "candidate": raw_digest(candidate),
            "basis": "host-adopted conditional prior, joint predictive laws and decision utilities",
            "world_probabilities_established_by_measurements": False, "empirical_likelihood_established": False,
            "scientific_qualification_established": False, "training_credit_granted": False,
            "promotion_authorized": False}


def _abstain(scope, reason):
    return {**scope, "status": "ABSTAIN", "reason": reason, "utility": None,
            "recommended_design": None, "outcome_dependent_actions": None}


def _evidence(key, evidence):
    _digest(key)
    raw = evidence.get(key)
    require(raw is None or (type(raw) is bytes and raw and raw_digest(raw) == key),
            "MEASUREMENT_DESIGN_EVIDENCE_BINDING")
    return raw


def _decision(weights, utilities, actions):
    # Stable priority resolves ties, with the no-action option always first.
    scores = [_sum(weights[w] * utilities[a][w] for w in weights) for a in actions]
    pos = max(range(len(scores)), key=scores.__getitem__)
    return actions[pos], scores[pos]


def _design(design, *, worlds, prior, utilities, actions, baseline, oracle):
    _fields(design, ("format", "name", "basis", "sensors", "outcomes", "joint_likelihood",
                     "cost", "delay", "delay_unit", "delay_cost_per_unit"), "MEASUREMENT_DESIGN_FIELDS")
    require(design["format"] == "scicert-joint-measurement-design/1"
            and _text(design["name"]) and design["name"] != NO_TEST
            and _labels(design["sensors"], 8) and _text(design["delay_unit"]), "MEASUREMENT_DESIGN_SCHEMA")
    _digest(design["basis"])
    outcomes = design["outcomes"]
    require(type(outcomes) is list and 1 <= len(outcomes) <= 32 and
            all(type(xs) is list and len(xs) == len(design["sensors"]) and all(_text(x) for x in xs)
                for xs in outcomes) and len({tuple(xs) for xs in outcomes}) == len(outcomes),
            "MEASUREMENT_DESIGN_JOINT_OUTCOMES")
    matrix = design["joint_likelihood"]
    require(type(matrix) is dict and set(matrix) == set(worlds), "MEASUREMENT_DESIGN_LIKELIHOOD_WORLDS")
    likelihood = {}
    for w, row in matrix.items():
        require(type(row) is list and len(row) == len(outcomes), "MEASUREMENT_DESIGN_JOINT_LIKELIHOOD")
        values = tuple(_q(p) for p in row)
        require(all(0 <= p <= 1 for p in values) and _sum(values) == 1, "MEASUREMENT_DESIGN_PROBABILITIES")
        likelihood[w] = values
    cost, delay, rate = map(_q, (design["cost"], design["delay"], design["delay_cost_per_unit"]))
    require(min(cost, delay, rate) >= 0, "MEASUREMENT_DESIGN_COST")
    cost_with_delay = _bounded(cost + delay * rate)
    conditional, after = [], Fraction(0)
    for index, outcome in enumerate(outcomes):
        joint = {w: _bounded(prior[w] * likelihood[w][index]) for w in worlds}
        p = _sum(joint.values())
        entry = {"outcome": outcome, "probability": format_q(p), "action": None,
                 "posterior": None, "conditional_expected_utility": None}
        if p:
            chosen, joint_payoff = _decision(joint, utilities, actions)
            after = _bounded(after + joint_payoff)
            entry.update(action=chosen, posterior={w: format_q(_bounded(v / p)) for w, v in joint.items()},
                         conditional_expected_utility=format_q(_bounded(joint_payoff / p)))
        conditional.append(entry)
    gross = _bounded(after - baseline)
    net = _bounded(gross - cost_with_delay)
    require(gross >= 0 and oracle >= after, "MEASUREMENT_DESIGN_DOMINANCE")
    return {"name": design["name"], "basis": design["basis"], "sensors": design["sensors"],
            "joint_outcomes": conditional, "expected_utility_before": format_q(baseline),
            "expected_utility_after_observation": format_q(after),
            "expected_utility_after_cost": format_q(_bounded(after - cost_with_delay)),
            "gross_information_value": format_q(gross), "measurement_cost": format_q(cost),
            "delay": format_q(delay), "delay_unit": design["delay_unit"], "delay_cost": format_q(delay * rate),
            "net_information_value": format_q(net),
            "bayes_regret_before": format_q(_bounded(oracle - baseline)),
            "bayes_regret_after_observation": format_q(_bounded(oracle - after)),
            "bayes_regret_after_cost": format_q(_bounded(oracle - after + cost_with_delay))}, net


def evaluate(candidate, *, task, references, design_policy, design_evidence):
    """Value and compare a candidate's proposed design without paying a scientific reward."""
    c, t, policy = _read(candidate), _read(task), _read(design_policy)
    _fields(c, ("format", "task", "design_policy", "design"), "MEASUREMENT_DESIGN_ANSWER")
    _fields(policy, ("format", "task", "conditional_prior", "prior_basis", "actions", "utility_unit",
                     "decision_utilities", "utility_basis", "designs"), "MEASUREMENT_DESIGN_POLICY")
    require(c["format"] == ANSWER and c["task"] == raw_digest(task) and c["design_policy"] == raw_digest(design_policy)
            and policy["format"] == POLICY and policy["task"] == raw_digest(task) and _text(c["design"]),
            "MEASUREMENT_DESIGN_TASK_BINDING")
    _fields(t, ("format", "task_id", "kind", "target_id", "target_coordinate", "reference_digest", "prior_worlds",
                "prior_support", "maximum_useful_width", "tested_world", "universal_interval", "rewards"),
            "IDENTIFICATION_REWARD_TASK_FIELDS")
    require(t["format"] == "scicert-identification-decision-task/1" and t["kind"] == "estimate" and
            _text(t["task_id"]) and t["tested_world"] is None and t["universal_interval"] is None and
            _labels(t["prior_worlds"], 32) and len(t["prior_worlds"]) >= 2 and
            t["prior_worlds"] == sorted(t["prior_worlds"]),
            "MEASUREMENT_DESIGN_IDENTIFICATION_TASK")
    require(all(type(items) is dict and len(items) <= limit and all(type(v) is bytes for v in items.values())
                for items, limit in ((references, 129), (design_evidence, 128))) and
            sum(map(len, references.values())) + sum(map(len, design_evidence.values())) <= 8_000_000,
            "MEASUREMENT_DESIGN_REFERENCE_BUDGET")
    fact, _, obs = _facts(t, references)
    require(set(references) == {t["reference_digest"], *obs, *fact.get("simulation_digests", ())},
            "IDENTIFICATION_REWARD_UNEXPECTED_REFERENCE")
    worlds = fact["retained_worlds"]
    scope = {**_scope(task, design_policy, candidate), "retained_worlds": worlds,
             "measurement_digests": sorted(obs), "reference_digest": t["reference_digest"]}
    if "simulation_digests" in fact:
        scope["simulation_digests"] = fact["simulation_digests"]
    if fact.get("result_kind") == "outer-enclosure":
        scope["possibly_retained_worlds"] = scope.pop("retained_worlds")
        scope["result_kind"] = fact["result_kind"]
        return _abstain(scope, "REFERENCE_TARGETS_OUTER_ENCLOSURE")
    if not worlds:
        return _abstain(scope, "OBSERVATIONS_EXCLUDE_ALL_DECLARED_WORLDS")
    require(_text(policy["utility_unit"]) and _labels(policy["actions"], 16) and policy["actions"][0] == NO_ACTION,
            "MEASUREMENT_DESIGN_ACTIONS")
    actions = policy["actions"]
    require(type(policy["conditional_prior"]) is dict and set(policy["conditional_prior"]) == set(worlds),
            "MEASUREMENT_DESIGN_CONDITIONAL_PRIOR")
    prior = {w: _q(policy["conditional_prior"][w]) for w in worlds}
    require(all(p >= 0 for p in prior.values()) and _sum(prior.values()) == 1,
            "MEASUREMENT_DESIGN_CONDITIONAL_PRIOR")
    payoffs = policy["decision_utilities"]
    require(type(payoffs) is dict and set(payoffs) == set(actions) and all(
        type(row) is dict and set(row) == set(worlds) for row in payoffs.values()), "MEASUREMENT_DESIGN_UTILITIES")
    utilities = {a: {w: _q(row[w]) for w in worlds} for a, row in payoffs.items()}
    baseline_action, baseline = _decision(prior, utilities, actions)
    oracle = _sum(prior[w] * max(utilities[a][w] for a in actions) for w in worlds)
    scope.update(utility_unit=policy["utility_unit"], baseline_action=baseline_action,
                 expected_utility_without_measurement=format_q(baseline), expected_utility_with_perfect_information=format_q(oracle), conditional_prior=policy["conditional_prior"])
    declared = policy["designs"]
    require(type(declared) is dict and 1 <= len(declared) <= 16 and all(_text(k) and k != NO_TEST for k in declared),
            "MEASUREMENT_DESIGN_INVENTORY")
    if c["design"] != NO_TEST and c["design"] not in declared:
        return _abstain(scope, "PROPOSAL_OUTSIDE_ADOPTED_DESIGNS")
    for key in (policy["prior_basis"], policy["utility_basis"], *declared.values()):
        _digest(key)
    required = {policy["prior_basis"], policy["utility_basis"], *declared.values()}
    for key in required:
        if _evidence(key, design_evidence) is None:
            return _abstain(scope, "DESIGN_EVIDENCE_UNAVAILABLE")
    outputs, scores = {}, {NO_TEST: Fraction(0)}
    basis = set()
    for name, key in declared.items():
        spec = _read(design_evidence[key])
        require(type(spec) is dict and spec.get("name") == name, "MEASUREMENT_DESIGN_BINDING")
        support = spec.get("basis")
        if _evidence(support, design_evidence) is None:
            return _abstain(scope, "DESIGN_EVIDENCE_UNAVAILABLE")
        basis.add(support)
        outputs[name], scores[name] = _design(spec, worlds=worlds, prior=prior, utilities=utilities,
                                              actions=actions, baseline=baseline, oracle=oracle)
    require(required | basis == set(design_evidence), "MEASUREMENT_DESIGN_UNEXPECTED_EVIDENCE")
    # No measurement wins value ties; equal priced designs break ties by name,
    # independent of object member order in the raw policy JSON.
    preferred = [NO_TEST, *sorted(declared)]
    best = max(preferred, key=scores.__getitem__)
    chosen = c["design"]
    return {**scope, "status": "SCORED", "designs": outputs, "utility": format_q(scores[chosen]),
            "proposed_design": chosen, "recommended_design": best,
            "optimal_designs": [k for k in preferred if scores[k] == scores[best]],
            "do_nothing_net_value": "0/1", "outcome_dependent_actions": chosen != NO_TEST,
            "support_digests": sorted(required | basis), "support_also_used_in_existing_reference": sorted((required | basis) & set(references)), "independence_between_measurements_assumed": False}
