"""Exact one-sided randomization test for a finite cluster-average survival effect."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, prod

from scicert.numerics.rational import format_q

from ._inference import fields, identifier, positive, protocol, require


def _observations(model, rows):
    fields(model, "allocation control intervention roster", "treatment model")
    require(model["allocation"] == "uniform-fixed-cluster-count"
            and model["control"] == "vehicle" and model["intervention"] == "active", "intervention")
    roster = model["roster"]
    require(type(roster) is list and 2 <= len(roster) <= 12, "cluster roster")
    enrollment, treated, sizes, survivors = {}, {}, {}, {}
    for cluster in roster:
        fields(cluster, "cluster_id subjects treated", "allocation")
        name = identifier(cluster["cluster_id"])
        members = cluster["subjects"]
        require(name not in treated and type(cluster["treated"]) is bool, "cluster allocation")
        require(type(members) is list and 1 <= len(members) <= 64, "cluster size")
        treated[name], sizes[name], survivors[name] = cluster["treated"], len(members), 0
        for member in members:
            require(identifier(member) not in enrollment, "repeated enrollment")
            enrollment[member] = name
    require(0 < sum(treated.values()) < len(roster), "treatment arms")
    require(type(rows) is list and len(rows) == len(enrollment), "complete follow-up")
    for row in rows:
        fields(row, "subject_id cluster_id treated survived", "trial row")
        name = identifier(row["cluster_id"])
        require(enrollment.pop(identifier(row["subject_id"]), None) == name, "subject allocation")
        require(row["treated"] is treated[name] and type(row["survived"]) is bool, "trial response")
        survivors[name] += row["survived"]
    return [(key, treated[key], sizes[key], survivors[key]) for key in sorted(treated)]


def _randomization(clusters, budget):
    """Maximize the exact upper tail over all missing potential survival counts under H0."""
    n = len(clusters)
    k = sum(treated for _, treated, _, _ in clusters)
    assignments = comb(n, k)
    schedules = prod(size + 1 for _, _, size, _ in clusters)
    require(schedules * assignments <= budget, "randomization budget")
    # Under a whole-cluster intervention, subject identities within a cluster do
    # not affect this statistic. Every possible missing survival total is feasible.
    observed = [Fraction(alive, size) for _, _, size, alive in clusters]
    arm = [i for i in range(n) if clusters[i][1]]
    total = sum(observed)
    threshold = n * sum(observed[i] for i in arm) - k * total
    worst, nulls = 0, 0
    for counts in product(*(range(size + 1) for _, _, size, _ in clusters)):
        active, vehicle = [], []
        for i, (_, treated, size, _) in enumerate(clusters):
            missing = Fraction(counts[i], size)
            active.append(observed[i] if treated else missing)
            vehicle.append(missing if treated else observed[i])
        if sum(active) > sum(vehicle):
            continue
        nulls += 1
        # Compare k*(n-k) times the difference of the two arm means.
        weights = [(n - k) * a + k * b for a, b in zip(active, vehicle)]
        cutoff = threshold + k * sum(vehicle)
        tail = sum(sum(draw) >= cutoff for draw in combinations(weights, k))
        worst = max(worst, tail)
    estimate = Fraction(threshold, k * (n - k))
    return {
        "cluster_order": [name for name, *_ in clusters],
        "survival_proportions": [format_q(x) for x in observed],
        "observed_difference": format_q(estimate),
        "treated_clusters": k,
        "assignment_count": assignments,
        "potential_outcome_schedules": schedules,
        "null_schedules": nulls,
        "largest_upper_tail_count": worst,
        "p_upper": format_q(Fraction(worst, assignments)),
    }


def evaluate(inputs):
    fields(inputs, "trial_data treatment_model inference_method observation_operator resources "
           "assurance_plan protocol", "trial inputs")
    selected, alpha = protocol(inputs, ["treatment_benefit"],
                               "measurement_errors causal_estimand identification_assumptions")
    require(inputs["observation_operator"] == "identity" and selected["measurement_errors"] == "none",
            "trial observation model")
    require(inputs["inference_method"] == "enumerate-cluster-outcomes-upper-tail"
            and selected["causal_estimand"] == "cluster-average-survival-active-minus-vehicle",
            "causal estimand or method")
    require(selected["identification_assumptions"] == [
        "uniform-cluster-randomization", "no-between-cluster-interference",
        "fixed-enrollment", "consistency", "complete-follow-up",
    ], "identification assumptions")
    fields(inputs["resources"], "max_evaluations", "trial resources")
    limit = positive(inputs["resources"]["max_evaluations"], 100000, "trial evaluation budget")
    clusters = _observations(inputs["treatment_model"], inputs["trial_data"])
    evidence = _randomization(clusters, limit)
    evidence["risk_budget"] = format_q(alpha)
    evidence["null"] = "cluster-average survival effect <= 0"
    rejected = Fraction(evidence["p_upper"]) <= alpha
    evidence["null_rejected"] = rejected
    return {"treatment_benefit": {
        "decision": "SUPPORTED" if rejected else "INCONCLUSIVE",
        "evidence": evidence,
        "assumptions": list(selected["identification_assumptions"]) + ["error-free binary outcomes"],
        "limits": ["Conditional test on synthetic enrolled clusters with equal cluster weights.",
                   "No independent confirmation of assignment, benefit or population transfer."],
    }}
