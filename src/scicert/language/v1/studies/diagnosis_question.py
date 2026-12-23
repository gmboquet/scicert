"""Translate decisive future contrasts into the common bounded question interface."""
from itertools import combinations

from scicert.core.codec import raw_digest
from .balance import require
from .inverse import exact


def discriminate(source, probes, active):
    candidates, offers = {}, {}
    labels = {f"rival_{i}": row["name"] for i, row in enumerate(active, 1)}
    for i, (key, probe) in enumerate(probes.items(), 1):
        truth = {label: row["probes"][key]["above"] for label, row in zip(labels, active, strict=True)}
        distinct = [[a, b] for a, b in combinations(labels, 2)
                    if truth[a] is not None and truth[b] is not None and truth[a] != truth[b]]
        reason = ("NO_PAIR" if len(labels) < 2 else "UNRESOLVED_CUT" if None in truth.values()
                  else "SAME_SIDE" if not distinct else "BINARY_CONTRAST")
        candidates[key] = dict(predictions=truth, distinct_pairs=distinct, status=reason)
        if reason == "BINARY_CONTRAST":
            offers[key] = dict(assignment={"instrument": i}, operator="strictly_greater",
                               rule=probe, predictions=truth)
    challenge = dict(labels=labels, candidates=candidates, offers=offers, question=None,
                     source=source, permission_granted=False, exclusions=[], claim_of_truth=False)
    if not offers:
        request = ("Recheck input, measurement and law support. Add an alternative with a fresh prediction."
                   if not active else "Seek an independent replication and challenge the surviving account "
                   "with an omitted alternative." if len(active) == 1 else
                   "Request an independently timed observation or controlled change with distinct, "
                   "calibrated bands. Improve precision or change the observable before a binary challenge.")
        return dict(challenge, next=request)
    # Only compiler ordinals, boolean literals and a hex identity enter generated syntax.
    # Never interpolate arbitrary source names, comments or labels.
    from ..compiler import digest
    identity = digest(exact(challenge))
    choices = [o["assignment"]["instrument"] for o in offers.values()]
    valid = " or ".join(f"instrument == {i}" for i in choices)
    lines = ['language "1.0";', 'module rsi.diagnostic.contrast version "1";',
             "# " + identity, "question distinguish_causes {", "    unknown instrument: Integer;",
             "    assume offered = " + valid + ";"]
    for label in labels:
        where = [o["assignment"]["instrument"] for o in offers.values() if o["predictions"][label]]
        expr = " or ".join(f"instrument == {i}" for i in where) or "false"
        lines.append(f"    alternative {label} = {expr};")
    first_pair = next(c["distinct_pairs"][0] for c in candidates.values() if c["status"] == "BINARY_CONTRAST")
    lines.extend(["    decision eligible = offered;",
                  f"    distinguish contrast for eligible between {first_pair[0]}, {first_pair[1]};",
                  "    budget observations = 1;", "}", ""])
    return dict(challenge, question="\n".join(lines),
                next="Submit the following contrasts for independent cost and custody review: " + ", ".join(offers))


def select(review, result, policy, *, adopted_report, adopted_claims, **controls):
    """Evaluator only. Supply independently registered claim IDs and an adopted review digest.

    The host maps a physical measurement and threshold to a proposition
    before action selection. No candidate-defined evaluator is accepted.
    """
    from ..compiler import canonical, digest
    from ..question_challenge import Policy
    from ..question_evidence import QuestionReview
    from .diagnosis import PROFILE
    require(type(result) is dict and result.get("profile") == PROFILE and digest(result) == adopted_report,
            "Require an independently adopted development report")
    challenge = result["challenge"]
    offers = challenge["offers"]
    require(type(review) is QuestionReview and type(policy) is Policy and offers
            and challenge["source"] == result["source_sha256"]
            and review._source == policy.source == raw_digest(challenge["question"].encode())
            and type(adopted_claims) is dict and set(adopted_claims) == set(offers)
            and len(set(adopted_claims.values())) == len(offers)
            and {a.name for a in policy.actions} == set(offers),
            "Require the exact question, options and independently assigned propositions")
    for action in policy.actions:
        require(action.kind in ("acquisition", "deduction", "counterexample")
                and action.claim == adopted_claims[action.name]
                and action.assignment == canonical(offers[action.name]["assignment"]),
                "Wrong probe, action assignment or evaluator claim")
    outcome = review.challenge(policy, **controls)
    return dict(outcome, report=adopted_report, labels=challenge["labels"], causal_identification=False)
