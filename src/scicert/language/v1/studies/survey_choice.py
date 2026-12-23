"""Prior-free comparisons of alternative measurements on a finite decision set."""
from itertools import combinations


def choose(plan, active, used, now, money, exposure):
    options = {}
    pairs = [(a, b) for a, b in combinations(active, 2) if plan["worlds"][a] != plan["worlds"][b]]
    for key, spec in plan["placements"].items():
        start = max(now, spec["ready_s"])
        finish = start + spec["duration_s"]
        blocked = []
        if spec["access"] != "available":
            blocked.append("access_" + spec["access"])
        if spec["safety"] != "cleared":
            blocked.append("safety_" + spec["safety"])
        if spec["cost"] > money:
            blocked.append("unaffordable")
        if spec["exposure"] > exposure:
            blocked.append("exposure_limit")
        if finish > min(plan["deadline_s"], spec["expires_s"]):
            blocked.append("late")
        if spec["lineage"] in used:
            blocked.append("repeated_lineage")
        contrasts = []
        for a, b in pairs:
            lo, hi = spec["readings"][a]
            left, right = spec["readings"][b]
            gap = max(left-hi, lo-right)
            falls_short = gap < plan["clearance"]
            contrasts.append(dict(worlds=[a, b], gap=gap, separated=gap > 0 and not falls_short,
                                  shared_reading=max(lo, left) if gap <= 0 else None))
        # Each separated pair loses at least one member for every possible reading.
        count = sum(c["separated"] for c in contrasts)
        options[key] = dict(start_s=start, finish_s=finish, blocked=blocked, contrasts=contrasts,
                            guaranteed_pair_exclusions=count, unresolved_pair_upper=len(pairs)-count)
    scores = {k: (row["guaranteed_pair_exclusions"], -plan["placements"][k]["cost"],
                  -plan["placements"][k]["exposure"], -row["finish_s"])
              for k, row in options.items() if not row["blocked"] and row["guaranteed_pair_exclusions"]}
    tied = sorted(k for k, score in scores.items() if score == max(scores.values()))
    reason = ("no_supported_world" if not active else "same_decision" if not pairs else
              "positive_distinction" if tied else "no_permissible_distinction")
    return dict(active=list(active), remaining_cost=money, remaining_exposure=exposure, clock_s=now,
                used_lineages=sorted(used), decision_pairs=len(pairs), options=options,
                no_measurement=dict(cost=0, exposure=0, guaranteed_pair_exclusions=0,
                                    unresolved_pair_upper=len(pairs)),
                tied=tied, recommendation=tied[0] if tied else None, reason=reason,
                status="PROPOSE" if tied else "ABSTAIN", field_action_authorized=False)


def initial(plan):
    return choose(plan, list(plan["worlds"]), set(), plan["start_s"], plan["budget"], plan["exposure_limit"])
