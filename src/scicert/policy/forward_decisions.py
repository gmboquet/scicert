"""Score answers against the attainable union of continuous simulated target ranges."""
from . import identification_reward as reward
from ..core.errors import require
from ..numerics.closed_intervals import components, endpoint
from ..core.budget import Budget
from ..evidence.affine_worlds import _wire_fraction


def _ranges(name, prepared):
    row = prepared.worlds.get(name)
    if row is None:
        return ()
    if "intervals" in row:
        return row["intervals"]
    return () if row["interval"] is None else (row["interval"],)


def _contains(intervals, value):
    return any(lo <= value <= hi for lo, hi in intervals)


def score(action, prepared):
    mode, kind = action.get("action"), prepared.task["kind"]
    f = prepared.fact
    intervals = f["identified_intervals"]
    width = intervals[-1][1] - intervals[0][0] if intervals else 0
    informative = bool(intervals) and intervals != f["prior_intervals"] and kind == "estimate"
    if mode == "point":
        reward._fields(action, ("action", "value"), "IDENTIFICATION_REWARD_ANSWER_FIELDS")
        q = endpoint(action["value"])
        return informative and intervals == [(q, q)], "point", "the simulated target has one attainable value"
    if mode == "set":
        if "intervals" in action:
            reward._fields(action, ("action", "intervals"), "IDENTIFICATION_REWARD_ANSWER_FIELDS")
            entries = action["intervals"]
            require(type(entries) is list and 1 <= len(entries) <= 64, "IDENTIFICATION_REWARD_ANSWER_SET")
            ranges = components(entries)
        else:
            reward._fields(action, ("action", "values"), "IDENTIFICATION_REWARD_ANSWER_FIELDS")
            entries = action["values"]
            require(type(entries) is list and 1 <= len(entries) <= 64, "IDENTIFICATION_REWARD_ANSWER_SET")
            ranges = components([[q, q] for q in entries])
        return (informative and width > 0 and width <= prepared.width and ranges == intervals,
                "set", "the submitted components cover exactly the attainable simulated targets within the requested width")
    if mode == "counterexample":
        keys = ("action", "world", "value") if "value" in action else ("action", "world")
        reward._fields(action, keys, "IDENTIFICATION_REWARD_ANSWER_FIELDS")
        require(reward._text(action["world"]), "IDENTIFICATION_REWARD_WITNESS")
        ranges = _ranges(action["world"], prepared)
        v = endpoint(action["value"]) if "value" in action else None
        ok = False
        if ranges and kind == "test-universal-interval":
            low, high = prepared.challenged
            if v is None:
                ok = all(hi < low or high < lo for lo, hi in ranges)
            else:
                ok = _contains(ranges, v) and not low <= v <= high
        return ok, mode, "the named world supplies an attainable counterexample to the challenged interval"
    if mode == "abstain":
        if "witnesses" in action:
            reward._fields(action, ("action", "witnesses"), "IDENTIFICATION_REWARD_ANSWER_FIELDS")
            witnesses = action["witnesses"]
            require(type(witnesses) is list and len(witnesses) == 2 and all(type(w) is dict and
                    set(w) == {"world","value"} and reward._text(w["world"]) for w in witnesses), "IDENTIFICATION_REWARD_WITNESS")
            values = [endpoint(w["value"]) for w in witnesses]
            ok = all(_contains(_ranges(w["world"], prepared), v) for w, v in zip(witnesses, values, strict=True))
            gap = abs(values[0] - values[1])
        else:
            reward._fields(action, ("action", "witness_worlds"), "IDENTIFICATION_REWARD_ANSWER_FIELDS")
            labels = action["witness_worlds"]
            require(type(labels) is list and len(labels) <= 64 and all(reward._text(k) for k in labels)
                    and len(set(labels)) == len(labels), "IDENTIFICATION_REWARD_WITNESS")
            ranges = [_ranges(k, prepared) for k in labels]
            ok = len(ranges) == 2 and all(ranges)
            gap = max(ranges[0][-1][1] - ranges[1][0][0], ranges[1][-1][1] - ranges[0][0][0]) if ok else 0
        return kind == "estimate" and ok and gap > prepared.width, mode, "two attainable simulated outcomes exceed the requested width"
    return None


def controls(prepared):
    f, task = prepared.fact, prepared.task
    support = f["identified_intervals"]
    kind = task["kind"]
    if kind == "test-world":
        return None  # The same independently reconstructed exclusion rule applies to both measurement formats.
    answer = None
    if kind == "estimate" and support:
        if len(support) == 1 and support[0][0] == support[0][1]:
            answer = {"action": "point", "value": f["identified_target_intervals"][0][0]}
        else:
            answer = {"action": "set", "intervals": f["identified_target_intervals"]}
    elif kind == "test-universal-interval":
        lo, hi = prepared.challenged
        for name in f["retained_worlds"]:
            ranges = _ranges(name, prepared)
            lower, upper = ranges[0][0], ranges[-1][1]
            if lower < lo or hi < upper:
                value = _wire_fraction(lower if lower < lo else upper, Budget())
                answer = {"action": "counterexample", "world": name, "value": value}
                break
    good = bool(answer and score(answer, prepared)[0] and prepared.rewards[answer["action"]] > 0)
    blanket = prepared.rewards["abstain"] if kind == "estimate" and support and support[-1][1]-support[0][0] > prepared.width else 0
    return good, blanket
