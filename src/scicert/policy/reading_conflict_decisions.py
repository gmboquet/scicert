"""Utility for classifying a host-selected subset of readings in one registered world."""
from ..core.codec import canonical, raw_digest
from ..core.errors import require
from ..evidence import coupled_history, reading_conflict
from ..numerics import closed_intervals


TASK = "scicert-identification-decision-task/5"
KIND = "classify-reading-conflict"
STATUSES = ("compatible", "minimal-conflict", "nonminimal-conflict")


def _adopted(task):
    require(type(task) is dict and task.get("format") == TASK and task.get("kind") == KIND,
            "IDENTIFICATION_REWARD_KIND")
    steps = task["steps"]
    require(type(steps) is int and 1 <= steps <= 4096, "COUPLED_HISTORY_STEP_COUNT")
    doc = {"format": coupled_history.SET_BOUNDS_REQUEST, "model_digest": task["reference_digest"],
           "target_id": task["target_id"], "steps": steps, "reading_conflict": task["reading_conflict"]}
    doc["reading_conflict"] = reading_conflict.read_query(doc)
    require(doc["reading_conflict"]["world"] in task["prior_worlds"], "IDENTIFICATION_REWARD_TESTED_WORLD")
    return doc


def request(task):
    """Derive the same canonical scientific request for reconstruction and fresh proof."""
    return canonical(_adopted(task))


def verdict(task, finding):
    """Read a decisive category only for this task's original request and selected readings."""
    adopted = _adopted(task)
    code = "IDENTIFICATION_REWARD_CONFLICT_BINDING"
    require(type(finding) is dict and finding.get("format") == coupled_history.SET_BOUNDS_RESULT
            and finding.get("request_sha256") == raw_digest(canonical(adopted))
            and all(finding.get(k) == adopted[k] for k in ("model_digest", "target_id", "steps")), code)
    if finding.get("result_kind") == "unresolved":
        require(finding.get("status") in ("OPEN", "RESOURCE_LIMIT") and type(finding.get("diagnostic")) is dict, code)
        return None
    query, review = adopted["reading_conflict"], finding.get("reading_conflict")
    require(finding.get("status") == "OPEN" and finding.get("result_kind") in ("exact-attainable-set", "outer-enclosure")
            and finding.get("target_coordinate") == task["target_coordinate"] and type(finding.get("worlds")) is dict
            and sorted(finding["worlds"]) == task["prior_worlds"] and type(review) is dict
            and all(review.get(k) == v for k, v in query.items()), code)
    status = review.get("status")
    require(status in (*STATUSES, "unresolved"), code)
    return None if status == "unresolved" else status


def assessable(prepared):
    if prepared.task["format"] != TASK:
        return False
    fact = prepared.fact
    status = verdict(prepared.task, fact["calibrated_finding"])
    require(fact.get("reading_conflict_query") == _adopted(prepared.task)["reading_conflict"]
            and fact.get("reading_conflict_status") == (status or "unresolved"), "IDENTIFICATION_REWARD_CONFLICT_BINDING")
    return status is not None


def classification(action):
    from .guarded_response_decisions import STATUSES as guarded_statuses
    from .probability_range_decisions import STATUSES as probability_statuses
    from .threshold_passage_decisions import STATUSES as passage_statuses

    require(set(action) == {"action", "status"} and action["action"] == "classify"
            and action["status"] in (*STATUSES, *probability_statuses, *passage_statuses, *guarded_statuses),
            "IDENTIFICATION_REWARD_ANSWER_FIELDS")
    return action["status"]


def _other_action(action):
    """Validate the other answer forms that a shared policy tree can emit for this task."""
    from .identification_reward import _fields, _text

    mode = action.get("action")
    fields = "IDENTIFICATION_REWARD_ANSWER_FIELDS"
    witness = "IDENTIFICATION_REWARD_WITNESS"
    if mode == "point":
        _fields(action, ("action", "value"), fields)
        closed_intervals.endpoint(action["value"])
    elif mode == "set":
        key = "intervals" if "intervals" in action else "values"
        _fields(action, ("action", key), fields)
        entries = action[key]
        require(type(entries) is list and entries, "IDENTIFICATION_REWARD_ANSWER_SET")
        closed_intervals.components(entries if key == "intervals" else [[v, v] for v in entries])
    elif mode == "reject":
        key = "observations" if "observations" in action else "observation"
        _fields(action, ("action", "world", key), fields)
        require(_text(action["world"]), witness)
        if key == "observations":
            names = action[key]
            require(type(names) is list and 2 <= len(names) <= 64 and all(map(_text, names))
                    and len(names) == len(set(names)), witness)
        else:
            require(_text(action[key]), witness)
    elif mode == "counterexample":
        _fields(action, ("action", "world", "value") if "value" in action else ("action", "world"), fields)
        require(_text(action["world"]), witness)
        if "value" in action:
            closed_intervals.endpoint(action["value"])
    elif mode == "abstain":
        if "witnesses" in action:
            _fields(action, ("action", "witnesses"), fields)
            points = action["witnesses"]
            require(type(points) is list and len(points) == 2, witness)
            for point in points:
                _fields(point, ("world", "value"), witness)
                require(_text(point["world"]), witness)
                closed_intervals.endpoint(point["value"])
        elif "witness_worlds" in action:
            _fields(action, ("action", "witness_worlds"), fields)
            names = action["witness_worlds"]
            require(type(names) is list and len(names) <= 64 and all(map(_text, names))
                    and len(names) == len(set(names)), witness)
        else:
            _fields(action, ("action",), fields)
    elif mode == "propose-measurement":
        _fields(action, ("action", "observation"), fields)
        require(_text(action["observation"]), witness)
    else:
        require(False, "IDENTIFICATION_REWARD_UNKNOWN_ACTION")


def score(action, prepared):
    decision = action.get("action")
    if decision == "classify":
        submitted = classification(action)
    else:
        _other_action(action)
        submitted = None
    known = verdict(prepared.task, prepared.fact["calibrated_finding"])
    if known is None:
        return False, decision, "the registered reading subset has no decisive physical classification"
    if decision == "abstain":
        return False, decision, "abstention earns zero on a settled reading-conflict question"
    if decision != "classify":
        return False, decision, "this question scores a reading-conflict classification"
    return submitted == known, decision, "the answer classifies the registered readings in the selected physical world"
