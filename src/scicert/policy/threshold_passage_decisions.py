"""Classify first threshold attainment in the aggregate fitted physical history class."""
from fractions import Fraction

from ..core.codec import canonical, raw_digest
from ..core.errors import VerificationError, require
from ..evidence import coupled_history, coupled_threshold_passage
from ..numerics.closed_intervals import endpoint
from ..numerics.rational import rational
from . import reading_conflict_decisions as actions


TASK = "scicert-identification-decision-task/10"
KIND = "classify-threshold-passage"
STATUSES = ("attainment-enclosed", "no-attainment", "mixed-attainment", "excluded")
_BINDING = "IDENTIFICATION_REWARD_PASSAGE_BINDING"


def _adopted(task):
    from .identification_reward import _digest, _fields, _text

    _fields(task, ("format", "task_id", "kind", "reference_digest", "target_id", "target_coordinate", "prior_worlds",
                   "steps", "guard", "window", "rewards"), "IDENTIFICATION_REWARD_TASK_FIELDS")
    require(task["format"] == TASK and task["kind"] == KIND and _text(task["task_id"]) and _text(task["target_id"]),
            "IDENTIFICATION_REWARD_TASK_BINDING")
    _digest(task["reference_digest"])
    prior = task["prior_worlds"]
    require(type(prior) is list and 2 <= len(prior) <= 64 and all(map(_text, prior)) and prior == sorted(set(prior)),
            "IDENTIFICATION_REWARD_INCOMPLETE_PRIOR")
    _fields(task["rewards"], ("classify",), "IDENTIFICATION_REWARD_UTILITY")
    require(rational(task["rewards"]["classify"], 128) >= 0, "IDENTIFICATION_REWARD_UTILITY")
    coordinate, window, guard = task["target_coordinate"], task["window"], task["guard"]
    _fields(coordinate, ("chart", "display_unit", "canonical_meaning"), "IDENTIFICATION_REWARD_WRONG_TARGET")
    _fields(guard, ("direction", "unit", "threshold"), "COUPLED_THRESHOLD_GUARD")
    require(_text(guard["unit"]) and guard["unit"] == coordinate["display_unit"] and
            guard["direction"] in ("at-or-above", "at-or-below"), "COUPLED_THRESHOLD_GUARD")
    rational(guard["threshold"], 256)
    _fields(window, ("lower", "upper", "time_unit", "time_datum"), "COUPLED_HORIZON_MEAN_WINDOW")
    _digest(window["time_datum"])
    require(window["time_unit"] == "s" and rational(window["lower"], 256) < rational(window["upper"], 256),
            "COUPLED_HORIZON_MEAN_WINDOW")
    require(type(task["steps"]) is int and 1 <= task["steps"] <= 4096, "COUPLED_HISTORY_STEP_COUNT")
    return {"format": coupled_threshold_passage.REQUEST, "model_digest": task["reference_digest"],
            "target_id": task["target_id"], "steps": task["steps"], "guard": guard, "window": window}


def request(task):
    return canonical(_adopted(task))


def verdict(task, finding):
    from .identification_reward import _digest

    adopted = _adopted(task)
    require(type(finding) is dict and finding.get("format") == coupled_threshold_passage.RESULT
            and finding.get("request_sha256") == raw_digest(canonical(adopted))
            and all(finding.get(k) == adopted[k] for k in ("model_digest", "target_id")), _BINDING)
    status, fit, kind = (finding.get(k) for k in ("passage_status", "fit_status", "result_kind"))
    if "diagnostic" in finding:
        diagnostic = finding["diagnostic"]
        require(type(diagnostic) is dict and type(diagnostic.get("code")) is str and
                finding.get("status") == VerificationError(diagnostic["code"]).status and
                (finding["status"] == "RESOURCE_LIMIT" or diagnostic["code"] == "UNRESOLVED_OBLIGATION") and
                status == fit == kind == "unresolved" and finding.get("first_attainment_time_bounds") is None, _BINDING)
        return None
    target, window = task["target_coordinate"], adopted["window"]
    require(finding.get("status") == "OPEN" and all(finding.get(k) == adopted[k] for k in ("steps", "guard", "window"))
            and finding.get("time_unit") == "s" and finding.get("time_datum") == window["time_datum"]
            and finding.get("unit") == target["display_unit"] and canonical(finding.get("target_coordinate")) == canonical(target),
            _BINDING)
    child = {"format": coupled_history.SET_BOUNDS_REQUEST, **{k: adopted[k] for k in ("model_digest", "target_id", "steps")}}
    require(finding.get("fit_request_sha256") == raw_digest(canonical(child)), _BINDING)
    _digest(finding.get("fit_finding_sha256"))
    registered, worlds = finding.get("registered_worlds"), finding.get("worlds")
    require(type(registered) is dict and type(worlds) is dict and sorted(registered) == task["prior_worlds"]
            and registered.keys() == worlds.keys(), _BINDING)
    inhabited, possible = [], False
    for name, row in worlds.items():
        require(type(row) is dict and row.get("dynamics") == registered[name], _BINDING)
        phase, passage = row.get("fit_status"), row.get("passage_status")
        require(phase in ("inhabited", "unresolved", "excluded") and
                (passage in ("attainment-enclosed", "no-attainment", "unresolved") if phase == "inhabited"
                 else passage == phase), _BINDING)
        if phase == "inhabited":
            inhabited.append(passage)
        possible |= phase != "excluded"
    require(fit == ("inhabited" if inhabited else "unresolved" if possible else "excluded"), _BINDING)
    bounds = finding.get("first_attainment_time_bounds")
    if status == "attainment-enclosed":
        require(type(bounds) is list and len(bounds) == 2 and
                endpoint(window["lower"]) <= endpoint(bounds[0]) <= endpoint(bounds[1]) <= endpoint(window["upper"]), _BINDING)
    else:
        require(bounds is None, _BINDING)
    if status == "excluded":
        require(kind == "empty-world-class" and fit == "excluded", _BINDING)
    elif status == "unresolved":
        require(kind == status and fit != "excluded", _BINDING)
        return None
    else:
        require(kind == "model-conditional-passage" and fit == "inhabited" and status in STATUSES, _BINDING)
        if status == "mixed-attainment":
            require("attainment-enclosed" in inhabited and "no-attainment" in inhabited, _BINDING)
        else:
            require(all(s == status for s in inhabited), _BINDING)
    return status


def assessable(prepared):
    if prepared.task.get("format") != TASK:
        return False
    known = verdict(prepared.task, prepared.fact["calibrated_finding"])
    require(prepared.fact.get("passage_status") == (known or "unresolved"), _BINDING)
    return known is not None


def controls(prepared):
    return assessable(prepared) and prepared.rewards["classify"] > 0, Fraction(0)


def score(action, prepared):
    decision = action.get("action")
    submitted = None
    if decision == "classify":
        submitted = actions.classification(action)
    else:
        actions._other_action(action)
    known = verdict(prepared.task, prepared.fact["calibrated_finding"])
    if known is None:
        return False, decision, "threshold attainment across the fitted histories is unresolved"
    return submitted == known, decision, "the answer classifies threshold attainment across the fitted physical histories"
