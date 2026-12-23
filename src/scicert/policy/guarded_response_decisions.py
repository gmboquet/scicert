"""Classify the fitted guarded response against a signed union of acceptable display intervals."""
from fractions import Fraction

from ..core.codec import canonical, raw_digest
from ..core.errors import VerificationError, require
from ..evidence import coupled_guarded_response as guarded, coupled_history
from ..numerics.closed_intervals import union
from ..numerics.rational import rational
from . import reading_conflict_decisions as actions, threshold_passage_decisions as passage


TASK = "scicert-identification-decision-task/11"
KIND = "classify-guarded-response"
STATUSES = ("within-acceptable-regions", "outside-acceptable-regions", "excluded")
_BINDING = "IDENTIFICATION_REWARD_GUARDED_BINDING"


def _band(pair, bits):
    require(type(pair) is list and len(pair) == 2, _BINDING)
    lo, hi = (rational(value, bits) for value in pair)
    require(lo <= hi, _BINDING)
    return lo, hi


def _regions(value, limit, bits):
    require(type(value) is list and 1 <= len(value) <= limit, _BINDING)
    bands = [_band(pair, bits) for pair in value]
    require(all(left[1] < right[0] for left, right in zip(bands, bands[1:])), _BINDING)
    return bands


def _registration(task):
    from .identification_reward import _fields

    require(type(task) is dict and task.get("format") == TASK and task.get("kind") == KIND and
            "response" in task and "acceptable_regions" in task, "IDENTIFICATION_REWARD_TASK_FIELDS")
    # The original guard, coordinate, roster, clock, rewards and task identifiers follow /10.
    common = {k: v for k, v in task.items() if k not in ("response", "acceptable_regions")}
    selection = passage._adopted({**common, "format": passage.TASK, "kind": passage.KIND})
    response = task["response"]
    _fields(response, ("unit", "time_unit", "reset_scale", "reset_offset", "rate_per_second"), "COUPLED_GUARDED_RESPONSE")
    require(response["unit"] == selection["guard"]["unit"] and response["time_unit"] == "s", "COUPLED_GUARDED_RESPONSE")
    for key in ("reset_scale", "reset_offset", "rate_per_second"):
        rational(response[key], 256)
    acceptable = _regions(task["acceptable_regions"], 64, 256)
    return {**selection, "format": guarded.REQUEST, "response": response}, selection, acceptable


def request(task):
    selected, _, _ = _registration(task)
    return canonical(selected)


def _check_terminal(row, expected):
    require("terminal_bounds" in row and "terminal_regions" in row, _BINDING)
    if expected is None:
        require(row["terminal_bounds"] is None and row["terminal_regions"] is None, _BINDING)
    else:
        require(_regions(row["terminal_regions"], 192, 8192) == expected and
                _band(row["terminal_bounds"], 8192) == (expected[0][0], expected[-1][1]), _BINDING)


def _terminal_regions(task, finding):
    from .identification_reward import _digest

    roster, worlds, branches = (finding.get(k) for k in ("registered_worlds", "worlds", "branches_by_law"))
    require(type(roster) is dict and type(worlds) is dict and type(branches) is dict and
            sorted(roster) == task["prior_worlds"] and worlds.keys() == roster.keys(), _BINDING)
    for pin in roster.values():
        _digest(pin)
    require(branches.keys() == set(roster.values()), _BINDING)
    by_law = {}
    for pin, options in branches.items():
        require(type(options) is dict and set(options) == {"immediate", "delayed", "no_hit"}, _BINDING)
        by_law[pin] = union(_band(pair, 8192) for pair in options.values() if pair is not None)
    inhabited = False
    for name, pin in roster.items():
        row = worlds[name]
        require(type(row) is dict and row.get("dynamics") == pin, _BINDING)
        fit = row.get("fit_status")
        require(fit in ("inhabited", "unresolved", "excluded") and (fit == "excluded") == (not by_law[pin]), _BINDING)
        require(row.get("passage_status") in ("attainment-enclosed", "no-attainment", "unresolved") if fit == "inhabited"
                else row.get("passage_status") == fit, _BINDING)
        _check_terminal(row, by_law[pin] if fit == "inhabited" else None)
        inhabited |= fit == "inhabited"
    combined = union(b for intervals in by_law.values() for b in intervals)
    fit = "inhabited" if inhabited else "unresolved" if combined else "excluded"
    require(finding.get("fit_status") == fit and finding.get("result_kind") ==
            {"inhabited": "outer-enclosure", "unresolved": "unresolved", "excluded": "empty-world-class"}[fit], _BINDING)
    require(finding.get("passage_status") in ("attainment-enclosed", "mixed-attainment", "no-attainment", "unresolved")
            if inhabited else finding.get("passage_status") == fit, _BINDING)
    _check_terminal(finding, combined if inhabited else None)
    return fit, combined


def verdict(task, finding):
    from .identification_reward import _digest

    selected, passage_request, acceptable = _registration(task)
    require(type(finding) is dict and finding.get("format") == guarded.RESULT and
            finding.get("request_sha256") == raw_digest(canonical(selected)) and
            all(finding.get(k) == selected[k] for k in ("model_digest", "target_id")), _BINDING)
    if "diagnostic" in finding:
        diagnostic = finding["diagnostic"]
        require(type(diagnostic) is dict and type(diagnostic.get("code")) is str and
                finding.get("status") == VerificationError(diagnostic["code"]).status and
                (finding["status"] == "RESOURCE_LIMIT" or diagnostic["code"] == "UNRESOLVED_OBLIGATION") and
                finding.get("result_kind") == finding.get("fit_status") == finding.get("passage_status") == "unresolved", _BINDING)
        _check_terminal(finding, None)
        return None
    fit_request = {"format": coupled_history.SET_BOUNDS_REQUEST, **{k: selected[k] for k in ("model_digest", "target_id", "steps")}}
    require(finding.get("status") == "OPEN" and
            all(finding.get(k) == selected[k] for k in ("guard", "response", "window", "steps")) and
            finding.get("unit") == selected["response"]["unit"] and finding.get("time_unit") == "s" and
            finding.get("time_datum") == selected["window"]["time_datum"] and
            canonical(finding.get("target_coordinate")) == canonical(task["target_coordinate"]) and
            finding.get("passage_request_sha256") == raw_digest(canonical(passage_request)) and
            finding.get("fit_request_sha256") == raw_digest(canonical(fit_request)), _BINDING)
    for key in ("fit_finding_sha256", "passage_finding_sha256", "physical_model"):
        _digest(finding.get(key))

    fit, regions = _terminal_regions(task, finding)
    return classify(fit, regions, acceptable)


def classify(fit, regions, acceptable):
    """Classify closed enclosures only when every component settles membership."""
    if fit != "inhabited":
        return "excluded" if fit == "excluded" else None
    within, intersects, j = True, False, 0
    for lo, hi in regions:
        while j < len(acceptable) and acceptable[j][1] < lo:
            j += 1
        if j == len(acceptable):
            within = False
            break
        left, right = acceptable[j]
        within &= left <= lo and hi <= right
        intersects |= left <= hi
    if within:
        return "within-acceptable-regions"
    return None if intersects else "outside-acceptable-regions"


def assessable(prepared):
    if prepared.task.get("format") != TASK:
        return False
    known = verdict(prepared.task, prepared.fact["calibrated_finding"])
    require(prepared.fact.get("guarded_response_status") == (known or "unresolved"), _BINDING)
    return known is not None


def controls(prepared):
    return assessable(prepared) and prepared.rewards["classify"] > 0, Fraction(0)


def score(action, prepared):
    mode = action.get("action")
    submitted = None
    if mode == "classify":
        submitted = actions.classification(action)
    else:
        actions._other_action(action)
    known = prepared.fact["guarded_response_status"]
    if known == "unresolved":
        return False, mode, "the terminal enclosure leaves the guarded response classification unresolved"
    return submitted == known, mode, "the answer classifies the guarded terminal states against the adopted acceptable regions"
