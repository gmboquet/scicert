"""Classify a preregistered projection of one jointly fitted guarded history."""
from ..core.budget import Budget
from ..core.codec import canonical, raw_digest
from ..core.errors import VerificationError, require
from ..evidence import coupled_guarded_epoch as epoch, coupled_guarded_response
from ..evidence import coupled_history, finite_world_measurements as model
from ..numerics.closed_intervals import union
from ..numerics.rational import rational
from . import guarded_response_decisions as guarded, reading_conflict_decisions as actions


TASK = "scicert-identification-decision-task/12"
KIND = "classify-guarded-epoch"
STATUS = "guarded_epoch_status"
PROJECTIONS = {"acquisition-age": "acquisition_age", "terminal-state": "terminal", "acquisition-state": "acquisition_state"}
EXTRA_FIELDS = ("observations_digest", "quantity", "unit")
MAX_ORIGINALS = 3 + 5 * 64  # Wrapper, physical model, ensemble and five bounded rosters.
_BINDING = "IDENTIFICATION_REWARD_GUARDED_EPOCH_BINDING"


def _registration(task):
    from .identification_reward import _digest

    require(type(task) is dict and task.get("format") == TASK and task.get("kind") == KIND
            and all(k in task for k in EXTRA_FIELDS), "IDENTIFICATION_REWARD_TASK_FIELDS")
    common = {k: v for k, v in task.items() if k not in EXTRA_FIELDS}
    base, passage, acceptable = guarded._registration({**common, "format": guarded.TASK, "kind": guarded.KIND})
    _digest(task["observations_digest"])
    quantity = task["quantity"]
    require(type(quantity) is str and quantity in PROJECTIONS
            and task["unit"] == ("s" if quantity == "acquisition-age" else base["response"]["unit"]), _BINDING)
    profile = epoch.READOUT_REQUEST if quantity == "acquisition-state" else epoch.DATED_REQUEST
    return {**base, "format": profile, "observations_digest": task["observations_digest"]}, passage, acceptable


def request(task):
    selected, _, _ = _registration(task)
    return canonical(selected)


def observation_roles(task, document):
    """Open the original ensemble and return its channel-to-original pairs."""
    from .identification_reward import _digest

    ensemble = document(task["observations_digest"])
    model._fields(ensemble, ("format", "model_digest", "target_id", "epoch", "observations"))
    require(ensemble["format"] == epoch.DATED_OBSERVATIONS and ensemble["epoch"] == epoch.EPOCH
            and ensemble["model_digest"] == task["reference_digest"] and ensemble["target_id"] == task["target_id"], _BINDING)
    specs = ensemble["observations"]
    model._inventory(specs, 1)
    for row in specs.values():
        model._fields(row, ("reading", "calibration"))
        _digest(row["reading"])
        _digest(row["calibration"])
    require(len({r["reading"] for r in specs.values()}) == len(specs), "IDENTIFICATION_REWARD_REUSED_REFERENCE")
    return specs


def _components(wire):
    require(type(wire) is list, _BINDING)
    bands = [guarded._band(pair, 8192) for pair in wire]
    require(all(a[1] < b[0] for a, b in zip(bands, bands[1:])), _BINDING)
    return bands


def _check_regions(row, prefix, expected):
    region_key, bounds_key = prefix + "_regions", prefix + "_bounds"
    require(region_key in row and bounds_key in row, _BINDING)
    if expected is None:
        require(row[region_key] is None and row[bounds_key] is None, _BINDING)
    else:
        require(expected and _components(row[region_key]) == expected
                and guarded._band(row[bounds_key], 8192) == (expected[0][0], expected[-1][1]), _BINDING)


def _guard_windows(task, finding, laws):
    require("admissible_epoch_age_bounds" in finding, _BINDING)
    calendar = finding["admissible_epoch_age_bounds"]
    calendar = guarded._band(calendar, 8192) if calendar is not None else None
    lo, hi = (rational(task["window"][k], 256) for k in ("lower", "upper"))
    require(calendar is None or lo <= calendar[0] <= calendar[1] <= hi, _BINDING)
    roots, windows = (finding.get(k) for k in ("earliest_possible_hit_by_law", "acquisition_age_window_by_law"))
    require(type(roots) is dict and type(windows) is dict and roots.keys() == windows.keys() == laws, _BINDING)
    result = {}
    for pin, root in roots.items():
        earliest = rational(root, 8192) if root is not None else None
        require(earliest is None or lo <= earliest <= hi, _BINDING)
        expected = None
        if calendar is not None and earliest is not None and earliest <= calendar[1]:
            expected = max(earliest, calendar[0]), calendar[1]
        reported = guarded._band(windows[pin], 8192) if windows[pin] is not None else None
        require(reported == expected, _BINDING)
        result[pin] = reported
    return result


def _projections(task, finding):
    from .identification_reward import _digest

    roster, worlds, terminal, ages = (finding.get(k) for k in (
        "registered_worlds", "worlds", "branches_by_law", "acquisition_age_regions_by_law"))
    require(all(type(x) is dict for x in (roster, worlds, terminal, ages))
            and sorted(roster) == task["prior_worlds"] and worlds.keys() == roster.keys(), _BINDING)
    for pin in roster.values():
        _digest(pin)
    require(terminal.keys() == ages.keys() == set(roster.values()), _BINDING)
    readouts = None
    if finding["format"] == epoch.READOUT_RESULT:
        readouts = finding.get("acquisition_state_regions_by_law")
        require(type(readouts) is dict and readouts.keys() == terminal.keys(), _BINDING)
        windows = _guard_windows(task, finding, terminal.keys())
    by_law = {}
    for pin, branches in terminal.items():
        require(type(branches) is dict and set(branches) == {"immediate", "delayed", "no_hit"}, _BINDING)
        if readouts is not None:
            require(branches["no_hit"] == [], _BINDING)
        by_law[pin] = {"terminal": union(band for row in branches.values() for band in _components(row)),
                       "acquisition_age": _components(ages[pin])}
        if readouts is not None:
            window = windows[pin]
            require(all(window is not None and window[0] <= lo <= hi <= window[1]
                        for lo, hi in by_law[pin]["acquisition_age"]), _BINDING)
            by_law[pin]["acquisition_state"] = _components(readouts[pin])
    states = {}
    kinds = {"inhabited": "outer-enclosure", "excluded": "empty-world-class", "unresolved": "unresolved"}
    for name, pin in roster.items():
        row = worlds[name]
        require(type(row) is dict and row.get("dynamics") == pin, _BINDING)
        fit = row.get("fit_status")
        require(type(fit) is str and fit in kinds and states.setdefault(pin, fit) == fit, _BINDING)
        for prefix, regions in by_law[pin].items():
            require(bool(regions) == (fit != "excluded"), _BINDING)
            _check_regions(row, prefix, regions if fit == "inhabited" else None)
    fit = "inhabited" if "inhabited" in states.values() else "unresolved" if "unresolved" in states.values() else "excluded"
    require(finding.get("fit_status") == fit and finding.get("result_kind") == kinds[fit], _BINDING)
    aggregate = {}
    for prefix in ("terminal", "acquisition_age") + (("acquisition_state",) if readouts is not None else ()):
        aggregate[prefix] = union(band for projections in by_law.values() for band in projections[prefix])
        _check_regions(finding, prefix, aggregate[prefix] if fit == "inhabited" else None)
    return fit, aggregate[PROJECTIONS[task["quantity"]]]


def verdict(task, finding):
    from .identification_reward import _digest

    selected, passage, acceptable = _registration(task)
    expected = epoch.READOUT_RESULT if selected["format"] == epoch.READOUT_REQUEST else epoch.DATED_RESULT
    require(type(finding) is dict and finding.get("format") == expected
            and finding.get("request_sha256") == raw_digest(canonical(selected)) and finding.get("epoch") == epoch.EPOCH
            and all(finding.get(k) == selected[k] for k in ("model_digest", "target_id", "observations_digest")), _BINDING)
    if "diagnostic" in finding:
        diagnostic = finding["diagnostic"]
        require(type(diagnostic) is dict and type(diagnostic.get("code")) is str
                and finding.get("status") == VerificationError(diagnostic["code"]).status
                and (finding["status"] == "RESOURCE_LIMIT" or diagnostic["code"] == "UNRESOLVED_OBLIGATION")
                and finding.get("result_kind") == finding.get("fit_status") == "unresolved", _BINDING)
        for prefix in ("terminal", "acquisition_age") + (("acquisition_state",) if expected == epoch.READOUT_RESULT else ()):
            _check_regions(finding, prefix, None)
        return None
    fit_request = {"format": coupled_history.SET_BOUNDS_REQUEST,
                   **{k: selected[k] for k in ("model_digest", "target_id", "steps")}}
    require(finding.get("status") == "OPEN"
            and all(finding.get(k) == selected[k] for k in ("steps", "window", "guard", "response"))
            and finding.get("unit") == selected["response"]["unit"] and finding.get("time_unit") == "s"
            and finding.get("time_datum") == selected["window"]["time_datum"]
            and finding.get("target_coordinate") == task["target_coordinate"]
            and finding.get("guarded_request_sha256") == raw_digest(epoch.guarded_request(selected, Budget()))
            and finding.get("passage_request_sha256") == raw_digest(canonical(passage))
            and finding.get("fit_request_sha256") == raw_digest(canonical(fit_request)), _BINDING)
    for key in ("fit_finding_sha256", "passage_finding_sha256", "guarded_finding_sha256", "physical_model"):
        _digest(finding.get(key))
    fit, regions = _projections(task, finding)
    return guarded.classify(fit, regions, acceptable)


def assessable(prepared):
    if prepared.task.get("format") != TASK:
        return False
    known = verdict(prepared.task, prepared.fact["calibrated_finding"])
    require(prepared.fact.get(STATUS) == (known or "unresolved"), _BINDING)
    return known is not None


def score(action, prepared):
    mode = action.get("action")
    submitted = None
    if mode == "classify":
        submitted = actions.classification(action)
    else:
        actions._other_action(action)
    known = prepared.fact[STATUS]
    if known == "unresolved":
        return False, mode, "the joint fitted enclosure leaves the adopted classification unresolved"
    return submitted == known, mode, "the answer classifies the adopted projection of the fitted histories"
