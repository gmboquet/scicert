"""Reconstruct registered single-block discovery and confirmation comparisons from originals."""

from ..core.budget import Budget
from ..core.codec import decode
from ..core.errors import require
from ..numerics.rational import format_q, rational
from .checkpoint_campaign_intake import prepare_original_checkpoint_campaign
from .geolean_handoff_common import LIMITS, fields, original_reader, verify_source_index


_PREFIX = "MEASURED_GAIN"
_REQUEST = _PREFIX + "_REQUEST"
_TRACE = _PREFIX + "_TRACE"
_ARM = _PREFIX + "_ARM"
_RESOURCE = _PREFIX + "_RESOURCE"
_AXIS = _PREFIX + "_AXIS"
_CONFIRMATION = _PREFIX + "_CONFIRMATION"
_JOURNAL = _PREFIX + "_JOURNAL"
_SCHEMA = "geolean-measured-gain-synthetic/1"
_COUNTERS = ("wall", "cpu", "peak", "read", "attempts")
_REGISTRATION = ("baseline", "candidate", "campaign", "comparison", "conditions", "frozen_at")
_CONDITIONS = ("access_policy", "cases", "ceiling", "eligible_inputs", "evaluator", "metric",
               "platform", "protocol", "resource_method", "task_family")
_OBSERVATION = ("arm", "checkpoint", "conditions", "disposition", "finished", "observer",
                "read_inputs", "recorded", "selected", "started", "usage_original", "used")
_ARMS = ("baseline", "candidate")
_WIRE = ("confirmation", "discovery", "formal_policy", "format", "reward_policy", "transition_policy")
_MATCHED = ("ceiling", "evaluator", "metric", "platform", "protocol", "resource_method", "task_family")
_TRIAL = ("attempts", "axes", "exposure", "journal_report", "journal_request", "pair", "reservation", "reserved",
          "trace", "verdict")


def _original_body(reference, read, code, keys, role=None):
    wire = fields(decode(read(reference), LIMITS), (*keys, "schema", "role"), code)
    actual_role = wire.pop("role")
    require(wire.pop("schema") == _SCHEMA and type(actual_role) is str and actual_role
            and (role is None or actual_role == role), code)
    return wire, actual_role


def _natural(value):
    return type(value) is int and value >= 0


def _references(sequence, read, code):
    require(type(sequence) is list and len(sequence) <= 256, code)
    pins = [read(item) for item in sequence]
    require(len(set(pins)) == len(pins), code)
    return pins


def _usage(value):
    fields(value, _COUNTERS, _RESOURCE)
    require(all(_natural(value[name]) for name in _COUNTERS), _RESOURCE)
    return value


def _observation(arm, projected, attempt, registration, stage, material, read, eligible, block_inputs, exposure):
    projected = fields(projected, (*_OBSERVATION, "original"), _ARM)
    observation, _ = _original_body(projected["original"], material, _ARM, _OBSERVATION,
                                    f"{stage}-{arm}-observation")
    require(observation == {name: projected[name] for name in _OBSERVATION}, _ARM)
    require((observation["arm"], observation["selected"], observation["checkpoint"], observation["conditions"])
            == (arm, registration["original"], registration[arm], registration["conditions"]), _ARM)
    started, finished, recorded = (observation[key] for key in ("started", "finished", "recorded"))
    require(all(_natural(clock) for clock in (started, finished, recorded))
            and registration["frozen_at"] < exposure <= started <= finished <= recorded, _ARM)
    reads = set(_references(observation["read_inputs"], read, _ARM))
    disposition = fields(observation["disposition"], ("kind", "original"), _ARM)
    kind = disposition["kind"]
    require(kind in ("completed", "failed", "interrupted") and reads <= eligible
            and (kind != "completed" or reads == block_inputs), _ARM)
    usage = _usage(observation["used"])
    ceiling = registration["conditions"]["ceiling"]
    require(all(usage[key] <= ceiling[key] for key in _COUNTERS), _RESOURCE)
    resource, _ = _original_body(observation["usage_original"], material, _RESOURCE, _COUNTERS,
                                 f"{stage}-{arm}-resources")
    require(_usage(resource) == usage, _RESOURCE)
    output, _ = _original_body(disposition["original"], material, _ARM, ("checkpoint", "read", "status"),
                               f"{stage}-{arm}-result")
    require(output == {"checkpoint": registration[arm], "read": observation["read_inputs"], "status": kind}, _ARM)
    attempt = fields(attempt, ("capture", "kind", "original"), _TRACE)
    capture_keys = ("arm_observation", "available", "observations", "opened")
    capture = fields(attempt["capture"], (*capture_keys, "original"), _TRACE)
    capture_body, _ = _original_body(capture["original"], material, _TRACE, capture_keys, f"{stage}-{arm}-capture")
    require(attempt["kind"] == kind and attempt["original"] == disposition["original"]
            and {key: capture[key] for key in capture_keys} == capture_body
            and capture_body == {"arm_observation": projected["original"], "opened": started, "available": finished,
                                 "observations": observation["read_inputs"]}, _TRACE)
    return {"observation_sha256": projected["original"]["sha256"], "observer_sha256": read(observation["observer"]),
            "capture_sha256": capture["original"]["sha256"], "output_sha256": disposition["original"]["sha256"],
            "resources_sha256": observation["usage_original"]["sha256"], "read_sha256": sorted(reads),
            "resources": usage, "disposition": kind}


def _band(wire):
    fields(wire, ("lower", "upper"), _AXIS)
    endpoints = tuple(rational(wire[key], 128) for key in ("lower", "upper"))
    require(endpoints[0] <= endpoints[1], _AXIS)
    return endpoints


def _score(wire, arm, attempt, axis, stage, read):
    if wire is None:
        return (0, 1), None
    selected = fields(wire, ("original", "output", "axis", "band"), _AXIS)
    require(attempt[arm]["kind"] == "completed" and selected["output"] == attempt[arm]["original"]
            and selected["axis"] == axis["original"], _AXIS)
    source, role = _original_body(selected["original"], read, _AXIS, ("output", "axis", "band"))
    require(role.startswith(f"{stage}-{arm}-") and role.endswith("-score")
            and source == {key: selected[key] for key in ("output", "axis", "band")}, _AXIS)
    lower, upper = _band(source["band"])
    require(0 <= lower <= upper <= 1, _AXIS)
    return (lower, upper), selected["original"]["sha256"]


def _axis(axis, projection, attempt, stage, read):
    axis = fields(axis, ("direction", "minimum_gain", "original"), _AXIS)
    direction, minimum = axis["direction"], rational(axis["minimum_gain"], 128)
    require(direction in ("maximize", "minimize") and -1 <= minimum <= 1, _AXIS)
    original, _ = _original_body(axis["original"], read, _AXIS, ("direction", "minimum_gain", "name"))
    require(original["direction"] == direction and original["minimum_gain"] == axis["minimum_gain"]
            and type(original["name"]) is str and original["name"], _AXIS)
    report = fields(projection, ("axis", "band", "rows"), _AXIS)
    require(report["axis"] == axis and type(report["rows"]) is list and len(report["rows"]) == 1, _AXIS)
    row = fields(report["rows"][0], ("attempt", "weight", *_ARMS), _AXIS)
    require(row["attempt"] == attempt and row["weight"] == "1/1", _AXIS)
    baseline, baseline_pin = _score(row["baseline"], "baseline", attempt, axis, stage, read)
    candidate, candidate_pin = _score(row["candidate"], "candidate", attempt, axis, stage, read)
    left, right = (candidate, baseline) if direction == "maximize" else (baseline, candidate)
    lower, upper = left[0] - right[1], left[1] - right[0]
    require(_band(report["band"]) == (lower, upper), _AXIS)
    return {"name": original["name"], "axis_sha256": axis["original"]["sha256"], "direction": direction,
            "minimum_gain": axis["minimum_gain"], "band": {"lower": format_q(lower), "upper": format_q(upper)},
            "baseline_score_sha256": baseline_pin, "candidate_score_sha256": candidate_pin,
            "verdict": "adverse" if upper < minimum else "met" if lower >= minimum else "unresolved"}


def _review_trial(comparison, trial, read, material, *, expected_registration=None):
    comparison = fields(comparison, ("primary", "regressions", "registration", "weights"), _REQUEST)
    trial = fields(trial, _TRIAL, _TRACE)
    registration = fields(comparison["registration"], (*_REGISTRATION, "original"), _REQUEST)
    registration_pin = read(registration["original"])
    require(expected_registration is None or registration_pin == expected_registration, _REQUEST)
    original_registration, role = _original_body(registration["original"], material, _REQUEST, _REGISTRATION)
    require(role.endswith("-registration") and original_registration == {key: registration[key]
                                                                           for key in _REGISTRATION}
            and _natural(registration["frozen_at"]), _REQUEST)
    stage = role[:-len("-registration")]
    require(stage and read(registration["baseline"]) != read(registration["candidate"]), _REQUEST)
    conditions = fields(registration["conditions"], _CONDITIONS, _REQUEST)
    ceiling = _usage(conditions["ceiling"])
    require(all(ceiling[key] > 0 for key in ("wall", "peak", "attempts")), _RESOURCE)
    method, _ = _original_body(conditions["resource_method"], material, _RESOURCE, ("ceiling", "counters"),
                               "resource-method")
    require(_usage(method["ceiling"]) == ceiling and method["counters"] == list(_COUNTERS), _RESOURCE)
    for role_key in ("evaluator", "platform", "protocol", "task_family"):
        read(conditions[role_key])
    access, _ = _original_body(conditions["access_policy"], material, _ARM, ("allowed",), f"{stage}-access-policy")
    require(access["allowed"] == conditions["eligible_inputs"], _ARM)
    eligible = set(_references(conditions["eligible_inputs"], read, _ARM))
    require(type(conditions["cases"]) is list and len(conditions["cases"]) == 1
            and comparison["weights"] == [{"block": conditions["cases"][0], "weight": "1/1"}], _TRACE)

    comparison_keys = ("baseline_checkpoint", "candidate_checkpoint", "evaluation_rule", "generation",
                       "prior_history_validity", "prompt", "source_family", "task_family")
    comparison_body, _ = _original_body(registration["comparison"], material, _REQUEST, comparison_keys,
                                        f"{stage}-comparison")
    require((comparison_body["baseline_checkpoint"], comparison_body["candidate_checkpoint"],
             comparison_body["evaluation_rule"], comparison_body["task_family"])
            == (registration["baseline"], registration["candidate"], conditions["metric"], conditions["task_family"]),
            _REQUEST)
    for key in ("generation", "prior_history_validity", "prompt", "source_family"):
        read(comparison_body[key])
    campaign, _ = _original_body(registration["campaign"], material, _TRACE,
                                 ("protocol", "reservations", "weight"), f"{stage}-campaign")
    reserved, exposure = trial["reserved"], trial["exposure"]
    require(campaign["protocol"] == conditions["protocol"] and campaign["weight"] == "1/1"
            and all(_natural(clock) for clock in (reserved, exposure))
            and registration["frozen_at"] <= reserved < exposure, _TRACE)
    reservation_keys = ("blocks", "comparison", "disposition", "first_exposure", "frozen_at",
                        "ordinal", "reserved_at", "reserved_risk")
    reservation, _ = _original_body(trial["reservation"], material, _TRACE, reservation_keys,
                                    f"{stage}-reservation")
    require(campaign["reservations"] == [{**reservation, "original": trial["reservation"]}]
            and (reservation["blocks"], reservation["comparison"], reservation["frozen_at"],
                 reservation["reserved_at"], reservation["first_exposure"])
            == (conditions["cases"], {**comparison_body, "original": registration["comparison"]},
                registration["frozen_at"], reserved, exposure), _TRACE)

    require(type(trial["attempts"]) is list and len(trial["attempts"]) == 1, _TRACE)
    attempt_keys = ("block", *_ARMS)
    attempt = fields(trial["attempts"][0], (*attempt_keys, "original"), _TRACE)
    trace, _ = _original_body(trial["trace"], material, _TRACE, ("attempts",), f"{stage}-trace")
    attempt_source, _ = _original_body(attempt["original"], material, _TRACE, attempt_keys, f"{stage}-attempt")
    require(trace["attempts"] == [attempt["original"]]
            and attempt_source == {key: attempt[key] for key in attempt_keys}, _TRACE)
    block_keys = ("dependence", "observations", "support")
    block = fields(attempt["block"], (*block_keys, "original"), _TRACE)
    require(block["original"] == conditions["cases"][0], _TRACE)
    block_source, _ = _original_body(block["original"], material, _TRACE, block_keys, f"{stage}-block")
    require(block_source == {key: block[key] for key in block_keys}, _TRACE)
    block_inputs = set(_references(block["observations"], read, _TRACE))
    require(block_inputs and block_inputs <= eligible, _TRACE)
    read(block["dependence"])
    support = fields(block["support"], ("event", "footprint", "instrument", "time_window"), _TRACE)
    for reference in support.values():
        read(reference)
    pair = fields(trial["pair"], _ARMS, _ARM)
    arms = {arm: _observation(arm, pair[arm], attempt[arm], registration, stage,
                              material, read, eligible, block_inputs, exposure) for arm in _ARMS}
    # Each subject remains attested by its distinct original observation and registered checkpoint.
    require(arms["baseline"]["observation_sha256"] != arms["candidate"]["observation_sha256"], _ARM)

    require(type(comparison["regressions"]) is list and len(comparison["regressions"]) <= 16, _AXIS)
    axes = [comparison["primary"], *comparison["regressions"]]
    metric, _ = _original_body(conditions["metric"], material, _AXIS, ("axes", "normalization"), "metric")
    require(metric["axes"] == axes and metric["normalization"] == "sum of block weights = 1"
            and type(trial["axes"]) is list and len(axes) == len(trial["axes"]), _AXIS)
    reports = [_axis(axis, claimed, attempt, stage, material)
               for axis, claimed in zip(axes, trial["axes"], strict=True)]
    require(rational(reports[0]["minimum_gain"], 128) > 0
            and len({axis["axis_sha256"] for axis in reports}) == len(reports), _AXIS)
    states = {axis["verdict"] for axis in reports}
    verdict = "adverse" if "adverse" in states else "unresolved" if "unresolved" in states else "met"
    require(trial["verdict"] == verdict, _AXIS)
    report = {"registration_sha256": registration_pin,
              "reservation_sha256": trial["reservation"]["sha256"], "trace_sha256": trial["trace"]["sha256"],
              "block_sha256": block["original"]["sha256"], "evaluator_sha256": conditions["evaluator"]["sha256"],
              "metric_sha256": conditions["metric"]["sha256"],
              "resource_method_sha256": conditions["resource_method"]["sha256"],
              "registered_resource_ceiling": ceiling, "arms": arms, "axes": reports, "discovery_verdict": verdict}
    return report, (registration, campaign, block)


def _review_journal(trial, trial_originals, material, originals, budget):
    registration, campaign, block = trial_originals
    request_raw, report_raw = (material(trial[role]) for role in ("journal_request", "journal_report"))
    prepared = prepare_original_checkpoint_campaign(
        request_raw, report_raw, adopted_request_sha256=trial["journal_request"]["sha256"],
        originals=originals, budget=budget,
    )
    journal = prepared["journal"]
    reservation = trial["reservation"]
    require(journal["campaigns"] == [{**campaign, "original": registration["campaign"]}]
            and journal["roster"]["protected_blocks"] == [block]
            and prepared["issued_reservation"] == reservation
            and prepared["receipts"] == [{"reservation": reservation, "disposition": "completed",
                                          "outcome_original": trial["trace"]}], _JOURNAL)
    return prepared


def _review_confirmation(selected, early, early_originals, confirmed, read, material, originals, budget):
    code = _CONFIRMATION
    confirmed = fields(confirmed, ("approval", "reviewer", "policy", "discovery_released_at", "family_risk", "trial"),
                       code)
    comparison = fields(selected["confirmation"], ("primary", "regressions", "registration", "weights"), code)
    late = fields(confirmed["trial"], _TRIAL, _TRACE)
    early_registration, _, early_block = early_originals
    late_registration = fields(comparison["registration"], (*_REGISTRATION, "original"), code)
    late_conditions = fields(late_registration["conditions"], _CONDITIONS, code)
    require(all(early_registration[arm] == late_registration[arm] for arm in _ARMS)
            and all(early_registration["conditions"][role] == late_conditions[role]
                    for role in _MATCHED)
            and all(selected["discovery"][role] == comparison[role]
                    for role in ("primary", "regressions")), code + "_SCOPE")

    approval, _ = _original_body(confirmed["approval"], material, code, ("scope", "reviewer", "discovery_released_at"),
                                 "confirmation-approval")
    released_at = confirmed["discovery_released_at"]
    reviewer = read(confirmed["reviewer"])
    require(approval == {"scope": selected["confirmation"], "reviewer": confirmed["reviewer"],
                         "discovery_released_at": released_at}
            and reviewer not in {read(early["pair"][arm]["observer"]) for arm in _ARMS}, code + "_APPROVAL")
    require(_natural(released_at) and _natural(late["exposure"])
            and all(early["pair"][arm]["recorded"] <= released_at for arm in _ARMS)
            and released_at < late["exposure"], code + "_CHRONOLOGY")

    early_journal = _review_journal(early, early_originals, material, originals, budget)
    report, late_originals = _review_trial(comparison, late, read, material)
    _, _, late_block = late_originals
    late_journal = _review_journal(late, late_originals, material, originals, budget)
    earlier = _references(early_block["observations"], read, code)
    earlier += _references(early_journal["journal"]["roster"]["development"], read, code)
    for arm in _ARMS:
        earlier += _references(early["pair"][arm]["read_inputs"], read, code)
    protected = _references(late_block["observations"], read, code)
    require(set(earlier).isdisjoint(protected) and early_block["dependence"] != late_block["dependence"]
            and early_block["support"] != late_block["support"], code + "_REUSE")

    policy = confirmed["policy"]
    require(type(policy) is dict, code + "_POLICY")
    require(policy.get("kind") == "fixed", "UNSUPPORTED_MEASURED_GAIN_CONFIRMATION_POLICY")
    fields(policy, ("kind", "original", "blocks"), code + "_POLICY")
    registered_rule, _ = _original_body(policy["original"], material, code, ("blocks", "rule"), "fixed-selection")
    require(policy["original"] == late_journal["journal"]["selection_rule"]
            and _natural(policy["blocks"]) and policy["blocks"] == registered_rule["blocks"] == len(late["attempts"]),
            code + "_POLICY")
    require(rational(confirmed["family_risk"], 128) == rational(late_journal["conditional_family_limit"], 128),
            code + "_RISK")
    verdict = report.pop("discovery_verdict")
    return {**report, "conditional_verdict": verdict, "reviewer_sha256": reviewer,
            "approval_sha256": confirmed["approval"]["sha256"], "discovery_released_at": released_at,
            "protected_input_sha256": protected, "journal_request_sha256": late_journal["request_sha256"],
            "journal_report_sha256": late_journal["report_sha256"], "charged_risk": late_journal["charged_risk"],
            "conditional_family_limit": late_journal["conditional_family_limit"]}


def review_original_measured_gain(request, result, *, request_pin, registration_pin, originals):
    """Review original matched-budget comparisons and keep distinct authority decisions open."""
    selected = fields(decode(request, LIMITS), _WIRE, _REQUEST)
    envelope = fields(decode(result, LIMITS), ("format", "selected", "discovery", "confirmation", "gain",
                                               "validity", "reward", "update"), _REQUEST)
    require(selected["format"] == "geolean-measured-gain-request/1"
            and envelope["format"] == "geolean-measured-gain-result/1" and envelope["selected"] == selected, _REQUEST)
    budget = Budget(LIMITS)
    original = original_reader(originals, {request_pin}, prefix=_PREFIX)

    def read(reference):
        return verify_source_index(reference, original, budget, prefix=_PREFIX)

    def material(reference):
        return original(read(reference), reference["bytes"])

    class SelectedOriginals(dict):
        def __missing__(self, pin):
            return original(pin)

    early = envelope["discovery"]
    discovery, early_originals = _review_trial(selected["discovery"], early, read, material,
                                               expected_registration=registration_pin)
    confirmed = envelope["confirmation"]
    report = {**discovery, "scope": "synthetic_single_registered_discovery_block", "independent_confirmation": "OPEN",
              "scientific_validity": "OPEN", "reward_eligibility": "OPEN", "checkpoint_promotion": "OPEN"}
    final = "unresolved"
    if confirmed is not None:
        confirmation = _review_confirmation(selected, early, early_originals, confirmed, read, material,
                                            SelectedOriginals(), budget)
        report.update(scope="synthetic_single_registered_discovery_and_confirmation_blocks", confirmation=confirmation)
        final = confirmation["conditional_verdict"]
    states = {discovery["discovery_verdict"], final}
    gain = "adverse" if "adverse" in states else "unresolved" if "unresolved" in states else "met"
    require(envelope["gain"] == gain, _PREFIX + "_COMBINED_VERDICT")
    if confirmed is not None:
        report["conditional_gain_verdict"] = gain
    return report
