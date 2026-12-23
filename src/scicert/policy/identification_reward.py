"""Host-scored decision utility under a finite, independently supplied identification reference.

The candidate supplies only its answer and witness IDs. The host supplies the task, a
pinned finite world model and separate observed-value/error records. Source binding
and interval arithmetic do not establish empirical truth, concealed acquisition, native
verification or population validity. This entry point does not issue training credit.
"""
from dataclasses import dataclass, replace
from fractions import Fraction
import re

from ..core.budget import Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..evidence import calibrated_proxy_history, finite_world_measurements, measurement_context
from ..evidence.historical_identification import verify_historical_identification
from ..numerics.rational import format_q, rational
from . import horizon_mean_decisions, probability_range_decisions, reading_conflict_decisions as conflict, refined_decisions
from . import guarded_epoch_decisions, guarded_response_decisions, threshold_passage_decisions
from .finite_research_reward import verify_finite_research_reward as verify_finite_research_reward


TASK = "scicert-identification-decision-task/1"
CALIBRATED_TASK = "scicert-identification-decision-task/2"
COUPLED_TASK = "scicert-identification-decision-task/3"
COUPLED_BOUNDS_TASK = "scicert-identification-decision-task/4"
COUPLED_CONFLICT_TASK = conflict.TASK
COUPLED_REFINEMENT_TASK = refined_decisions.TASK
HORIZON_MEAN_TASK = horizon_mean_decisions.TASK
HORIZON_MEAN_TASKS = tuple(horizon_mean_decisions.REQUEST_FORMATS)
PROBABILITY_RANGE_TASK = probability_range_decisions.TASK
THRESHOLD_PASSAGE_TASK = threshold_passage_decisions.TASK
GUARDED_RESPONSE_TASK = guarded_response_decisions.TASK
GUARDED_EPOCH_TASK = guarded_epoch_decisions.TASK
CLASSIFICATIONS = {COUPLED_CONFLICT_TASK: conflict, PROBABILITY_RANGE_TASK: probability_range_decisions,
                   THRESHOLD_PASSAGE_TASK: threshold_passage_decisions, GUARDED_RESPONSE_TASK: guarded_response_decisions,
                   GUARDED_EPOCH_TASK: guarded_epoch_decisions}
BOUNDED_ESTIMATES = {COUPLED_REFINEMENT_TASK: refined_decisions, **dict.fromkeys(HORIZON_MEAN_TASKS, horizon_mean_decisions)}
COUPLED_TASKS = (COUPLED_TASK, COUPLED_BOUNDS_TASK, COUPLED_CONFLICT_TASK, THRESHOLD_PASSAGE_TASK, GUARDED_RESPONSE_TASK,
                 GUARDED_EPOCH_TASK, *BOUNDED_ESTIMATES)
ANSWER = "scicert-identification-decision-answer/1"
REFERENCE = "scicert-independent-observed-constraint/1"
UTILITY_KINDS = ("point", "set", "reject", "counterexample", "abstain")
_RE = re.compile(r"sha256:[0-9a-f]{64}\Z", re.ASCII)
LIMITS = Limits(bytes=4_000_000, nodes=80_000, string_chars=1200, depth=48)


def _fields(value, fields, code):
    require(type(value) is dict and set(value) == set(fields), code)


def _text(s):
    return type(s) is str and 0 < len(s) <= 160 and s == s.strip()


def _digest(s):
    require(type(s) is str and _RE.fullmatch(s), "IDENTIFICATION_REWARD_DIGEST")


def _read(raw):
    require(type(raw) is bytes, "IDENTIFICATION_REWARD_BYTES")
    return decode(raw, LIMITS)


def _between(value):
    require(type(value) is list and len(value) == 2, "IDENTIFICATION_REWARD_INTERVAL")
    low, high = (rational(s, 256) for s in value)
    require(low <= high, "IDENTIFICATION_REWARD_INTERVAL")
    return low, high


def _declared_sources(value):
    """Collect identities declared by the model and its construction evidence."""
    if type(value) is dict:
        for field in value.values():
            yield from _declared_sources(field)
    elif type(value) is list:
        for entry in value:
            yield from _declared_sources(entry)
    elif type(value) is str and _RE.fullmatch(value):
        yield value


def _facts(task, refs):
    def attachment(key):
        _digest(key)
        raw = refs.get(key)
        require(type(raw) is bytes and len(raw) <= LIMITS.bytes and raw_digest(raw) == key,
                "IDENTIFICATION_REWARD_MISSING_REFERENCE")
        return _read(raw)

    reference = attachment(task["reference_digest"])
    require(type(reference) is dict and "target_transport" not in reference, "IDENTIFICATION_REWARD_REFERENCE_PROFILE")
    is_calibrated = reference.get("format") == calibrated_proxy_history.MODEL
    require(is_calibrated == (task["format"] in (CALIBRATED_TASK, *COUPLED_TASKS)), "IDENTIFICATION_REWARD_REFERENCE_PROFILE")
    if is_calibrated:
        from . import calibrated_decisions
        fact, worlds, obs_identities = calibrated_decisions.prepare(task, reference, refs, attachment)
    elif reference.get("format") in finite_world_measurements.FORMATS:
        fact, worlds, obs_identities = finite_world_measurements.verify(reference, task, attachment)
    else:
        fact, worlds, obs_identities = _historical_facts(task, reference, attachment)
    require(task["prior_worlds"] == sorted(worlds), "IDENTIFICATION_REWARD_INCOMPLETE_PRIOR")
    if task["format"] in CLASSIFICATIONS:
        return fact, worlds, obs_identities
    lo, hi = _between(task["prior_support"])
    prior_intervals = fact.get("prior_intervals", fact.get("prior_enclosed_intervals"))
    if fact.get("result_kind") == "unresolved":
        require(lo < hi, "IDENTIFICATION_REWARD_PRIOR_SUPPORT")
    elif prior_intervals is not None:
        require(lo < hi and all(lo <= a <= b <= hi for a, b in prior_intervals), "IDENTIFICATION_REWARD_PRIOR_SUPPORT")
    else:
        require(lo < hi and all(lo <= w["target_value"] <= hi for w in worlds.values()), "IDENTIFICATION_REWARD_PRIOR_SUPPORT")
    return fact, worlds, obs_identities


def _historical_facts(task, reference, attachment):
    fact = verify_historical_identification(reference)
    target = reference["model"]["target"]
    coordinate = {key: target[key] for key in ("canonical_meaning", "display_unit", "unit_scale", "unit_offset")}
    coordinate["dimension"] = target.get("dimension")
    require(task["target_id"] == target["target_id"] and canonical(task["target_coordinate"], LIMITS) == canonical(coordinate),
            "IDENTIFICATION_REWARD_WRONG_TARGET")
    # Each original measurement is external to both candidate and model-prediction inputs.
    docs = reference["discriminating_observations"]
    obs_identities = [v["source_digest"] for v in docs]
    require(len(set(obs_identities)) == len(docs), "IDENTIFICATION_REWARD_REUSED_REFERENCE")
    sources = {obs["exclusion_assumption_digest"] for obs in docs}
    for field in ("model", "historical_uq", "worlds", "causal_identification"):
        sources.update(_declared_sources(reference[field]))
    require(not sources.intersection(obs_identities), "IDENTIFICATION_REWARD_REFERENCE_LEAKAGE")
    for obs in docs:
        body = attachment(obs["source_digest"])
        expected = {"format": REFERENCE, "observation_id": obs["observation_id"],
                    "target_id": target["target_id"], "target_coordinate": coordinate, "observed_value": obs["observed_value"],
                    "observation_error": obs["observation_error"]}
        if type(body) is dict and body.get("format") == measurement_context.HISTORICAL_FORMAT:
            require(measurement_context.label(body.get("support")), "IDENTIFICATION_REWARD_OBSERVATION_BINDING")
            measurement_context.validate(body.get("context"))
            expected.update(format=measurement_context.HISTORICAL_FORMAT, support=body["support"], context=body["context"])
        require(canonical(body, LIMITS) == canonical(expected), "IDENTIFICATION_REWARD_OBSERVATION_BINDING")
    worlds = {w["world_id"]: w for w in fact["worlds"]}
    return fact, worlds, obs_identities


@dataclass(frozen=True)
class PreparedDecision:
    task_digest: str
    task: dict
    fact: dict
    worlds: dict
    rewards: dict
    challenged: tuple | None
    width: Fraction | None
    prior_values: list | None
    prior_span: Fraction | None


def _numeric_unavailable(prepared):
    kind = prepared.fact.get("result_kind")
    return kind in ("outer-enclosure", "unresolved") or (
        prepared.task["format"] in BOUNDED_ESTIMATES and kind == "empty-world-class")


def _score(action, prepared):
    fact, worlds, width = prepared.fact, prepared.worlds, prepared.width
    category = CLASSIFICATIONS.get(prepared.task["format"])
    if category is not None:
        return category.score(action, prepared)
    if action.get("action") == "classify":
        conflict.classification(action)
        return False, "classify", "this task scores a target or world decision"
    if action == {"action": "abstain"}:
        return False, "abstain", "voluntary abstention supplies no target or world witness"
    if _numeric_unavailable(prepared):
        decision = action.get("action")
        require(decision in (*UTILITY_KINDS, "propose-measurement"), "IDENTIFICATION_REWARD_UNKNOWN_ACTION")
        if prepared.task["format"] in BOUNDED_ESTIMATES:
            conflict._other_action(action)
        return False, decision, "exact attainable targets are unavailable for this reference"
    kind, target_world = prepared.task["kind"], prepared.task["tested_world"]
    retained = {k: worlds[k] for k in fact["retained_worlds"]}
    if "calibrated_finding" in fact:
        from . import calibrated_decisions
        judgement = calibrated_decisions.score(action, prepared)
        if judgement is not None:
            return judgement
    elif "identified_intervals" in fact:
        from . import forward_decisions
        judgement = forward_decisions.score(action, prepared)
        if judgement is not None:
            return judgement
    values = fact.get("identified_target_values", [])
    # Affine conversion can enlarge an exact 256-bit source coordinate in the generic measurement profile.
    answer_bits = 1024 if "measurement_witnesses" in fact else 256
    span = values[-1] - values[0] if values else None
    narrowed = bool(values) and values != prepared.prior_values and span < prepared.prior_span
    decision = action.get("action")
    if decision == "point":
        _fields(action, ("action", "value"), "IDENTIFICATION_REWARD_ANSWER_FIELDS")
        v = rational(action["value"], answer_bits)
        ok = kind == "estimate" and len(values) == 1 and values[0] == v and narrowed
        return ok, "point", "point identified within the reference worlds"
    if decision == "set":
        _fields(action, ("action", "values"), "IDENTIFICATION_REWARD_ANSWER_FIELDS")
        members = action["values"]
        require(type(members) is list and 1 <= len(members) <= 64, "IDENTIFICATION_REWARD_ANSWER_SET")
        members = [rational(s, answer_bits) for s in members]
        require(members == sorted(set(members)), "IDENTIFICATION_REWARD_ANSWER_SET")
        ok = kind == "estimate" and len(values) > 1 and members == values and narrowed and span <= width
        return ok, "set", "exact retained set narrows prior support and meets the requested width"
    if decision == "reject":
        if "observations" in action:
            _fields(action, ("action", "world", "observations"), "IDENTIFICATION_REWARD_ANSWER_FIELDS")
            channels = action["observations"]
            affine = fact.get("reference_format") in (finite_world_measurements.AFFINE_FORMAT, *finite_world_measurements.TRAJECTORY_FORMATS)
            require(_text(action["world"]) and type(channels) is list and 2 <= len(channels) <= (64 if affine else 2)
                    and all(_text(o) for o in channels) and len(set(channels)) == len(channels),
                    "IDENTIFICATION_REWARD_WITNESS")
            world = worlds.get(action["world"])
            ok = (kind == "test-world" and action["world"] == target_world and bool(retained)
                  and world is not None and finite_world_measurements.witnessed_joint_exclusion(world, channels))
            criterion = ("the cited channels jointly exclude the world and each cited channel is necessary"
                         if affine else "the two observed channels require incompatible values of a shared nuisance parameter")
            return ok, "reject", criterion
        _fields(action, ("action", "world", "observation"), "IDENTIFICATION_REWARD_ANSWER_FIELDS")
        require(_text(action["world"]) and _text(action["observation"]), "IDENTIFICATION_REWARD_WITNESS")
        w = worlds.get(action["world"])
        ok = (kind == "test-world" and action["world"] == target_world and bool(retained)
              and w is not None and w["baseline_compatible"] and action["observation"] in w["excluded_by"])
        return ok, "reject", "specified independent constraint excludes the tested baseline-compatible world"
    if decision == "counterexample":
        _fields(action, ("action", "world"), "IDENTIFICATION_REWARD_ANSWER_FIELDS")
        require(_text(action["world"]), "IDENTIFICATION_REWARD_WITNESS")
        w = retained.get(action["world"])
        ok = kind == "test-universal-interval" and w is not None and not prepared.challenged[0] <= w["target_value"] <= prepared.challenged[1]
        return ok, "counterexample", "named retained world contradicts the universal target interval"
    if decision == "abstain":
        _fields(action, ("action", "witness_worlds"), "IDENTIFICATION_REWARD_ANSWER_FIELDS")
        witnesses = action["witness_worlds"]
        require(type(witnesses) is list and len(witnesses) <= 64 and all(_text(k) for k in witnesses)
                and len(set(witnesses)) == len(witnesses), "IDENTIFICATION_REWARD_WITNESS")
        supported = len(witnesses) == 2 and all(k in retained for k in witnesses)
        sep = abs(retained[witnesses[0]]["target_value"] - retained[witnesses[1]]["target_value"]) if supported else 0
        return kind == "estimate" and bool(values) and supported and sep > width, "abstain", "two compatible worlds exceed the task width"
    if decision == "propose-measurement":
        _fields(action, ("action", "observation"), "IDENTIFICATION_REWARD_ANSWER_FIELDS")
        require(_text(action["observation"]), "IDENTIFICATION_REWARD_WITNESS")
        return False, "propose-measurement", "no host-adopted measurement cost, predictive law or expected utility"
    require(False, "IDENTIFICATION_REWARD_UNKNOWN_ACTION")


def prepare(task, references):
    """Open the host task and reconstruct its finite identified set from the original evidence."""
    t = _read(task)
    task_format = t.get("format") if type(t) is dict else None
    if task_format == PROBABILITY_RANGE_TASK:
        return probability_range_decisions.prepare(task, t, references)
    numerical_fields = {CALIBRATED_TASK: ("trajectory_reduction",), **dict.fromkeys(COUPLED_TASKS, ("steps",)),
                        COUPLED_REFINEMENT_TASK: ("coarse_steps", "fine_steps"),
                        COUPLED_CONFLICT_TASK: ("steps", "reading_conflict"),
                        THRESHOLD_PASSAGE_TASK: ("steps", "window", "guard"),
                        GUARDED_RESPONSE_TASK: ("steps", "window", "guard", "response", "acceptable_regions"),
                        GUARDED_EPOCH_TASK: ("steps", "window", "guard", "response", "acceptable_regions",
                                             *guarded_epoch_decisions.EXTRA_FIELDS),
                        **dict.fromkeys(HORIZON_MEAN_TASKS, ("steps", "window"))}
    calibrated = task_format in numerical_fields if type(task_format) is str else False
    category = CLASSIFICATIONS.get(task_format) if calibrated else None
    decision_fields = () if category else ("prior_support", "maximum_useful_width", "tested_world", "universal_interval")
    _fields(t, ("format", "task_id", "kind", "target_id", "target_coordinate", "reference_digest", "prior_worlds",
                "rewards", *decision_fields,
                *(numerical_fields[task_format] if calibrated else ())),
            "IDENTIFICATION_REWARD_TASK_FIELDS")
    require(t["format"] in (TASK, CALIBRATED_TASK, *COUPLED_TASKS) and _text(t["task_id"]), "IDENTIFICATION_REWARD_TASK_BINDING")
    max_originals = guarded_epoch_decisions.MAX_ORIGINALS if task_format == GUARDED_EPOCH_TASK else 194 if calibrated else 129
    require(type(references) is dict and len(references) <= max_originals and all(type(v) is bytes for v in references.values())
            and sum(map(len, references.values())) <= 8_000_000, "IDENTIFICATION_REWARD_REFERENCE_BUDGET")
    prior = t["prior_worlds"]
    require(type(prior) is list and 2 <= len(prior) <= 64 and all(_text(k) for k in prior)
            and prior == sorted(set(prior)), "IDENTIFICATION_REWARD_INCOMPLETE_PRIOR")
    _fields(t["rewards"], ("classify",) if category else UTILITY_KINDS, "IDENTIFICATION_REWARD_UTILITY")
    rewards = {k: rational(v, 128) for k,v in t["rewards"].items()}
    require(all(v >= 0 for v in rewards.values()), "IDENTIFICATION_REWARD_UTILITY")
    width = challenged = None
    if category:
        require(t["kind"] == category.KIND, "IDENTIFICATION_REWARD_KIND")
    else:
        kind = t["kind"]
        width = rational(t["maximum_useful_width"], 256)
        require(width >= 0, "IDENTIFICATION_REWARD_TASK_WIDTH")
        kinds = ("estimate",) if task_format in BOUNDED_ESTIMATES else ("estimate", "test-world", "test-universal-interval")
        require(kind in kinds, "IDENTIFICATION_REWARD_KIND")
        target_world = t["tested_world"]
        require((target_world in prior if kind == "test-world" else target_world is None), "IDENTIFICATION_REWARD_TESTED_WORLD")
        require((t["universal_interval"] is not None) == (kind == "test-universal-interval"), "IDENTIFICATION_REWARD_INTERVAL")
        challenged = _between(t["universal_interval"]) if kind == "test-universal-interval" else None
    fact, worlds, observations = _facts(t, references)
    expected = {t["reference_digest"], *observations, *fact.get("simulation_digests", ())}
    if calibrated:
        expected.update([fact["physical_model"], *fact["calibration_digests"]])
    if task_format == GUARDED_EPOCH_TASK:
        expected.add(fact["observations_digest"])
    require(set(references) == expected, "IDENTIFICATION_REWARD_UNEXPECTED_REFERENCE")
    fact = {**fact, "measurement_digests": sorted(set(observations) - set(fact.get("planned_instrument_digests", ())))}
    if category:
        return PreparedDecision(raw_digest(task), t, fact, worlds, rewards, None, None, None, None)
    lo, hi = _between(t["prior_support"])
    projected = calibrated or "prior_intervals" in fact or "prior_enclosed_intervals" in fact or fact.get("result_kind") == "unresolved"
    prior_values = [] if projected else sorted({w["target_value"] for w in worlds.values()})
    return PreparedDecision(raw_digest(task), t, fact, worlds, rewards, challenged, width, prior_values, hi - lo)


def controls(prepared):
    """Find any warranted, positively rewarded substantive answer and the strongest always-abstain strategy."""
    t, fact, worlds, rewards = prepared.task, prepared.fact, prepared.worlds, prepared.rewards
    category = CLASSIFICATIONS.get(t["format"])
    if category is not None:
        return category.assessable(prepared) and rewards["classify"] > 0, Fraction(0)
    if _numeric_unavailable(prepared):
        return False, 0
    if "calibrated_finding" in fact:
        from . import calibrated_decisions
        return calibrated_decisions.controls(prepared)
    retained = fact["retained_worlds"]
    if "identified_intervals" in fact:
        from . import forward_decisions
        result = forward_decisions.controls(prepared)
        if result is not None:
            return result
    values = fact.get("identified_target_values", [])
    if t["kind"] == "estimate" and values:
        answer = ({"action": "point", "value": format_q(values[0])} if len(values) == 1 else
                  {"action": "set", "values": [format_q(v) for v in values]})
    elif t["kind"] == "test-world" and retained:
        w = worlds[t["tested_world"]]
        if w["excluded_by"]:
            answer = {"action": "reject", "world": t["tested_world"], "observation": w["excluded_by"][0]}
        elif w.get("joint_exclusion"):
            answer = {"action": "reject", "world": t["tested_world"], "observations": w["joint_exclusion"]}
        else:
            answer = None
    elif t["kind"] == "test-universal-interval":
        lo, hi = prepared.challenged
        witness = next((w for w in retained if not lo <= worlds[w]["target_value"] <= hi), None)
        answer = {"action": "counterexample", "world": witness} if witness else None
    else:
        answer = None
    informative = bool(answer and _score(answer, prepared)[0] and rewards[answer["action"]] > 0)
    abstain = rewards["abstain"] if t["kind"] == "estimate" and values and values[-1] - values[0] > prepared.width else Fraction()
    return informative, abstain


def score_prepared(candidate, prepared):
    t, fact = prepared.task, prepared.fact
    continuous = "identified_intervals" in fact or "calibrated_finding" in fact
    c = decode(candidate, replace(LIMITS, string_chars=Limits().string_chars)) if continuous else _read(candidate)
    _fields(c, ("format", "task_digest", "answer"), "IDENTIFICATION_REWARD_CANDIDATE_FIELDS")
    require(c["format"] == ANSWER and c["task_digest"] == prepared.task_digest, "IDENTIFICATION_REWARD_TASK_BINDING")
    require(type(c["answer"]) is dict, "IDENTIFICATION_REWARD_ANSWER_FIELDS")
    witness_diagnostic = None
    try:
        ok, decision, criterion = _score(c["answer"], prepared)
    except VerificationError as error:
        if (t["format"] in CLASSIFICATIONS or "calibrated_finding" not in fact or c["answer"].get("action") != "reject"
                or "observations" not in c["answer"] or (error.status != "RESOURCE_LIMIT"
                and not (t["format"] == COUPLED_BOUNDS_TASK and error.code == "UNRESOLVED_OBLIGATION"))):
            raise
        ok, decision, criterion = False, "reject", "the calibrated joint rejection witness could not be resolved"
        witness_diagnostic = error.diagnostic()
    outer = _numeric_unavailable(prepared)
    category = CLASSIFICATIONS.get(t["format"])
    if category is not None:
        unassessable = not category.assessable(prepared)
        target_scope = {}
    else:
        unassessable = outer or witness_diagnostic is not None
        target_scope = {"prior_support": t["prior_support"], "maximum_useful_width": t["maximum_useful_width"]}
        if t["format"] in BOUNDED_ESTIMATES:
            inhabited, possible = fact["retained_worlds"], fact["possibly_retained_worlds"]
            target_scope.update(inhabited_worlds=inhabited, possibly_retained_worlds=possible)
            if inhabited is not None and inhabited == possible:
                target_scope["retained_worlds"] = inhabited
        else:
            target_scope["possibly_retained_worlds" if outer else "retained_worlds"] = fact["retained_worlds"]
    return {"format": "scicert-finite-identification-decision-utility/1",
            "status": "UNASSESSABLE" if unassessable else "SCORED",
            "utility": None if unassessable else format_q(prepared.rewards[decision] if ok else Fraction(0)),
            **({"witness_diagnostic": witness_diagnostic} if witness_diagnostic is not None else {}),
            "criterion_satisfied": ok,
            "criterion": criterion, "task_digest": prepared.task_digest, "candidate_digest": raw_digest(candidate),
            "reference_digest": t["reference_digest"], "measurement_digests": fact["measurement_digests"], "task_kind": t["kind"],
            "answer_kind": decision, "target_id": t["target_id"],
            **({"decision_quantity": t["quantity"], "decision_unit": t["unit"]} if t["format"] == GUARDED_EPOCH_TASK else {}),
            **{k: t[k] for k in ("target_coordinate", "prior_worlds") if k in t}, **target_scope,
            **projection_finding(fact),
            **({k: fact[k] for k in ("reference_format", "prior_feasible_point")} if "prior_feasible_point" in fact else {}),
            **({("relaxation_witnesses" if outer else "measurement_witnesses"): fact["measurement_witnesses"]}
               if "measurement_witnesses" in fact
               else {} if "calibrated_finding" in fact or "posterior_finding" in fact else {"historical_identification_status": fact["status"]}),
            "scope": "host-adopted task utility conditional on the finite model and supplied measurements",
            "independent_acquisition_established": False, "completeness_of_real_world_class_established": False,
            "empirical_causal_identification_established": False, "identification_status": fact["status"],
            "study_sampling": fact["study_sampling"], "reference_model": fact["model_identity"],
            "scientific_qualification_established": False, "native_verification_established": False,
            "training_credit_granted": False, "promotion_authorized": False}


def evaluate(candidate, *, task, references):
    return score_prepared(candidate, prepare(task, references))


def projection_finding(fact):
    if "posterior_finding" in fact:
        fields = ("posterior_finding", "reference", "reference_format", "physical_model", "wrapper_digests",
                  "calibration_digests", "measurement_digests", "simulation_digests", "probability",
                  "probability_range_query", "probability_status", "result_kind", "diagnostic")
        return {k: fact[k] for k in fields if k in fact}
    if "calibrated_finding" in fact:
        fields = ("calibrated_finding", "result_kind", "reference_format", "physical_model", "calibration_digests",
                  "simulation_digests", "identified_target_intervals", "prior_target_intervals", "target_enclosure_intervals",
                  "prior_target_enclosure_intervals", "diagnostic", "reading_conflict_query", "reading_conflict_status",
                  "passage_status", "guarded_response_status", "guarded_epoch_status", "observations_digest")
        return {k: fact[k] for k in fields if k in fact}
    if fact.get("result_kind") == "unresolved":
        keys = ("result_kind", "diagnostic", "reference_format", "simulation_digests", "planned_instrument_digests")
        return {key: fact[key] for key in keys if key in fact}
    if "identified_intervals" in fact or "enclosed_intervals" in fact:
        from ..evidence.forward_worlds import finding
        return finding(fact)
    return {"retained_values": [format_q(v) for v in fact["identified_target_values"]]}
