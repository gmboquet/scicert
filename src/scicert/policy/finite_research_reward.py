"""Score an adopted panel of research answers against exact original finite targets."""

from collections.abc import Mapping

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..evidence.finite_historical_worlds import JOINT_RESULT, verify_finite_historical_worlds
from ..evidence.finite_target_map import FiniteState, read_finite_predicate, read_finite_target
from ..evidence.geolean_handoff_common import LIMITS, fields, original_reader, verify_source_index
from ..numerics.rational import format_q, rational

REQUEST = "scicert-finite-research-reward-request/1"
TASK = "scicert-finite-research-task/1"
HISTORICAL_TASK = "scicert-finite-research-task/2"
POLICY = "scicert-finite-research-reward-policy/1"
ANSWER = "scicert-finite-research-answer/1"
PROPOSAL = "scicert-finite-research-measurement/1"
EVIDENCE = "scicert-finite-research-measurement-evidence/1"
PLANNED = "scicert-finite-research-planned-utility/1"
OBSERVED = "scicert-finite-research-observed-utility/1"
RECORD = "scicert-finite-research-utility-record/1"
RESULT = "scicert-finite-research-reward-result/1"
_PREFIX = "FINITE_RESEARCH_REWARD"
_DECISIONS = ("point", "identified-set", "counterexample", "rejection", "abstention")
_ANSWER_FIELDS = {
    "point": ("value",),
    "identified-set": ("lower", "upper"),
    "counterexample": ("state",),
    "rejection": (),
    "abstention": (),
    "measurement": ("proposal",),
}


def _number(value, budget):
    return budget.fraction(rational(value, budget.limits.input_integer_bits))


def _record(ref, kind, names, original, budget, code):
    pin, raw = original(ref)
    value = fields(decode(raw, budget.limits), ("format", *names), code)
    require(value["format"] == kind, code)
    return pin, value


def _bound_record(value, refs, budget, code):
    for name, ref in refs.items():
        require(canonical(value[name], budget.limits) == canonical(ref, budget.limits), code)


def _policy(ref, task, original, budget):
    code = _PREFIX + "_POLICY"
    pin, policy = _record(ref, POLICY, ("task", "lower", "upper", "useful_width", "rewards"), original, budget, code)
    _bound_record(policy, {"task": task}, budget, code)
    lower, upper, width = (_number(policy[name], budget) for name in ("lower", "upper", "useful_width"))
    require(lower < upper and 0 < width < budget.fraction(upper - lower), code)
    rewards = fields(policy["rewards"], _DECISIONS, code)
    amounts = {kind: _number(amount, budget) for kind, amount in rewards.items()}
    require(0 <= amounts["abstention"] < min(amounts[kind] for kind in _DECISIONS[:-1]), code)
    return pin, lower, upper, width, amounts


def _supported(kind, choice, states, values, width, hypothesis, original, budget):
    if not values:
        return False
    if kind == "point":
        selected = _number(choice["value"], budget)
        return values == [selected]
    if kind == "identified-set":
        lower, upper = (_number(choice[key], budget) for key in ("lower", "upper"))
        return lower == values[0] and upper == values[-1] and 0 < budget.fraction(upper - lower) <= width
    if kind == "counterexample":
        state_pin, _ = original(choice["state"])
        return state_pin in states and not hypothesis(states[state_pin].value)
    if kind == "rejection":
        budget.tick(len(states))
        return all(not hypothesis(state.value) for state in states.values())
    return budget.fraction(values[-1] - values[0]) > width


def _measurement(task, proposal, evidence_ref, original, budget):
    code = _PREFIX + "_UTILITY"
    proposal_pin, measurement = _record(proposal, PROPOSAL, ("task", "design"), original, budget, code)
    _bound_record(measurement, {"task": task}, budget, code)
    design_pin, _ = original(measurement["design"])
    if evidence_ref is None:
        return None
    evidence_pin, evidence = _record(evidence_ref, EVIDENCE, ("task", "proposal", "kind", "comparison"),
                                     original, budget, code)
    refs = {"task": task, "proposal": proposal}
    _bound_record(evidence, refs, budget, code)
    if evidence["kind"] == "planned":
        inputs = ("basis", "unit", "probability", "yes", "no", "baseline", "cost")
        comparison_pin, comparison = _record(evidence["comparison"], PLANNED, inputs, original, budget, code)
        original(comparison["basis"])
        probability, yes, no, baseline, cost = (
            _number(comparison[key], budget) for key in ("probability", "yes", "no", "baseline", "cost")
        )
        require(0 <= probability <= 1 and 0 <= cost, code)
        yes_value = budget.fraction(probability * yes)
        no_value = budget.fraction((1 - probability) * no)
        gain = budget.fraction(yes_value + no_value - baseline - cost)
        kind = "planned-information"
    else:
        require(evidence["kind"] == "observed", code)
        inputs = ("unit", "baseline", "independent", "cost")
        comparison_pin, comparison = _record(evidence["comparison"], OBSERVED, inputs, original, budget, code)
        values, record_pins, observation_pins = [], set(), set()
        for role in ("baseline", "independent"):
            record_pin, record = _record(comparison[role], RECORD,
                                         ("task", "proposal", "role", "unit", "utility", "observation"),
                                         original, budget, code)
            _bound_record(record, refs, budget, code)
            require(record["role"] == role and record["unit"] == comparison["unit"], code)
            observation_pin, _ = original(record["observation"])
            record_pins.add(record_pin)
            observation_pins.add(observation_pin)
            values.append(_number(record["utility"], budget))
        occupied = record_pins | {design_pin, comparison_pin, evidence_pin, task["sha256"], proposal_pin}
        require(len(record_pins) == len(observation_pins) == 2 and observation_pins.isdisjoint(occupied),
                _PREFIX + "_COMPARISON")
        cost = _number(comparison["cost"], budget)
        require(0 <= cost, code)
        gain = budget.fraction(values[1] - values[0] - cost)
        kind = "observed-information"
    unit = comparison["unit"]
    require(type(unit) is str and bool(unit.strip()) and unit == unit.strip(), code)
    if gain <= 0:
        return None
    return {"kind": kind, "utility": format_q(gain), "unit": unit, "informative": kind == "observed-information",
            "proposal_sha256": proposal_pin, "design_sha256": design_pin, "evidence_sha256": evidence_pin,
            "comparison_sha256": comparison_pin}


def _historical_target(task, original, attachments, restricted, budget):
    code = _PREFIX + "_HISTORICAL_IDENTIFICATION"
    pin, raw = original(task["identification"])
    coordinate, _ = original(task["coordinate"])
    checked = verify_finite_historical_worlds(
        raw, adopted_digest=pin, attachments=attachments, restricted=restricted, budget=budget,
    )
    require(checked["format"] == JOINT_RESULT and checked["claim_kind"] == "identified-set"
            and checked["target_coordinate_sha256"] == coordinate, code)
    states = {}
    if checked["claim_supported"]:
        for name, world in checked["compatible"].items():
            value = _number(checked["compatible_target_values"][name], budget)
            states[world] = FiniteState(value, value)
    scope = {
        "identification_request_sha256": pin,
        "identification_supported": checked["claim_supported"],
        "compatible_worlds": checked["compatible"],
        "authority": checked["authority"],
        "uncertainty_channels": {
            role: {"premise_sha256": premise, "basis_sha256": checked["fitted_sources"][role]}
            for role, premise in checked["fitted_premises"].items()
        },
        "predictive_fit": {"premise_sha256": checked["predictive_fit_premise_sha256"],
                           "basis_sha256": checked["predictive_fit_source_sha256"]},
        "uniform_discrepancy": checked["joint_world"],
        "held_out_reading": checked["reading"],
        "empirical_causal_authority_established": checked["empirical_causal_authority_established"],
        "native_kernel_checked": checked["native_kernel_checked"],
    }
    return checked["study_sha256"], coordinate, states, scope


def _historical_supported(kind, choice, objective, states, values, width, hypothesis, original, budget):
    code = _PREFIX + "_HISTORICAL_ANSWER"
    if kind == "identified-set":
        members = choice["values"]
        require(type(members) is list and len(members) <= budget.limits.objects, code)
        declared = [_number(member, budget) for member in members]
        return objective == "estimate" and declared == values and _supported(
            kind, choice, states, values, width, hypothesis, original, budget,
        )
    if kind == "abstention":
        witnesses = choice["states"]
        require(type(witnesses) is list and len(witnesses) == 2, code)
        before, after = [original(ref)[0] for ref in witnesses]
        return (objective == "estimate" and before in states and after in states and before != after
                and budget.fraction(abs(states[before].output - states[after].output)) > width)
    expected = "estimate" if kind == "point" else "falsification"
    return objective == expected and _supported(kind, choice, states, values, width, hypothesis, original, budget)


def _case(row, original, attachments, restricted, budget):
    code = _PREFIX + "_CASE"
    fields(row, ("task", "policy", "answer", "measurement_evidence"), code)
    task_pin, raw = original(row["task"])
    task = decode(raw, budget.limits)
    require(type(task) is dict and task.get("format") in (TASK, HISTORICAL_TASK), code)
    historical = task["format"] == HISTORICAL_TASK
    scope = None
    if historical:
        fields(task, ("format", "identification", "coordinate", "hypothesis", "objective"), code)
        require(task["objective"] in ("estimate", "falsification"), code)
        target, coordinate, states, scope = _historical_target(task, original, attachments, restricted, budget)
    else:
        fields(task, ("format", "target", "hypothesis"), code)
        coordinate, states = read_finite_target(task["target"], original, budget)
        target = task["target"]["sha256"]
    _, hypothesis_raw = original(task["hypothesis"])
    hypothesis = read_finite_predicate(decode(hypothesis_raw, budget.limits), budget)
    policy_pin, lower, upper, width, amounts = _policy(row["policy"], row["task"], original, budget)
    values = sorted({state.output for state in states.values()})
    require(not values or lower <= values[0] <= values[-1] <= upper, _PREFIX + "_SEARCH_RANGE")
    answer_pin, raw = original(row["answer"])
    answer = fields(decode(raw, budget.limits), ("format", "task", "kind", "answer"), code)
    require(answer["format"] == ANSWER and type(answer["kind"]) is str and answer["kind"] in _ANSWER_FIELDS, code)
    _bound_record(answer, {"task": row["task"]}, budget, code)
    kind = answer["kind"]
    extra = {"identified-set": ("values",), "abstention": ("states",)} if historical else {}
    choice = fields(answer["answer"], (*_ANSWER_FIELDS[kind], *extra.get(kind, ())), code)
    credit = None
    evidence = row["measurement_evidence"]
    supported = False
    if kind == "measurement":
        require(not historical, _PREFIX + "_HISTORICAL_ANSWER")
        credit = _measurement(row["task"], choice["proposal"], evidence, original, budget)
    else:
        require(evidence is None, _PREFIX + "_UTILITY")
        supported = (_historical_supported(
            kind, choice, task["objective"], states, values, width, hypothesis, original, budget,
        ) if historical else _supported(kind, choice, states, values, width, hypothesis, original, budget))
        if supported:
            identification = scope["identification_request_sha256"] if historical else target
            credit = {"kind": kind, "utility": format_q(amounts[kind]), "informative": kind != "abstention",
                      "evidence_sha256": identification}
    result = {
        "task_sha256": task_pin, "policy_sha256": policy_pin, "answer_sha256": answer_pin,
        "target_sha256": target, "hypothesis_sha256": task["hypothesis"]["sha256"],
        "coordinate_sha256": coordinate, "realized_values": [format_q(value) for value in values],
        "answer_kind": kind, "credit": credit,
    }
    if historical:
        result["identification"] = scope
        result["objective"] = task["objective"]
        result["reward_eligibility"] = {
            "model-conditional-scientific-feedback/v1": supported and amounts[kind] > 0,
            "empirical-scientific-discovery/v1": False,
            "production-decision/v1": False,
            "training-reward/v1": False,
        }
    return result


def verify_finite_research_reward(request, *, adopted_digest, attachments, restricted=(), budget=None):
    """Reconstruct decision and measurement credit, then evaluate the selected informative quota."""
    budget = budget or Budget(LIMITS)
    code = _PREFIX + "_SELECTION"
    require(type(request) is bytes and len(request) <= budget.limits.bytes and isinstance(attachments, Mapping), code)
    pin = raw_digest(request)
    blocked = frozenset(restricted)
    require(pin == adopted_digest and pin not in blocked, code)
    selection = fields(decode(request, budget.limits), ("format", "minimum_informative", "cases"), code)
    cases, minimum = selection["cases"], selection["minimum_informative"]
    require(selection["format"] == REQUEST and type(cases) is list and 1 <= len(cases) <= budget.limits.objects
            and type(minimum) is int and 0 < minimum, code)
    read = original_reader(attachments.__getitem__, blocked | {pin}, prefix=_PREFIX)

    def original(ref):
        identity = verify_source_index(ref, read, budget, prefix=_PREFIX)
        return identity, read(identity, ref["bytes"])

    scored, seen = [], set()
    for row in cases:
        case = _case(row, original, attachments, blocked | {pin}, budget)
        identity = case["target_sha256"], case["hypothesis_sha256"]
        require(identity not in seen, _PREFIX + "_DUPLICATE_TASK")
        seen.add(identity)
        scored.append(case)
    informative = sum(row["credit"] is not None and row["credit"]["informative"] for row in scored)
    result = {
        "format": RESULT, "status": "LOCAL_FINITE_RESEARCH_REWARD_CHECKED", "request_sha256": pin,
        "minimum_informative": minimum, "informative_count": informative, "quota_met": informative >= minimum,
        "authority": "model-conditional", "cases": scored, "native_kernel_checked": False,
        "training_credit_granted": False, "promotion_authorized": False,
    }
    canonical(result, budget.limits)
    return result
