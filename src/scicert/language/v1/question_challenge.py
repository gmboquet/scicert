"""Bounded choice of a discriminating question with no implicit probability model."""
from __future__ import annotations

from dataclasses import asdict, dataclass, replace

from ...campaign.resource_ledger import ResourceLedger
from ...campaign.resources import Dispatch, Resources, Usage, UNITS, natural
from ...core.codec import raw_digest
from ...core.errors import VerificationError
from .compiler import canonical, decode_json, digest, implementation_identity
from .integer_branches import Unresolved, Work
from .question_identity import _pin
from .question_support import need
from .runtime import encode_value

ROUTES = {
    "deduction": {"finite_deduction", "necessary_exclusion", "bound", "derivation"},
    "counterexample": {"counterexample", "finite_deduction"},
    "acquisition": {"observation"},
    "representation": {"derivation", "finite_deduction", "bound"},
    "construction": {"artifact", "witness"},
}


@dataclass(frozen=True)
class Action:
    """Alternative expressions predict the truth of one evaluator-selected proposition."""

    name: str
    kind: str
    claim: str
    assignment: bytes
    request: Dispatch

    def __post_init__(self):
        need(type(self.name) is str and 0 < len(self.name.strip()) <= 128 and self.kind in ROUTES,
             "CHALLENGE_KIND", "name a supported action")
        _pin(self.claim)
        need(type(self.assignment) is bytes and 0 < len(self.assignment) <= 65536
             and type(self.request) is Dispatch and self.request.context == raw_digest(self.assignment)
             and self.request.tool == "scicert.challenge." + self.kind,
             "CHALLENGE_ACTION", "bind the source assignment and registered tool")
        if self.kind == "acquisition":
            need(len(self.request.evidence) == 1, "CHALLENGE_READ", "reserve the exact sealed original")

    @property
    def spec(self):
        return {"name": self.name, "kind": self.kind, "claim": self.claim, "request": self.request.record()}


@dataclass(frozen=True)
class Policy:
    attempt: str
    source: str
    inputs: str
    scope: str
    plan: str
    actions: tuple[Action, ...]
    value_per_exclusion: int
    prices: Resources

    def __post_init__(self):
        for key in (self.attempt, self.source, self.inputs, self.plan):
            _pin(key)
        need(type(self.scope) is str and self.scope.strip() and type(self.actions) is tuple
             and 0 < len(self.actions) <= 32 and all(type(a) is Action for a in self.actions),
             "CHALLENGE_SET", "select one to 32 original challenges")
        need(natural(self.value_per_exclusion) and self.value_per_exclusion > 0
             and type(self.prices) is Resources and all(natural(p) for p in asdict(self.prices).values()),
             "CHALLENGE_COST", "declare nonnegative integer prices in one planning unit")
        need(len({a.name for a in self.actions}) == len(self.actions)
             and len({a.request.operation for a in self.actions}) == len(self.actions)
             and all(a.request.attempt == self.attempt for a in self.actions),
             "CHALLENGE_IDENTITY", "give each option a distinct name and operation in one attempt")

    @property
    def identity(self):
        return digest({"format": "scicert-challenge-policy/1", "attempt": self.attempt,
                       "source": self.source, "inputs": self.inputs, "scope": self.scope, "plan": self.plan,
                       "actions": [a.spec for a in self.actions], "value": self.value_per_exclusion,
                       "prices": asdict(self.prices), "order": "worst-case-net-then-declaration"})


def _rivals(review):
    names = tuple(name for name, kind in review._roles.items() if kind == "alternative")
    need(2 <= len(names) <= 64, "CHALLENGE_RIVALS", "declare two to 64 competing predictions")
    return names


def _option(review, action, resources, work, names, available):
    row = {"action": action.name, "kind": action.kind, "claim": action.claim, "eligible": False}
    if not available:
        return {**row, "reason": "UNAVAILABLE"}
    prior = review.book.review()
    if prior.contains_claim(action.claim):
        return {**row, "reason": "PREVIOUSLY_EXAMINED"}
    if action.kind == "acquisition":
        original = action.request.evidence[0]
        if not review._limit or prior.has_original(original) or original in review._seen:
            return {**row, "reason": "NO_FRESH_ACCESS"}
    preview = resources.preview(action.request)
    if not preview["admissible"]:
        return {**row, "reason": "UNAFFORDABLE", "limit": [preview["scope"], preview["unit"]]}
    work.spend(len(names))
    failed, values = review._evaluate(decode_json(action.assignment), names, work=work)
    if failed is not None:
        return {**row, "reason": "INADMISSIBLE_ASSIGNMENT", "failed": failed}
    # Preserve equal predictions as distinct labels. There is no implicit
    # conversion from a numerical discrepancy to a true/false observation.
    if not all(type(v) is bool for v in values):
        keys = [digest(encode_value(v)) for v in values]
        return {**row, "reason": "EQUIVALENT" if len(set(keys)) == 1 else "NO_BOOLEAN_RULE",
                "predictions": dict(zip(names, keys))}
    predictions = dict(zip(names, values))
    exclusions = {label: [k for k in names if predictions[k] != truth]
                  for label, truth in (("SUPPORT", True), ("CONTRADICT", False))}
    return {**row, "eligible": True, "ceiling": preview["ceiling"], "predictions": predictions,
            "exclude_if": {**exclusions, "OPEN": [], "FAILED": []},
            "guaranteed_if_decisive": min(map(len, exclusions.values()))}


def _rank(review, policy, resources, planning, handlers, names, ticket):
    work = Work(planning.cpu_ms)
    options, best, score = [], None, 0
    try:
        for action in policy.actions:
            work.spend()
            row = _option(review, action, resources, work, names, callable(handlers.get(action.name)))
            options.append(row)
            if row["eligible"]:
                cost = sum(row["ceiling"][unit] * getattr(policy.prices, unit) for unit in UNITS)
                net = row["guaranteed_if_decisive"] * policy.value_per_exclusion - cost
                row.update(cost=str(cost), net=str(net))
                if net > score:
                    best, score = action.name, net
    except (Unresolved, RecursionError):
        return {"status": "EXHAUSTED", "options": options, "action": None, "steps": work.used,
                "planning": ticket, "policy": policy.identity}
    signatures = {}
    for name in names:
        signature = tuple(r["predictions"][name] for r in options if r["eligible"])
        signatures.setdefault(signature, []).append(name)
    return {"status": "SELECTED" if best else "ABSTAIN", "options": options, "action": best,
            "planning": ticket, "policy": policy.identity, "steps": work.used,
            "indistinguishable": [group for group in signatures.values() if len(group) > 1]}


def _outcome(review, action, ticket, finding):
    """Admit only a freshly checked answer to the frozen proposition."""
    if finding is None:
        return "FAILED"
    record = review.book.read(_pin(finding))
    claim = record["claim"]
    need(record["claim_id"] == action.claim and ticket in record["direct_basis"]
         and record["route"] in ROUTES[action.kind] and record["authority"] == review._authority
         and all(claim[k] == review._scope[k] for k in ("comparison", "inputs", "scope")),
         "CHALLENGE_LINK", "result does not answer this exact registered challenge")
    if action.kind == "acquisition":
        need(record["original"] == action.request.evidence[0]
             and record["detail"].get("signed_selection") in record["direct_basis"],
             "CHALLENGE_CUSTODY", "missing independent opening or different measurement")
    edge = record["current_edge"]
    return edge if edge in ("SUPPORT", "CONTRADICT") else "OPEN"


def current_possibilities(review, policy, resources, *, seal, reservation, finding):
    """Re-read the paid commitment and live witness. No old elimination is trusted."""
    body = decode_json(seal)
    need(body["policy"] == policy.identity and body["decision"]["policy"] == policy.identity
         and policy.plan == resources.plan.identity and policy.attempt == review.attempt.identity
         and policy.source == review._source and policy.inputs == review._scope["inputs"]
         and policy.scope == review._scope["scope"],
         "CHALLENGE_POLICY", "challenge belongs to another selection")
    action = next((a for a in policy.actions if a.name == body["decision"]["action"]), None)
    need(action is not None and action.spec == body["action"], "CHALLENGE_ACTION", "action differs from seal")
    calls = resources.calls(action.request.slot)
    plans = [r for r in calls if r["ticket"] == body["decision"]["planning"]]
    need(len(plans) == 1 and plans[0]["request"]["context"] == policy.identity
         and plans[0]["request"]["tool"] == "scicert.challenge" and plans[0]["completion"]
         and plans[0]["completion"]["outcome"] == "SUCCESS"
         and plans[0]["completion"].get("output") == digest(body["decision"]),
         "CHALLENGE_DECISION", "decision differs from the settled plan")
    entries = [r for r in calls if r["ticket"] == reservation]
    need(len(entries) == 1 and entries[0]["request"] ==
         replace(action.request, context=raw_digest(seal)).record() and entries[0]["completion"] is not None,
         "CHALLENGE_SEAL", "missing or altered commitment")
    receipt = entries[0]["completion"]
    edge = "FAILED"
    need(receipt.get("output") == finding, "CHALLENGE_RESULT", "different result from the settled call")
    if receipt["outcome"] == "SUCCESS" and not receipt["overrun"]:
        edge = _outcome(review, action, reservation, finding)
    chosen = next(r for r in body["decision"]["options"] if r["action"] == action.name)
    excluded = chosen["exclude_if"][edge]
    return {"status": edge, "finding": finding, "excluded": excluded,
            "remaining": [n for n in _rivals(review) if n not in excluded], "unknown_possible": True}


def challenge(review, policy, *, adopted_digest, resources, planning, handlers):
    """Plan under a separate reservation. Never call the chosen handler before sealing."""
    from .question_evidence import QuestionReview

    need(type(review) is QuestionReview and type(policy) is Policy and type(resources) is ResourceLedger
         and type(planning) is Dispatch and type(handlers) is dict and policy.identity == _pin(adopted_digest),
         "CHALLENGE_POLICY", "supply the adopted policy, handlers and shared resource history")
    need((policy.attempt, policy.source, policy.inputs, policy.scope, policy.plan) ==
         (review.attempt.identity, review._source, review._scope["inputs"], review._scope["scope"],
          resources.plan.identity), "CHALLENGE_SCOPE", "source, scope, attempt or allocation changed")
    need(planning.attempt == policy.attempt and planning.context == policy.identity
         and planning.slot.target == policy.source and planning.cpu_ms > 0 and not planning.evidence
         and all(a.request.slot == planning.slot and a.request.operation != planning.operation
                 and a.request.cpu_ms > 0 for a in policy.actions),
         "CHALLENGE_PLAN", "charge planning and the selected challenge against one slot")
    implementation = digest(implementation_identity())
    resources.plan.require_tool(planning, "scicert.challenge", implementation)
    for action in policy.actions:
        resources.plan.require_tool(action.request, "scicert.challenge." + action.kind, implementation)
    names = _rivals(review)
    result = {"format": "scicert-question-challenge/1", "remaining": list(names), "unknown_possible": True,
              "excluded": [], "reward": None, "promotion_authorized": False, "policy": policy.identity}
    try:
        decision = resources.dispatch(
            planning, lambda ticket: _rank(review, policy, resources, planning, handlers, names, ticket),
            classify=lambda r: {"SELECTED": "SUCCESS", "ABSTAIN": "NO_OP",
                                "EXHAUSTED": "EXHAUSTED"}[r["status"]], measure=Usage,
            output_identity=digest,
        )
    except VerificationError as error:
        if error.code != "RESOURCE_EXHAUSTED":
            raise
        return {**result, "status": "EXHAUSTED"}
    result.update(decision)
    if decision["action"] is None:
        return result

    action = next(a for a in policy.actions if a.name == decision["action"])
    # The committed SQLite reservation stores this digest before control
    # reaches the reader. Retain the exact preimage for later inspection.
    seal = canonical({"format": "scicert-challenge-seal/1", "policy": policy.identity,
                      "decision": decision, "action": action.spec})
    dispatch = replace(action.request, context=raw_digest(seal))
    result["seal"] = decode_json(seal)
    result["commitment"] = dispatch.context

    def execute(ticket):
        result["reservation"] = ticket
        finding = handlers[action.name](action, ticket, seal)
        return finding, _outcome(review, action, ticket, finding)

    try:
        finding, _ = resources.dispatch(
            dispatch, execute, classify=lambda pair: "FAILED" if pair[1] == "FAILED" else "SUCCESS",
            measure=Usage, output_identity=lambda pair: pair[0],
        )
    except VerificationError as error:
        if error.code != "RESOURCE_EXHAUSTED":
            raise
        return {**result, "status": "EXHAUSTED"}
    result.update(current_possibilities(review, policy, resources, seal=seal,
                                        reservation=result["reservation"], finding=finding))
    return result
