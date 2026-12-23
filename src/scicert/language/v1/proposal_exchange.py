"""A single precharged external opportunity. No built-in model, file or acquisition access."""
from dataclasses import asdict, dataclass

from ...campaign.resource_ledger import ResourceLedger
from ...campaign.resources import Dispatch, Usage, address, label, natural
from ...core.codec import raw_digest
from .ast import LanguageError
from .compiler import canonical, decode_json, digest
from .edits import EditPolicy, demand
from .scientific_proposals import LIMITS, Option, PolicySource

TOOL = "scicert.science.proposal"
REQUEST = "scicert-scientific-request/1"
REPLY = "scicert-scientific-reply/1"
REPORT = "scicert-scientific-proposal/1"
LIMIT = 16384


@dataclass(frozen=True)
class Evidence:
    """An independently released ordinal signal. Only these public fields cross the boundary."""
    alias: str
    component: str
    signal: int
    release: str
    role: str = "exposed-development"

    def __post_init__(self):
        demand(label(self.alias) and label(self.component) and type(self.signal) is int
               and abs(self.signal) < 2**50 and address(self.release) and self.role == "exposed-development",
               "RELEASE", "use public development evidence only")

    def public(self):
        return dict(alias=self.alias, component=self.component, signal=self.signal)


def release_diagnosis(report, *, adopted, selections):
    """From a host-approved native diagnosis, expose only named discrepancy directions.

    A negative value puts the whole prediction below the observation.
    Zero means unresolved sign, including a missing observation band.
    The ranking and original aliases stay with the evaluator.
    """
    from .exact_wire import parse_rational
    from .studies.diagnosis import PROFILE
    demand(type(report) is dict and report.get("profile") == PROFILE
           and report.get("observation", {}).get("role") == "exposed-development"
           and digest(report) == adopted and type(selections) is dict and 1 <= len(selections) <= 23,
           "RELEASE", "adopt the original development report before extracting any signal")
    choices = {c["name"]: c for c in report["cases"]}
    evidence = []
    for name, alias in selections.items():
        demand(label(name) and name in choices and label(alias), "RELEASE", "use approved aliases")
        residual = choices[name]["residual"]
        direction = 0
        if residual is not None:
            low, high = map(parse_rational, residual)
            demand(low <= high, "RELEASE", "invalid residual support")
            direction = 1 if low > 0 else -1 if high < 0 else 0
        evidence.append(Evidence(alias, "prediction_minus_reading", direction, adopted))
    return tuple(evidence)


@dataclass(frozen=True)
class Opportunity:
    parent: PolicySource
    policy: EditPolicy
    engine: str
    evidence: tuple[Evidence, ...]
    seed: int
    index: int
    common: int

    def __post_init__(self):
        demand(type(self.parent) is PolicySource and type(self.policy) is EditPolicy
               and self.policy.task == self.parent.identity and self.policy.limits == LIMITS
               and set(self.policy.sites) <= {c.node for c in self.parent.choices}
               and address(self.engine) and self.engine != self.policy.judge
               and type(self.evidence) is tuple and 1 <= len(self.evidence) <= 32
               and all(type(e) is Evidence for e in self.evidence)
               and len({e.alias for e in self.evidence}) == len(self.evidence)
               and natural(self.seed) and natural(self.index) and self.index < self.parent.attempts
               and type(self.common) is int and abs(self.common) < 2**50,
               "OPPORTUNITY", "require the selected parent, separate evaluator and bounded development release")

    @property
    def identity(self):
        return digest(dict(parent=self.parent.identity, policy=self.policy.identity, engine=self.engine,
                           evidence=[asdict(e) for e in self.evidence], seed=self.seed,
                           index=self.index, common=self.common))

    def request(self, budget):
        modes = decode_json(self.parent.state)
        sites = set(self.policy.sites)
        return dict(format=REQUEST, parent=self.parent.identity, seed=self.seed, index=self.index,
                    attempts_left=self.parent.attempts-self.index, budget=budget, common=self.common,
                    current={k: modes[k] for k in sites},
                    choices=[asdict(c) for c in self.parent.choices if c.node in sites and c.value != modes[c.node]],
                    evidence=[e.public() for e in self.evidence], reply=REPLY,
                    rights="propose-only", max_bytes=LIMIT)


@dataclass(frozen=True)
class Admission:
    judge: str
    candidate: str
    admissible: bool
    reason: str
    record: str
    disposition: bytes | None = None

    def __post_init__(self):
        demand(all(address(x) for x in (self.judge, self.candidate, self.record))
               and type(self.admissible) is bool and label(self.reason), "ASSESSMENT", "fixed reviewer required")
        if self.disposition is not None:
            demand(type(self.disposition) is bytes and len(self.disposition) <= 65536,
                   "ASSESSMENT", "retain a bounded disposition")
            record = decode_json(self.disposition)
            demand(type(record) is dict and canonical(record) == self.disposition and digest(record) == self.record
                   and record.get("candidate") == self.candidate
                   and record.get("status") in ("OPEN", "REJECT", "ELIGIBLE_FOR_STUDY")
                   and self.admissible == (record["status"] == "ELIGIBLE_FOR_STUDY"),
                   "ASSESSMENT", "bind the exact candidate and disposition")

    def wire(self):
        record = asdict(self)
        raw = record.pop("disposition")
        if raw is not None:
            record["disposition"] = decode_json(raw)
        return record


def decode_response(raw, request):
    demand(type(raw) is bytes and 0 < len(raw) <= LIMIT, "SIZE", "missing or oversized proposal")
    row = decode_json(raw)
    demand(type(row) is dict and row.get("format") == REPLY and row.get("request") == digest(request)
           and row.get("parent") == request["parent"], "PARENT", "wrong request or stale parent")
    base = {"format", "request", "parent", "action"}
    if row.get("action") == "DECLINE":
        demand(set(row) == base, "DECLINE", "decline carries no data")
        return row
    demand(set(row) == base | {"edit", "evidence", "direction", "contrary"} and row["action"] == "PROPOSE"
           and type(row["edit"]) is dict and type(row["edit"].get("value")) is int
           and row["edit"] in request["choices"], "SITE", "choose exactly one listed change")
    refs = row["evidence"]
    demand(type(refs) is list and 1 <= len(refs) <= len(request["evidence"])
           and all(label(x) for x in refs) and len(set(refs)) == len(refs)
           and set(refs) <= {x["alias"] for x in request["evidence"]},
           "EVIDENCE", "cite released evidence without adding labels")
    demand(type(row["direction"]) is int and type(row["contrary"]) is int
           and row["direction"] in (-1, 1) and row["contrary"] == -row["direction"],
           "EFFECT", "predict a signed component change and its opposing observation")
    return row


def _exchange(slot, ticket, request, agent, judge):
    parent = slot.parent
    result = dict(format=REPORT, authority=slot.identity, ticket=ticket, request=request,
                  parent=parent.identity, model=parent.model.identity, procedure=parent.procedure.identity,
                  accepted=False, measurement_authorized=False, training_authorized=False,
                  promotion_authorized=False, deployment_authorized=False)
    remaining = parent.attempts-slot.index-1
    def finish(status, reason):
        return {**result, "status": status, "reason": reason}
    try:
        action, steps = parent.call("open_slot", position=slot.index, remaining=remaining,
                                    common=slot.common, signals=tuple(e.signal for e in slot.evidence))
        result.update(start=action, policy_steps=steps)
        if action == "DECLINE":
            return finish("DECLINED", "SOURCE_DECLINED")
        if action == "INSPECT":
            return finish("INSPECTED", "RELEASE_ONLY")
        if not request["choices"]:
            return finish("DECLINED", "NO_ALTERNATIVE")
        if agent is None:
            return finish("UNMET_DEPENDENCY", "EXTERNAL_AGENT_UNAVAILABLE")
        # Transport receives bytes only. In particular no judge, closure, ledger or candidate handle.
        try:
            raw = agent(canonical(request))
        except Exception:
            return finish("FAILED", "AGENT_FAILURE")
        result["response_digest"] = raw_digest(raw) if type(raw) is bytes and len(raw) <= LIMIT else None
        response = decode_response(raw, request)
        result["response"] = response
        if response["action"] == "DECLINE":
            return finish("DECLINED", "AGENT_DECLINED")
        option = Option(**response["edit"])
        child, patch = parent.candidate(option, slot.policy)
        result.update(candidate=child.identity, candidate_source=raw_digest(child.source), patch=asdict(patch),
                      changed="procedure" if option.kind == "procedure" else "model",
                      next_model=child.model.identity, next_procedure=child.procedure.identity)
        if judge is None:
            return finish("UNMET_DEPENDENCY", "EVALUATOR_UNAVAILABLE")
        try:
            assess = getattr(judge, "assess", None)
            verdict = assess(slot, child, ticket, request, response) if callable(assess) else judge(child, ticket)
        except LanguageError as error:
            return finish("REFUSED", error.code)
        except Exception:
            return finish("FAILED", "EVALUATOR_FAILURE")
        demand(type(verdict) is Admission and verdict.judge == slot.policy.judge
               and verdict.candidate == child.identity, "JUDGE", "wrong independent evaluation")
        result["evaluation"] = verdict.wire()
        action, steps = parent.call("respond", position=slot.index, remaining=remaining,
                                    kind=option.kind, node=option.node, proposed=option.value,
                                    direction=response["direction"], common=slot.common,
                                    admissible=verdict.admissible)
        result.update(decision=action, policy_steps=steps+result["policy_steps"])
        if not verdict.admissible:
            disposition = result["evaluation"].get("disposition")
            if disposition is not None:
                return finish("UNMET_DEPENDENCY" if disposition["status"] == "OPEN" else "REFUSED", verdict.reason)
            return finish("REFUSED", "EVALUATOR_VETO")
        if action == "AGAIN":
            return finish("REQUEST_NEXT" if remaining else "EXHAUSTED", "NO_SLOT_REFILL")
        if action == "DECLINE":
            return finish("DECLINED", "SOURCE_DECLINED")
        result["accepted"] = True
        return finish("ACCEPTED_FOR_STUDY", "CANDIDATE_ONLY")
    except LanguageError as error:
        return finish("REFUSED", error.code)


def exchange(slot, *, adopted, ledger, reservation, agent=None, judge=None):
    """Trusted host selects the transport, isolated evaluator and resource plan before admission."""
    demand(type(slot) is Opportunity and slot.identity == adopted and type(ledger) is ResourceLedger
           and type(reservation) is Dispatch and reservation.context == adopted
           and reservation.slot.seed == slot.seed and reservation.cpu_ms > 0 and not reservation.evidence
           and reservation.input_tokens > 0 and reservation.generated_tokens > 0
           and slot.index == reservation.slot.round*ledger.plan.slots + reservation.slot.index
           and ledger.plan.rounds*ledger.plan.slots == slot.parent.attempts
           and ledger.plan.identity == slot.policy.budget and reservation.slot.target == slot.policy.comparison
           and reservation.operation == digest({"exchange": TOOL, "cell": asdict(reservation.slot)}),
           "RESERVATION", "reserve exactly this adopted opportunity without additional evidence access")
    ledger.plan.require_tool(reservation, TOOL, slot.engine)
    demand(not ledger.calls(reservation.slot), "USED", "no replacement call for an occupied cell")
    request = slot.request(asdict(reservation.ceiling(ledger.plan)))
    def status(r):
        return ("SUCCESS" if r["accepted"] else "FAILED" if r["status"] in {"FAILED", "UNMET_DEPENDENCY"}
                else "NO_OP" if r["status"] in {"INSPECTED", "DECLINED"} else "REJECTED")
    # Do not reclaim unused budget or retry the same operation. Lost workers leave a live reservation.
    result = ledger.dispatch(reservation, lambda t: _exchange(slot, t, request, agent, judge),
                             classify=status, measure=Usage, output_identity=digest)
    ledger.close(reservation.slot, status(result))
    return result
