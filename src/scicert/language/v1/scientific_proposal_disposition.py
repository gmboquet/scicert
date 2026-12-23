"""Host assessment of a bounded scientific proposal against an adopted development comparison."""

from dataclasses import asdict, dataclass

from scicert.campaign.resource_ledger import ResourceLedger
from scicert.campaign.resources import address
from scicert.core.codec import raw_digest

from .ast import LanguageError
from .compiler import canonical, decode_json, digest, replay_source
from .edits import demand
from .exact_wire import parse_rational
from .proposal_exchange import Admission
from .question_challenge import Policy, current_possibilities
from .question_evidence import QuestionReview
from .question_findings import Findings
from .question_progress import ProgressRules, Side, compare
from .runtime import Limits
from .scientific_diagnostic_proposals import DiagnosisProposalScope


FORMAT = "scicert-scientific-proposal-disposition/1"
RELEASE = "scicert-scientific-proposal-assessment-release/1"
EVALUATION = "scicert-scientific-matched-evaluation-plan/1"


@dataclass(frozen=True)
class MatchedPlan:
    """The evaluator owns a fixed question and the same exact inputs for both solvers."""

    question: bytes
    name: str
    rules: ProgressRules
    objective: str
    question_inputs: bytes
    program_inputs: bytes
    custody: str
    limits: Limits
    binding: str = "result"
    dependencies: tuple[bytes, ...] = ()

    def __post_init__(self):
        demand(type(self.question) is bytes and bool(self.question)
               and type(self.dependencies) is tuple and all(type(raw) is bytes for raw in self.dependencies)
               and type(self.rules) is ProgressRules and self.rules.artifact
               and self.rules.scope == "exposed-development" and not (self.rules.bounds or self.rules.possibilities
               or self.rules.forecast_rule or self.rules.loss_table or self.rules.budget)
               and self.rules.inputs == raw_digest(self.question_inputs)
               and all(type(value) is str and bool(value.strip()) for value in (self.name, self.objective, self.binding))
               and type(self.limits) is Limits and address(self.custody),
               "MATCH_PLAN", "use a fixed development question, inputs, objective and bounded execution")
        for raw in (self.question_inputs, self.program_inputs):
            value = decode_json(raw)
            demand(type(value) is dict and canonical(value) == raw, "MATCH_INPUTS", "keep exact evaluator inputs")

    @property
    def identity(self):
        return digest({"format": EVALUATION, "question": raw_digest(self.question), "name": self.name,
                       "dependencies": [raw_digest(raw) for raw in self.dependencies], "rules": self.rules.identity,
                       "objective": self.objective, "question_inputs": raw_digest(self.question_inputs),
                       "program_inputs": raw_digest(self.program_inputs), "custody": self.custody,
                       "binding": self.binding, "limits": asdict(self.limits)})


@dataclass(frozen=True)
class PaidDiscriminator:
    """Exact settled development acquisition. This object has no observation reader."""

    review: QuestionReview
    policy: Policy
    resources: ResourceLedger
    seal: bytes
    reservation: str
    finding: str | None

    @property
    def identity(self):
        demand(type(self.review) is QuestionReview and type(self.policy) is Policy
               and type(self.resources) is ResourceLedger and type(self.seal) is bytes and address(self.reservation)
               and (self.finding is None or address(self.finding)),
               "MATCH_CHALLENGE", "supply the existing adopted and settled challenge")
        return digest({"policy": self.policy.identity, "seal": raw_digest(self.seal), "ticket": self.reservation,
                       "finding": self.finding, "question": self.review._source,
                       "plan": self.resources.plan.identity})


@dataclass(frozen=True)
class MatchedEvidence:
    """Original trial receipts and one detached development-release assessment."""

    parent_receipt: bytes
    candidate_receipt: bytes
    discriminator: PaidDiscriminator | None
    endorsement: tuple


def assessment_release_statement(judge, slot, child, evidence):
    """Bind original execution receipts and the independently released discriminator."""
    demand(type(evidence) is MatchedEvidence and type(evidence.parent_receipt) is type(evidence.candidate_receipt) is bytes
           and (evidence.discriminator is None or type(evidence.discriminator) is PaidDiscriminator),
           "MATCH_RELEASE", "supply retained original execution and discriminator evidence")
    return {"format": RELEASE, "audience": "exposed-development", "judge": judge.identity,
            "opportunity": slot.identity, "parent": slot.parent.identity, "candidate": child.identity,
            "parent_source": raw_digest(slot.parent.source), "candidate_source": raw_digest(child.source),
            "plan": judge.plan.identity, "discriminator": judge.option["discriminator_sha256"],
            "parent_execution": raw_digest(evidence.parent_receipt), "candidate_execution": raw_digest(evidence.candidate_receipt),
            "released_acquisition": None if evidence.discriminator is None else evidence.discriminator.identity}


def _trial(plan, program, raw):
    receipt = decode_json(raw)
    demand(type(receipt) is dict and canonical(receipt) == raw and receipt.get("binding") == plan.binding
           and receipt.get("inputs") == decode_json(plan.program_inputs) and receipt.get("limits") == asdict(plan.limits)
           and receipt.get("source_sha256") == raw_digest(program.source),
           "MATCH_EXECUTION", "match exact solver originals, frozen inputs, output and budget")
    return replay_source(program.source, raw, dependencies=program.dependencies)


def _answer(receipt):
    result = receipt.get("value")
    if type(result) is not dict or result.get("kind") != "record":
        return None
    fields = result.get("fields")
    if type(fields) is not dict:
        return None
    if "proposal" in fields:
        nested = fields["proposal"]
        if type(nested) is not dict or nested.get("kind") != "record" or type(nested.get("fields")) is not dict:
            return None
        fields = nested["fields"]
    return canonical(fields)


def _decision(plan, trials, authority, basis, ticket):
    parent, candidate = trials
    if any(row["outcome"] == "RESOURCE_LIMIT" for row in trials):
        return "OPEN_MATCHED_EXECUTION_BUDGET", None
    if parent["outcome"] != "SUCCESS" or _answer(parent) is None:
        return "OPEN_BASELINE_EXECUTION", None
    if candidate["outcome"] != "SUCCESS" or _answer(candidate) is None:
        return "CANDIDATE_EXECUTION_FAILED", None
    book, findings = Findings(), []
    for index, receipt in enumerate(trials):
        review = QuestionReview(plan.question, name=plan.name, comparison=plan.rules.comparison,
                                inputs=plan.question_inputs, candidate=_answer(receipt),
                                authority=authority["evaluator"], proposer=authority["author"],
                                scope=plan.rules.scope, custody=plan.custody, prior_ledger=ticket,
                                ordinal=index, exposed=(), dependencies=plan.dependencies, book=book,
                                premises=(*basis, receipt["source_sha256"], receipt["identity"]))
        findings.append(review.artifact())
        if index == 0:
            prior = book.review()
    report = compare(plan.rules, adopted_digest=plan.rules.identity, previous=prior, current=book.review(),
                     incumbent=Side(findings[0]["id"]), proposal=Side(findings[1]["id"]))
    selected = next((row for row in report["dimensions"] if row["kind"] == "artifact"
                     and row["dimension"] == plan.objective), None)
    summary = {"status": report["status"], "comparison": digest(report), "objective": plan.objective,
               "relation": None if selected is None else selected["relation"],
               "decisions": [{"before": row["decisions"][0], "after": row["decisions"][1]}
                             for row in report["dimensions"] if "decisions" in row],
               "artifact_findings": [item["id"] for item in findings]}
    if report["status"] in {"REGRESSION", "INCOMPARABLE"}:
        return "MATCHED_DECISION_REGRESSION", summary
    if report["status"] in {"UNDERDETERMINED", "CONFLICT"} or selected is None:
        return "OPEN_MATCHED_DECISION", summary
    if report["status"] != "IMPROVEMENT" or selected["relation"] != "GAIN":
        return "PREDICTED_DECISION_GAIN_UNMET", summary
    return None, summary


def _acquisition(expected, supplied, authority):
    if supplied is None or "native_probe" not in expected:
        return {"status": "OPEN"}
    supplied.identity
    review, policy = supplied.review, supplied.policy
    demand(policy.source == expected["challenge_source_sha256"] and policy.scope == "exposed-development"
           and review._authority == authority["evaluator"] and review._proposer == authority["author"],
           "MATCH_CHALLENGE", "bind the released development challenge and its independent evaluator")
    dispatch = decode_json(supplied.seal)["action"]
    option = next((action for action in policy.actions if action.name == expected["native_probe"]), None)
    demand(option is not None and option.kind == "acquisition" and dispatch == option.spec
           and option.assignment == canonical(expected["challenge_assignment"]),
           "MATCH_CHALLENGE", "assessment must answer the exact adopted instrument and assignment")
    result = current_possibilities(review, policy, supplied.resources, seal=supplied.seal,
                                   reservation=supplied.reservation, finding=supplied.finding)
    if result["status"] not in {"SUPPORT", "CONTRADICT"}:
        return {"status": "OPEN", "challenge": supplied.identity}
    found = review.book.read(supplied.finding)
    detail = found["detail"]
    support = expected["support"]
    demand(detail["support"] == support["support"] and detail["unit"] == support["unit"]
           and detail["signed_selection"] in found["direct_basis"],
           "MATCH_READING", "keep the approved independent observation on its original support")
    lo, hi = detail["observation"]
    cut = parse_rational(expected["cut"])
    side = True if lo > cut else False if hi <= cut else None
    if side is None:
        return {"status": "OPEN", "challenge": supplied.identity, "finding": supplied.finding}
    demand(result["status"] == ("SUPPORT" if side else "CONTRADICT")
           and (expected["rival"] in result["excluded"]) == (side != expected["expected_above"]),
           "MATCH_READING", "the paid result, exact reading and registered rival must agree")
    lower, upper = map(parse_rational, expected["expected"])
    contradiction = hi < lower or upper < lo
    return {"status": "OUTSIDE_PREDICTED_SUPPORT" if contradiction else "COMPATIBLE_MARGINAL_SUPPORT",
            "challenge": supplied.identity, "finding": supplied.finding, "joint_reachability_established": False}


class MatchedDevelopmentJudge:
    """Trusted host supplies fixed, already released artifacts for each candidate identity."""

    def __init__(self, plan, *, adopted_plan, diagnosis, option, alias, evidence):
        demand(type(plan) is MatchedPlan and plan.identity == adopted_plan
               and type(diagnosis) is DiagnosisProposalScope and callable(evidence),
               "MATCH_PLAN", "use the host-adopted comparison and assessment source")
        rows = [item for item in diagnosis.view()["options"] if item["id"] == option]
        demand(len(rows) == 1 and type(alias) is str and bool(alias), "MATCH_OPTION", "freeze one released contender")
        self.plan, self.diagnosis, self.option, self.alias, self._evidence = plan, diagnosis, rows[0], alias, evidence
        self.identity = digest({"format": FORMAT, "plan": plan.identity, "diagnosis": diagnosis.identity,
                                "option": option, "evidence_alias": alias})

    def assess(self, slot, child, ticket, request, response):
        view = self.diagnosis.view()
        matching = [row for row in slot.evidence if row.alias == self.alias]
        demand(slot.policy.judge == self.identity and self.alias in response["evidence"]
               and len(matching) == 1 and matching[0].release == view["report_sha256"]
               and view["parent"] == slot.parent.identity and address(ticket)
               and self.option["site"] == response["edit"]["node"],
               "MATCH_PROPOSAL", "bind the active proposal and cited diagnostic release")
        proposed = response["edit"]
        response_pin = digest(response)
        body = {"format": FORMAT, "candidate": child.identity, "parent": slot.parent.identity,
                "candidate_source": raw_digest(child.source), "parent_source": raw_digest(slot.parent.source),
                "request": digest(request), "response": response_pin, "ticket": ticket, "plan": self.plan.identity,
                "diagnosis": self.diagnosis.identity, "discriminator": self.option["discriminator_sha256"],
                "predicted_component": self.option["predicted_component"], "adverse_outcome": self.option["adverse_outcome"],
                "checked_decision": None, "matched_discriminator": None, "experimental_credit": False,
                "promotion_authorized": False}

        def finish(status, reason):
            result = {**body, "status": status, "reason": reason}
            return Admission(self.identity, child.identity, status == "ELIGIBLE_FOR_STUDY",
                             reason, digest(result), canonical(result))

        if proposed["kind"] == "procedure" or self.option["revision_scope"] != "model":
            return finish("OPEN", "OPEN_PROCEDURE_COMPARISON")
        change = self.option["predicted_component"]["predicted_change"]
        lo, hi = map(parse_rational, change)
        if not ((lo > 0 and response["direction"] == 1) or (hi < 0 and response["direction"] == -1)):
            return finish("OPEN", "OPEN_PREDICTED_DIRECTION")
        evidence = self._evidence(child.identity)
        if evidence is None:
            return finish("OPEN", "OPEN_MATCHED_EXECUTION")
        statement = assessment_release_statement(self, slot, child, evidence)
        basis = [digest(statement), self.identity, self.diagnosis.identity, self.plan.identity,
                 statement["parent_execution"], statement["candidate_execution"]]
        if evidence.discriminator is not None:
            basis.append(evidence.discriminator.identity)
            basis.append(evidence.discriminator.reservation)
            if evidence.discriminator.finding is not None:
                basis.append(evidence.discriminator.finding)
        authority = self.diagnosis.verify_development_release(statement, evidence.endorsement, basis=basis)
        body["review"] = authority["review"]
        body["execution_receipts"] = [statement["parent_execution"], statement["candidate_execution"]]
        try:
            trials = [_trial(self.plan, program, raw) for program, raw in
                      ((slot.parent.model, evidence.parent_receipt), (child.model, evidence.candidate_receipt))]
        except LanguageError as error:
            if error.code.endswith("RESOURCE_LIMIT"):
                return finish("OPEN", "OPEN_MATCHED_EXECUTION_BUDGET")
            return finish("REJECT", "EXECUTION_EVIDENCE_MISMATCH")
        finding = _acquisition(self.option["adverse_outcome"], evidence.discriminator, authority)
        reason, decision = _decision(self.plan, trials, authority, basis, ticket)
        body["matched_discriminator"], body["checked_decision"] = finding, decision
        self.diagnosis.verify_development_release(statement, evidence.endorsement, basis=basis)
        if finding["status"] == "OUTSIDE_PREDICTED_SUPPORT":
            return finish("REJECT", "ADVERSE_DEVELOPMENT_OBSERVATION")
        if reason is not None:
            return finish("OPEN" if reason.startswith("OPEN_") else "REJECT", reason)
        if finding["status"] != "COMPATIBLE_MARGINAL_SUPPORT":
            return finish("OPEN", "OPEN_MATCHED_DISCRIMINATOR")
        return finish("ELIGIBLE_FOR_STUDY", "MATCHED_DEVELOPMENT_EVIDENCE")
