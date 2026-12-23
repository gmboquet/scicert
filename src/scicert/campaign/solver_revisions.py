"""Evidence-directed changes to a pure solver, under an immutable problem and judge."""
from __future__ import annotations

from dataclasses import asdict, dataclass, replace
from threading import RLock

from ..core.codec import raw_digest
from ..core.errors import VerificationError, require
from ..language.v1.ast import LanguageError
from ..language.v1.compiler import canonical, decode_json, decode_value, digest, implementation_identity, run_source
from ..language.v1.edits import EditPolicy, Program, _site, pin, propose
from ..language.v1.question_evidence import QuestionReview
from ..language.v1.question_findings import Findings
from ..language.v1.question_progress import ProgressRules, Side, compare
from ..language.v1.question_subgoals import context
from ..language.v1.runtime import Limits
from .resource_ledger import ResourceLedger
from .resources import Dispatch, Slot, Usage
from .revision_history import RevisionHistory

SITES = {"proposal", "decomposition", "representation", "tool", "acquisition", "memory"}
ARMS = ("parent", "diagnosis", "editor", "revision")


@dataclass(frozen=True)
class Problem:
    source: bytes
    name: str
    inputs: bytes
    incumbent: bytes
    information: bytes
    rules: ProgressRules
    proposer: str
    evaluator: str
    custody: str
    trigger: str
    objective: str
    dependencies: tuple[bytes, ...] = ()

    def __post_init__(self):
        require(pin(self.proposer) != pin(self.evaluator) and pin(self.custody), "REVISION_PARTIES")
        require(type(self.dependencies) is tuple and all(type(b) is bytes for b in self.dependencies),
                "REVISION_LIBRARY")
        a, b = decode_json(self.incumbent), decode_json(self.information)
        require(type(a) is type(b) is dict and not a.keys() & b.keys(), "REVISION_INPUTS")
        r = self.rules
        require(type(r) is ProgressRules and r.artifact and r.inputs == raw_digest(self.inputs)
                and not (r.bounds or r.possibilities or r.forecast_rule or r.loss_table or r.budget),
                "REVISION_ARTIFACT_RULES")

    @property
    def manifest(self):
        return {"source": raw_digest(self.source), "name": self.name,
                "dependencies": [raw_digest(b) for b in self.dependencies],
                "incumbent": raw_digest(self.incumbent), "information": raw_digest(self.information),
                "inputs": raw_digest(self.inputs), "rules": self.rules.identity,
                "proposer": self.proposer, "evaluator": self.evaluator, "custody": self.custody,
                "trigger": self.trigger, "objective": self.objective}


@dataclass(frozen=True)
class Study:
    problem: Problem
    initial: Program
    editor: Program
    sites: tuple[tuple[str, str], ...]
    limits: Limits
    tools: tuple[str, ...] = ()
    acquisitions: tuple[str, ...] = ()

    def __post_init__(self):
        require(type(self.problem) is Problem and type(self.initial) is type(self.editor) is Program
                and self.initial.role == "solver" and self.editor.role == "editor", "REVISION_ROLES")
        require(type(self.sites) is tuple and self.sites and all(type(p) is tuple and len(p) == 2
                and p[1] in SITES for p in self.sites) and len(dict(self.sites)) == len(self.sites),
                "REVISION_SITES")
        for labels in (self.tools, self.acquisitions):
            require(type(labels) is tuple and all(type(v) is str and v.strip() for v in labels)
                    and len(set(labels)) == len(labels), "REVISION_CHOICES")
        require(all(k not in {"tool", "acquisition"} or n == k for n, k in self.sites),
                "REVISION_CHOICE_SITE")
        kinds = set(dict(self.sites).values())
        require(("tool" not in kinds or self.tools) and ("acquisition" not in kinds or self.acquisitions),
                "REVISION_CHOICES")

    def policy(self, plan):
        problem = self.problem
        require(plan.stage == "development" and plan.arms == ARMS and plan.rounds == plan.slots == 1
                and len(plan.seeds) == 1 and plan.targets == (raw_digest(problem.source),),
                "REVISION_ALLOCATION")
        return EditPolicy(
            problem.rules.comparison, digest(problem.manifest), problem.rules.identity,
            digest(implementation_identity()), digest({"order": "strict-pareto", "axis": problem.objective}),
            problem.custody, plan.identity, digest([asdict(t) for t in plan.tools]),
            digest({"sites": dict(self.sites), "tools": list(self.tools), "acquisitions": list(self.acquisitions)}),
            tuple(n for n, _ in self.sites), self.limits,
        )

    def manifest(self, plan):
        return {"format": "scicert-solver-study/1", "problem": self.problem.manifest,
                "initial": self.initial.manifest, "editor": self.editor.manifest,
                "policy": self.policy(plan).manifest, "sites": dict(self.sites),
                "tools": list(self.tools), "acquisitions": list(self.acquisitions)}

    def originals(self):
        p = self.problem
        raw = [p.source, p.inputs, p.incumbent, p.information, *p.dependencies]
        for program in (self.initial, self.editor):
            raw.extend([program.source, program.memory, *program.dependencies])
        return tuple(raw)


class SolverRevisions:
    """One sequential development lineage. Restoration never rewinds either journal."""

    def __init__(self, path, study, *, adopted_digest, resources, expected_head=None):
        require(type(study) is Study and type(resources) is ResourceLedger, "REVISION_STUDY")
        manifest = study.manifest(resources.plan)
        require(adopted_digest == digest(manifest), "REVISION_ADOPTION")
        root, _ = study.initial.checked()
        study.editor.checked()
        for name, _ in study.sites:
            _site(root, name)
        self._study, self._resources = study, resources
        self._problem, self._policy = study.problem, study.policy(resources.plan)
        self._store = RevisionHistory(path, manifest, originals=study.originals(), expected_head=expected_head)
        self._lock = RLock()
        self._load()

    def _load(self):
        stack = [(self._study.initial, set())]
        self._round, self._pending, self._recurring = 0, None, 0
        self._invalid = {}
        self._exposed = set()
        self._choices = {}
        rows = self._store.events()
        if len(rows) > 1:
            self._resources.require_prefix(rows[-1]["body"]["resources"])
        for event in rows[1:]:
            kind, body = event["kind"], event["body"]
            if kind == "start":
                require(self._pending is None and body["parent"] == stack[-1][0].identity
                        and body["generation"] == self._round, "REVISION_PARENT")
                self._pending = event["id"]
                self._exposed.update((body["incumbent"], body["information"], self._problem.rules.inputs))
                self._round += 1
            elif kind == "finish":
                require(self._pending == body["start"], "REVISION_ORDER")
                self._pending = None
                self._recurring = body["recurrences"]
                if body["status"] == "RETAIN":
                    child = replace(stack[-1][0], source=self._store.original(body["source"]))
                    require(child.identity == body["child"], "REVISION_ORIGINAL")
                    stack.append((child, set(body["basis"])))
                    self._choices[child.identity] = body["choices"]
            elif kind == "challenge":
                self._exposed.update(body["exposed"])
            elif kind == "restore":
                require(len(stack) > 1 and body["restore"] == stack[-2][0].identity, "REVISION_RESTORE")
                stack.pop()
                self._recurring = 0
            elif kind == "withdraw":
                self._invalid[body["pin"]] = body["reason"]
                for i, (_, basis) in enumerate(stack[1:], 1):
                    if body["pin"] in basis:
                        stack = stack[:i]
                        self._recurring = 0
                        break
            else:
                require(kind == "work" and self._pending == body["start"], "REVISION_ORDER")
        self._stack = stack

    @property
    def active(self):
        return self._stack[-1][0]

    def history(self):
        with self._lock:
            return {"head": self._store.head, "active": self.active.identity, "pending": self._pending,
                    "events": self._store.events(), "costs": self._resources.snapshot(),
                    "development_exposure": sorted(self._exposed),
                    "invalidations": dict(self._invalid), "training_established": False,
                    "transfer_established": False, "promotion_authorized": False}

    def _event(self, kind, body, *originals):
        record = {**body, "resources": self._resources.snapshot()["head"]}
        return self._store.append(kind, record, *originals)

    def challenge(self, review, policy, *, adopted_digest, resources, planning, handlers):
        """Route a retained recommendation through a separately authorized challenge.

        A solver can narrow the permitted tools. It cannot add a handler, grant
        new access, supply a verdict or change the frozen planning policy.
        """
        with self._lock:
            require(not self._pending and type(review) is QuestionReview and type(resources) is ResourceLedger
                    and review.attempt.comparison == self._policy.comparison
                    and review._scope["scope"] == self._problem.rules.scope
                    and review._scope["inputs"] == self._problem.rules.inputs
                    and review._custody == self._problem.custody
                    and review._authority == self._problem.evaluator
                    and resources.plan.stage == "development", "REVISION_CHALLENGE_SCOPE")
            choices = self._choices.get(self.active.identity, {})
            require(choices, "REVISION_NO_CHOICE")
            selected = {}
            for action in policy.actions:
                key = "acquisition" if action.kind == "acquisition" else "tool"
                if action.name == choices.get(key) and action.name in handlers:
                    selected[action.name] = handlers[action.name]
            known = self._exposed | self._invalid.keys()
            for action in policy.actions:
                if action.name in selected and not known.isdisjoint(action.request.evidence):
                    del selected[action.name]
            try:
                return review.challenge(policy, adopted_digest=adopted_digest, resources=resources,
                                        planning=planning, handlers=selected)
            finally:
                snapshot = resources.snapshot()
                self._event("challenge", {"solver": self.active.identity, "policy": adopted_digest,
                                          "budget": resources.plan.identity, "head": snapshot["head"],
                                          "exposed": snapshot["exposed"]})
                self._exposed.update(snapshot["exposed"])

    def rollback(self, reason):
        with self._lock:
            require(not self._pending and len(self._stack) > 1 and type(reason) is str and reason.strip(),
                    "REVISION_RESTORE")
            self._event("restore", {"restore": self._stack[-2][0].identity, "reason": reason})
            self._load()

    def withdraw(self, key, reason):
        with self._lock:
            require(not self._pending and type(reason) is str and 0 < len(reason.strip()) <= 1024,
                    "REVISION_WITHDRAW")
            self._event("withdraw", {"pin": pin(key), "reason": reason})
            self._load()

    def _slot(self, arm):
        plan = self._resources.plan
        return Slot(arm, plan.targets[0], plan.seeds[0], self._round - 1, 0, 0)

    def _request(self, arm, tool, material, attempt=None):
        slot = self._slot(arm)
        plan = self._resources.plan
        operation = digest({"start": self._pending, "arm": arm, "input": material})
        request = Dispatch(slot, attempt or operation, operation, material, plan.compute_class,
                           0, 0, plan.per_slot.cpu_ms, 0, tool)
        require(request.cpu_ms > 0, "REVISION_NO_COMPUTE")
        plan.require_tool(request, tool, self._policy.verifier)
        return request

    def _call(self, arm, name, material, work):
        request = self._request(arm, name, digest(material))
        def invoke(ticket):
            row = work(ticket)
            self._event("work", {"start": self._pending, "arm": arm, "ticket": ticket,
                                 "input": material, "output": row})
            return row
        return self._resources.dispatch(request, invoke, classify=lambda r: r["status"], measure=Usage,
                                        output_identity=digest)

    def _close(self, interrupted):
        for arm in ARMS:
            slot = self._slot(arm)
            cells = self._resources.snapshot()["slots"]
            status = next((c["status"] for c in cells if c["slot"] == asdict(slot)), None)
            if status is None:
                self._resources.close(slot, "UNUSED")
            elif status == "IN_PROGRESS":
                call, = self._resources.calls(slot)
                if call["completion"] is None:
                    require(interrupted, "REVISION_UNSETTLED")
                    self._resources.settle(call["ticket"], outcome="DROPPED", usage=Usage())
                    status = "DROPPED"
                else:
                    status = call["completion"]["outcome"]
                self._resources.close(slot, status)
            elif status == "EXHAUSTED":
                # A refusal consumes the slot, even if it launched no worker.
                try:
                    self._resources.close(slot, status)
                except VerificationError as error:
                    if error.code != "RESOURCE_SLOT_CLOSED":
                        raise

    def _finish(self, status, recurrences, *, interrupted=False, **data):
        self._close(interrupted)
        body = {"start": self._pending, "status": status, "recurrences": recurrences, **data}
        self._event("finish", body)
        self._load()
        return body

    def abandon(self, reason):
        """The host must establish worker termination before resolving lost tickets."""
        with self._lock:
            require(self._pending and type(reason) is str and reason.strip(), "REVISION_INTERRUPTED")
            return self._finish("INTERRUPTED", self._recurring, interrupted=True, reason=reason)

    def _run(self, arm, program, book):
        p = self._problem
        terms = {"solver": program.identity, "problem": self._policy.task,
                 "incumbent": raw_digest(p.incumbent), "information": raw_digest(p.information)}
        checked = []

        def evaluate(ticket):
            data = {**decode_json(p.incumbent), **decode_json(p.information)}
            memory = decode_json(program.memory)
            require(not data.keys() & memory.keys(), "REVISION_MEMORY_OVERRIDE")
            receipt = run_source(program.source, dependencies=program.dependencies, limits=self._policy.limits,
                                 inputs={k: decode_value(v) for k, v in {**data, **memory}.items()})
            row = {"receipt": receipt, "status": "FAILED"}
            if receipt["outcome"] != "SUCCESS":
                return row
            result = receipt["value"]
            if result["kind"] != "record":
                return row
            fields = result["fields"]
            required = {"proposal", "signal"}
            for name, allowed in (("tool", self._study.tools), ("acquisition", self._study.acquisitions)):
                if allowed:
                    required.add(name)
                    value = fields.get(name, {})
                    if value.get("kind") != "string" or value["value"] not in allowed:
                        return row
                    row[name] = value["value"]
            if (set(fields) != required or fields["proposal"]["kind"] != "record"
                    or fields["signal"]["kind"] != "number" or not fields["signal"]["value"].endswith("/1")):
                return row
            answer = fields["proposal"]["fields"]
            if any(decode_value(answer[k]) != decode_value(data[k]) for k in data.keys() & answer.keys()):
                return row
            review = QuestionReview(
                p.source, name=p.name, comparison=p.rules.comparison, inputs=p.inputs, candidate=canonical(answer),
                authority=p.evaluator, proposer=p.proposer, scope=p.rules.scope, custody=p.custody,
                prior_ledger=self._pending, ordinal=self._round - 1, exposed=self._exposed, book=book,
                dependencies=p.dependencies, premises=(*terms.values(), self._policy.identity, ticket,
                                                      raw_digest(program.source), digest(receipt)),
            )
            artifact = review.artifact()
            trigger = review.revision_trigger(p.trigger)
            checked.append(review)
            return {**row, "status": "SUCCESS", "signal": fields["signal"],
                    "artifact": artifact, "trigger": trigger}

        row = self._call(arm, "scicert.solver", terms, evaluate)
        return row, checked[0] if checked else None

    def _propose(self, parent, recurrences, diagnosis):
        feedback = {"signal": parent["signal"], "recurrences": recurrences,
                    "excluded": diagnosis is not None and diagnosis["status"] == "EXCLUDED"}
        proposals = []

        def edit(ticket):
            entry = propose(ticket, self._study.editor, self.active, self._policy, canonical(feedback))
            proposals.append(entry)
            status = ("SUCCESS" if entry.candidate else
                      "NO_OP" if entry.status == "EDIT_UNCHANGED" else "FAILED")
            return {"status": status, "proposal": entry.manifest,
                    "patch": asdict(entry.patch) if entry.patch else None,
                    "receipt": decode_json(entry.execution) if entry.execution else None}

        self._call("editor", "scicert.edit", feedback, edit)
        return proposals[0]

    def _advance(self):
        p = self._problem
        book = Findings()
        for key, reason in self._invalid.items():
            book.withdraw(key, reason)
        parent, review = self._run("parent", self.active, book)
        if review is None:
            return self._finish("PARENT_FAILED", 0)
        if parent["trigger"]["failed"] is not None:
            return self._finish("INADMISSIBLE_PARENT", 0, trigger=parent["trigger"])
        if not parent["trigger"]["recurs"]:
            return self._finish("NO_TRIGGER", 0, trigger=parent["trigger"])
        recurrences = self._recurring + 1
        diagnosis = None
        if recurrences >= 2:
            name = parent["trigger"]["child"]
            request = self._request("diagnosis", "scicert.subgoals", context(review, name), review.attempt.identity)
            diagnosis = review.reason(name, resources=self._resources, request=request)
            if diagnosis["finding"]:
                diagnosis["original"] = book.read(diagnosis["finding"])
            self._event("work", {"start": self._pending, "arm": "diagnosis", "output": diagnosis})
        prior = book.review()
        entry = self._propose(parent, recurrences, diagnosis)
        if entry.candidate is None:
            return self._finish("REJECT", recurrences, proposal=entry.identity, reason=entry.status)
        child = entry.candidate
        change = {"proposal": entry.identity, "child": child.identity, "source": raw_digest(child.source),
                  "site": entry.patch.site, "kind": dict(self._study.sites)[entry.patch.site]}
        self._event("work", {"start": self._pending, "arm": "candidate", **change}, child.source)
        candidate, reviewed = self._run("revision", child, book)
        if reviewed is None:
            return self._finish("REJECT", recurrences, reason="CANDIDATE_FAILED", **change)
        baseline, trial = parent["artifact"], candidate["artifact"]
        report = compare(p.rules, adopted_digest=self._policy.judge, previous=prior, current=book.review(),
                         incumbent=Side(baseline["id"]), proposal=Side(trial["id"]))
        predicted = any(r["kind"] == "artifact" and r["dimension"] == p.objective and r["relation"] == "GAIN"
                        for r in report["dimensions"])
        basis = {baseline["id"], trial["id"], *baseline["basis"], *trial["basis"], entry.identity,
                 self._policy.identity, self._policy.budget, self._study.editor.identity, entry.request,
                 self._pending, child.identity, change["source"]}
        if diagnosis is not None:
            if diagnosis["reservation"]:
                basis.add(diagnosis["reservation"])
            if diagnosis["finding"]:
                basis.update([diagnosis["finding"], *diagnosis["original"]["basis"]])
        retain = (report["status"] == "IMPROVEMENT" and predicted and basis.isdisjoint(self._invalid)
                  and child.identity not in {s.identity for s, _ in self._stack})
        return self._finish("RETAIN" if retain else "REJECT", recurrences, comparison=report,
                            choices={k: candidate[k] for k in ("tool", "acquisition") if k in candidate},
                            prediction_met=predicted, basis=sorted(basis), **change)

    def advance(self):
        with self._lock:
            require(not self._pending, "REVISION_PENDING")
            require(self._round < self._resources.plan.transitions, "REVISION_EXHAUSTED")
            p = self._problem
            self._pending = self._event("start", {
                "generation": self._round, "parent": self.active.identity, "rollback": self.active.identity,
                "problem": self._policy.task, "policy": self._policy.identity, "budget": self._policy.budget,
                "predict": {"objective": p.objective, "relation": "GAIN"},
                "contrary": "no strict gain, any regression or unresolved comparison",
                "incumbent": raw_digest(p.incumbent), "information": raw_digest(p.information),
            })
            self._round += 1
            self._exposed.update((raw_digest(p.incumbent), raw_digest(p.information), p.rules.inputs))
            try:
                return self._advance()
            except (LanguageError, VerificationError) as error:
                # Account for a failed attempt before surfacing a malformed
                # contract. Infrastructure failures leave an interrupted round.
                if not self._pending:
                    raise
                self._finish("FAILED", self._recurring, interrupted=True, reason=error.code)
                raise
