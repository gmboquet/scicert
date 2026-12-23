"""Host-only lifecycle for the fixed scientific slate. No assessment result enters search."""
from dataclasses import asdict, replace
from threading import Lock

from ..core.errors import VerificationError, require
from ..language.v1.compiler import decode_json, digest
from ..language.v1.proposal_exchange import TOOL, Admission, exchange
from ..language.v1.scientific_proposals import Option
from .resource_ledger import ResourceLedger
from .resources import Dispatch, Slot, Usage, address
from .blind_editors import Isolation
from .revision_history import RevisionHistory
from .scientific_arms import ARMS, COMMON_ONLY, Design, Outcome, RESTRICT
from .scientific_parent_feedback import admit, parent_request, select


def _reservation(offer, plan, cell):
    cap = plan.per_slot
    op = digest({"exchange": TOOL, "cell": asdict(cell)})
    return Dispatch(cell, digest([offer.identity, op]), op, offer.identity, plan.compute_class,
                    cap.input_tokens, cap.generated_tokens, cap.cpu_ms, cap.accelerator_ms, TOOL)


def _unchanged(ledger, request, parent):
    def carry(ticket):
        return dict(status="NO_CHANGE", reason="UNCHANGED_PARENT", accepted=False,
                    parent=parent.identity, ticket=ticket)
    outcome = ledger.dispatch(request, carry, classify=lambda _: "NO_OP", measure=Usage, output_identity=digest)
    ledger.close(request.slot, "NO_OP")
    return outcome


def crossed(base, physics, warning, policy):
    """Recompose two independently searched site groups on the original common base."""
    current = base
    for version, role in ((physics, "physics"), (warning, "warning")):
        modes = decode_json(version.state)
        for name in policy.sites:
            if modes[name] == decode_json(base.state)[name]:
                continue
            choice, = (c for c in base.choices if c.node == name and c.value == modes[name])
            require(choice.kind in RESTRICT[role], "SCIENCE_CONTROL_DRIFT")
            current, _ = current.candidate(choice, replace(policy, task=current.identity))
    return current


class Search:
    """The host owns worker isolation and the histories. Only canonical requests reach agents."""
    def __init__(self, path, design, ledger, *, adopted, transport, evaluate):
        require(type(design) is Design and type(ledger) is ResourceLedger and ledger.plan == design.plan,
                "SCIENCE_PLAN")
        manifest = design.registration()
        require(adopted == digest(manifest) and not ledger.snapshot()["slots"], "SCIENCE_ADOPTION")
        self._lock = Lock()
        self._history = RevisionHistory(path, manifest, originals=(design.parent.source, *design.parent.model.dependencies))
        require(len(self._history.events()) == 1, "SCIENCE_INTERRUPTED")
        self._plan, self._ledger, self._design = design.plan, ledger, design
        self._transport, self._evaluation = transport, evaluate
        self._registration = adopted
        self._parent_evidence = {(arm, seed): design.initial_parent_evidence
                                 for arm in ARMS for seed in design.plan.seeds}
        self._feedback_time = 0
        self._feedback_pins, self._feedback_slots = set(), {"open": 0, "matched": 0}
        self._versions = {(arm, seed): [design.parent] for arm in ARMS for seed in design.plan.seeds}
        self._common, self._judged = {}, {}
        self._generation, self._stopped, self._sealed = 0, False, False
        self._valid = True
        self._namespaces = set()

    @property
    def head(self):
        return self._history.head

    def _feedback_request(self):
        require(self._design.feedback_reviewer is not None and not self._stopped
                and self._generation < self._plan.transitions, "SCIENCE_PARENT_FEEDBACK_STAGE")
        parents = ((seed, self._versions[arm, seed][-1].identity, self._parent_evidence[arm, seed])
                   for seed in self._plan.seeds for arm in ARMS if arm not in COMMON_ONLY)
        return parent_request(self._registration, self.head, self._generation, parents)

    def parent_feedback_request(self):
        """Return the exact private subject for this transition's development reviewer."""
        with self._lock:
            return self._feedback_request()

    def _step(self, cell, parent, *, feedback=(), feedback_status=None):
        d, ledger = self._design, self._ledger
        opportunity = d.offer(parent, cell, feedback=feedback)
        request = _reservation(opportunity, self._plan, cell)
        step = {"cell": asdict(cell), "reservation": request.record(), "parent": parent.identity}
        if feedback_status is not None:
            step["parent_feedback"] = dict(disposition=feedback_status,
                                           evidence=self._parent_evidence[cell.arm, cell.seed])
        self._history.append("opening", step)
        observed, copies = {}, []

        def agent(raw):
            record, isolated = self._transport()
            if (type(record) is not Isolation or record.clean is not True or record.timing_hidden is not True
                    or record.private_reads is not False or not callable(isolated)
                    or not all(map(address, (record.worker, record.cache, record.conversation, record.audit)))):
                self._valid = False
                observed["violation"] = "ISOLATION"
                raise VerificationError("SCIENCE_ISOLATION")
            names = {record.worker, record.cache, record.conversation}
            if len(names) != 3 or not self._namespaces.isdisjoint(names):
                self._valid = False
                observed["violation"] = "REUSED_WORKER"
                raise VerificationError("SCIENCE_REUSE")
            self._namespaces.update(names)
            observed["isolation"] = asdict(record)
            self._history.append("isolated", dict(cell=asdict(cell), isolation=observed["isolation"]))
            answer = isolated(raw)
            if type(answer) is bytes and len(answer) <= 16384:
                copies.append(answer)
            return answer

        def judge(child, ticket):
            # All primary and control arms use one evaluation. Veto application is host-only.
            outcome = self._evaluation(parent, child, cell.seed, cell.transition, opportunity.index)
            if (type(outcome) is not Outcome or outcome.parent != parent.identity
                    or outcome.candidate != child.identity):
                self._valid = False
                observed["violation"] = "REVIEW_SUBSTITUTION"
                raise VerificationError("SCIENCE_OUTCOME")
            key = (parent.identity, child.identity, cell.seed, cell.transition, opportunity.index)
            marks = asdict(outcome)
            if d.feedback_reviewer is None:
                marks.pop("record")
            elif outcome.record == d.assessment:
                self._valid = False
                observed["violation"] = "HELD_REVIEW_SUBSTITUTION"
                raise VerificationError("SCIENCE_OUTCOME")
            if self._judged.setdefault(key, marks) != marks:
                self._valid = False
                raise VerificationError("SCIENCE_INCONSISTENT_REVIEW")
            observed["review"] = asdict(outcome)
            reason = outcome.verdict(cell.arm)
            return Admission(d.policy.judge, child.identity, reason == "PASS", reason,
                             digest(dict(ticket=ticket, review=observed["review"])))

        try:
            report = (_unchanged(ledger, request, parent) if cell.arm == "unchanged" else
                      exchange(opportunity, adopted=opportunity.identity, ledger=ledger, reservation=request,
                               agent=agent if self._transport is not None else None,
                               judge=judge if self._evaluation is not None else None))
        except VerificationError as error:
            if error.code != "RESOURCE_EXHAUSTED":
                raise
            ledger.close(cell, "EXHAUSTED")
            report = dict(status="EXHAUSTED", reason=error.code, parent=parent.identity, accepted=False)
        if cell.arm in {"A", "B"}:
            key = (parent.identity, cell.seed, cell.transition, opportunity.index)
            pair = digest([report.get("request"), report.get("response_digest"), report.get("start")])
            if self._common.setdefault(key, pair) != pair:
                self._valid = False
                observed["violation"] = "UNMATCHED_ORDINARY_ORDER"
        candidate = None
        if report["accepted"]:
            option = Option(**report["response"]["edit"])
            candidate, _ = parent.candidate(option, opportunity.policy)
            require(candidate.identity == report["candidate"], "SCIENCE_RECONSTRUCTION")
            copies.append(candidate.source)
        self._history.append("outcome", dict(**step, **observed, report=report), *copies)
        evidence = observed["review"]["record"] if candidate is not None else None
        return candidate, report["status"], evidence

    def advance(self, *, feedback=None, access=None):
        with self._lock:
            require(not self._stopped and self._generation < 2, "SCIENCE_STOPPED")
            bound = self._design.feedback_reviewer is not None
            if bound:
                releases, audit, originals, pins = admit(
                    self._design, self._feedback_request(), feedback, access, self._feedback_time)
                require(self._feedback_pins.isdisjoint(access.trust.withdrawn | access.trust.advisories),
                        "SCIENCE_PARENT_FEEDBACK_WITHDRAWN")
                self._feedback_time = access.now
                self._feedback_pins.update(pins)
            else:
                require(feedback is None and access is None, "SCIENCE_PARENT_FEEDBACK_STAGE")
            self._stopped = True
            if bound:
                self._history.append("parent-feedback", audit, *originals)
            g = self._generation
            # Every cell of a transition proposes from its own arm's same frozen parent.
            # No intermediate results, veto reasons or adaptively replenished cells.
            records = []
            for seed in self._plan.seeds:
                for arm in ARMS:
                    history = self._versions[arm, seed]
                    prior = history[g]
                    selected, statuses, winner, winner_evidence = None, [], None, None
                    dispositions = []
                    previous_evidence = self._parent_evidence[arm, seed]
                    for i in range(self._design.width):
                        r, k = divmod(i, self._plan.slots)
                        cell = Slot(arm, self._plan.targets[0], seed, g, r, k)
                        diagnostics, disposition = (), None
                        if bound:
                            diagnostics, disposition = select(
                                self._design, releases, cell, prior.identity, previous_evidence)
                            dispositions.append(disposition)
                            if arm not in COMMON_ONLY:
                                key = "matched" if diagnostics else "open"
                                self._feedback_slots[key] += 1
                        child, status, evidence = self._step(
                            cell, prior, feedback=diagnostics, feedback_status=disposition)
                        statuses.append(status)
                        if selected is None and child is not None:
                            selected, winner, winner_evidence = child, i, evidence
                    after = selected or prior
                    history.append(after)
                    record = dict(arm=arm, seed=seed, generation=g+1, before=prior.identity,
                                  after=after.identity, selected=winner, dispositions=statuses)
                    if bound:
                        current_evidence = winner_evidence if winner is not None else previous_evidence
                        self._parent_evidence[arm, seed] = current_evidence
                        record["parent_feedback"] = dict(before=previous_evidence, after=current_evidence,
                                                         dispositions=dispositions)
                    records.append(record)
            self._history.append("generation", dict(roster=records, matched=self._valid,
                                                    budget=self._ledger.snapshot()["head"]))
            self._generation += 1
            self._stopped = False
            return records

    def freeze(self):
        with self._lock:
            budget = self._ledger.snapshot()
            require(not self._stopped and self._generation == 2 and budget["complete"] and
                    not self._sealed and self._valid, "SCIENCE_FREEZE")
            self._sealed = True
            d = self._design
            roster = {}
            for seed in self._plan.seeds:
                for g in (1, 2):
                    for arm in ARMS:
                        roster[seed, g, arm] = self._versions[arm, seed][g]
                    roster[seed, g, "crossed"] = crossed(d.parent, roster[seed, g, "physics"],
                                                         roster[seed, g, "warning"], d.policy)
            versions = [dict(seed=seed, generation=g, arm=a, parent=p.identity,
                             model=p.model.identity, procedure=p.procedure.identity)
                        for (seed, g, a), p in roster.items()]
            body = dict(versions=versions, ledger=budget["head"])
            if d.feedback_reviewer is not None:
                body["parent_feedback"] = dict(self._feedback_slots)
            freeze = self._history.append("freeze", body, *(p.source for p in roster.values()))
            from .scientific_adjudication import Adjudication
            return Adjudication(d, self._history, freeze, roster, feedback=body.get("parent_feedback"),
                                feedback_pins=self._feedback_pins, earliest=self._feedback_time)
