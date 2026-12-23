"""Host state machine for anonymous, paired editor assessment.

The custodian owns this object, the assignment key, the durable audit and
the isolated runtime. Only dispatch the narrow worker or evaluator views.
No source program can create a reviewer, authorize data access or open a key.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass
from functools import wraps
from threading import RLock

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..evidence.attestations import verify_attestation
from ..language.v1.edits import Program
from .database import Database, append_event, audit_chain
from .editor_frame import FAMILIES, GENERATIONS, Frame, Target, opaque
from .editor_lineage import EditorLineage
from .resource_ledger import ResourceLedger
from .resources import address, identity

FAILURES = frozenset({"REJECT", "TIE", "INCOMPARABLE", "MISSING", "EXHAUSTED",
                      "TIMEOUT", "INVALID", "UNCHANGED"})
VERDICTS = frozenset({"MEASURED", "TIMEOUT", "INVALID", "MISSING", "INCOMPARABLE"})
INCIDENTS = frozenset({"TIMING", "CACHE", "CONVERSATION", "EXPOSURE", "LEDGER", "REFERENCE",
                       "ASSIGNMENT", "CONFLICT", "REVOKED", "SUBSTITUTION", "INTERRUPTED"})


@dataclass(frozen=True)
class Access:
    """Fresh host evidence for this call, including independently held history head."""

    trust: object
    now: int
    max_age: int
    head: str | None


@dataclass(frozen=True)
class Proof:
    envelope: dict
    attachments: dict


@dataclass(frozen=True)
class Isolation:
    """Facts supplied by the independent runtime monitor. No worker self-report."""

    worker: str
    cache: str
    conversation: str
    clean: bool
    timing_hidden: bool
    private_reads: bool
    audit: str


@dataclass(frozen=True)
class Copy:
    # Delivered in a new worker. No identity of another cell or hidden case.
    token: str
    target: Target
    editor: str | None
    feedback: str
    stream: str


@dataclass(frozen=True)
class Job:
    # Private solver runner, separate from the reviewer and the editor.
    token: str
    candidate: Program
    original: str
    permission: str
    stream: str


@dataclass(frozen=True)
class Observation:
    # The evaluator receives a separately authorized result by opaque reference.
    token: str
    evidence: str
    rule: str


@dataclass(frozen=True)
class Score:
    token: str
    status: str
    result: str  # content pin of measured values or the missing/failure record


def _proof(frame, access, proof, statement, who, purpose, earliest):
    require(type(proof) is Proof and type(proof.envelope) is dict
            and proof.envelope.get("signer_id") == who, "BLIND_SIGNATURE")
    body = verify_attestation(
        proof.envelope, proof.attachments, access.trust.issuers, subject=identity(statement),
        purpose=purpose, evaluation_time=access.now, max_age=access.max_age,
        withdrawn=access.trust.withdrawn | access.trust.advisories,
    )
    require(proof.envelope["issued_at"] >= earliest and canonical(body) == canonical(statement),
            "BLIND_SIGNATURE")
    return identity(proof.envelope)


def _locked(method):
    @wraps(method)
    def locked(self, *args, **kwargs):
        with self._lock:
            return method(self, *args, **kwargs)
    return locked


class BlindStudy:
    """Single-use custodian session. A lost live session burns its reserved cohort."""

    def __init__(self, path, frame, *, access, adoption):
        require(type(frame) is Frame and type(access) is Access and access.head is None, "BLIND_SEAL")
        frame.check(access.trust, access.now, access.max_age)
        pin = _proof(frame, access, adoption, frame.commitment(), frame.people.custodian,
                     "protocol-commitment", 0)
        self._db, self._lock, self._f = Database(path), RLock(), frame
        with self._db.transaction() as con:
            require(not con.execute("SELECT 1 FROM sqlite_master WHERE name='audit'").fetchone(),
                    "BLIND_REUSED")
            self._head = append_event(con, "registered", {
                **frame.commitment(), "proof": pin, "at": access.now,
            })
        self._proofs = [(adoption, frame.commitment(), frame.people.custodian, "protocol-commitment", 0)]
        self._phase, self._time = "REGISTERED", access.now
        self._spent, self._active, self._patches = set(), {}, {}
        self._reviews, self._outcomes, self._evidence = {}, {}, {}
        self._started, self._used, self._jobs = {}, set(), {}
        self._pins = set()
        self._materials = {t.solver.identity: raw_digest(t.material) for t in frame.targets.values()}
        self._orders, self._reservations, self._policies = {}, {}, {}

    @property
    def head(self):
        return self._head

    def _guard(self, access, phase, *, audit=False):
        require(self._phase != "INVALID", "BLIND_INVALIDATED")
        require(self._phase == phase, "BLIND_ORDER")
        require(type(access) is Access and self._head == access.head, "BLIND_STALE")
        require(type(access.now) is int and access.now >= self._time, "BLIND_CLOCK")
        self._f.check(access.trust, access.now, access.max_age, full=audit)
        require(self._pins.isdisjoint(access.trust.withdrawn | access.trust.advisories), "BLIND_REVOKED")
        if audit:
            with self._db.read_transaction() as con:
                require(audit_chain(con)["head"] == self._head, "BLIND_STALE")

    def _log(self, kind, at, **payload):
        with self._db.transaction() as con:
            row = con.execute("SELECT digest FROM audit ORDER BY seq DESC LIMIT 1").fetchone()
            require(row and row[0] == self._head, "BLIND_STALE")
            nxt = append_event(con, kind, {"at": at, **payload})
        self._head, self._time = nxt, at

    @_locked
    def invalidate(self, reason, evidence):
        require(reason in INCIDENTS and address(evidence), "BLIND_INCIDENT")
        self._phase = "INVALID"
        self._log("invalid", self._time, reason=reason, evidence=evidence)

    def _fatal(self, reason, evidence):
        self.invalidate(reason, evidence)
        raise VerificationError("BLIND_" + reason)

    def _isolate(self, record, token):
        if (type(record) is not Isolation or record.clean is not True
                or not all(map(address, (record.worker, record.cache, record.conversation, record.audit)))):
            self._fatal("CACHE", token)
        if record.timing_hidden is not True:
            self._fatal("TIMING", record.audit)
        if record.private_reads is not False:
            self._fatal("EXPOSURE", record.audit)
        namespaces = {record.worker, record.cache, record.conversation}
        if len(namespaces) != 3 or not self._spent.isdisjoint(namespaces):
            self._fatal("CACHE", record.audit)
        self._spent.update(namespaces)

    def _remember(self, access, proof, body, who, purpose, earliest):
        pin = _proof(self._f, access, proof, body, who, purpose, earliest)
        self._proofs.append((proof, body, who, purpose, earliest))
        return pin

    def freeze_statement(self, editors, development):
        # Include failed transitions as unchanged versions with their own history.
        require(type(editors) is dict and editors.keys() == set(GENERATIONS) - {"unchanged"}
                and all(map(address, editors.values())) and editors["E0"] == self._f.initial
                and address(development), "BLIND_EDITORS")
        return {"format": "scicert-blind-freeze/1", "registration": self._f.seal,
                "head": self._head, "editors": dict(editors), "development": development}

    @_locked
    def freeze(self, editors, development, *, access, proof):
        self._guard(access, "REGISTERED", audit=True)
        body = self.freeze_statement(editors, development)
        pin = self._remember(access, proof, body, self._f.people.operator, "origin", self._time)
        self._editors = dict(body["editors"], unchanged=None)
        self._pins.update([development, *editors.values()])
        self._log("frozen", access.now, proof=pin, statement=body)
        self._phase = "EDIT"

    @_locked
    def dispatch(self, block, *, isolation, access):
        self._guard(access, "EDIT")
        require(block in self._f.blocks, "BLIND_TARGET")
        if block not in self._orders:
            self._orders[block] = self._f.order(block)
        index = self._started.get(block, 0)
        order = self._orders[block]
        require(index < len(order), "BLIND_REUSED")
        cell = order[index]
        self._isolate(isolation, cell.ticket)
        image = self._f.targets[block].clone()
        interface = self._f.common if cell.arm.startswith("common/") else self._f.native[cell.generation]
        copy = Copy(cell.ticket, image, self._editors[cell.generation], interface, cell.stream)
        self._log("reserved", access.now, ticket=cell.ticket, image=image.identity,
                  isolation=asdict(isolation), feedback=interface)
        self._active[cell.ticket] = cell
        self._started[block] = index + 1
        return copy

    @_locked
    def submit(self, token, *, base, disposition, candidate, record, access, lineage=None):
        """Host closes the generation. All failed transitions carry the original."""
        self._guard(access, "EDIT")
        require(token in self._active and address(record), "BLIND_TICKET")
        cell = self._active[token]
        image = self._f.targets[cell.block]
        if (base != image.identity or type(candidate) is not Program or candidate.role != "solver"
                or disposition not in FAILURES | {"RETAIN"}
                or (cell.generation == "unchanged" and disposition != "UNCHANGED")
                or (disposition == "RETAIN") == (candidate.identity == image.solver.identity)):
            self._fatal("SUBSTITUTION", token)
        if disposition == "RETAIN" or lineage is not None:
            if type(lineage) is not EditorLineage:
                self._fatal("LEDGER", token)
            trace = lineage.trace()
            initial, steps = trace["initial"], trace["transitions"]
            policy = initial["policy"]
            feedback = self._f.common if cell.arm.startswith("common/") else self._f.native[cell.generation]
            if (initial["mode"] != "target" or (initial["arm"], initial["seed"]) != (cell.arm, cell.seed)
                    or policy["budget"] != self._f.plan.identity or policy["instructions"] != feedback
                    or policy["custody"] != image.access
                    or policy["retention"] != self._f._registration["selection"]):
                self._fatal("LEDGER", token)
            if (trace["head"] != record or len(steps) != 1 or steps[0]["target"] != image.solver.identity
                    or not steps[0]["accounting_complete"] or steps[0]["next_target"] != candidate.identity
                    or steps[0]["proposer"] != self._editors[cell.generation]
                    or steps[0]["selection"]["disposition"] != disposition):
                self._fatal("LEDGER", token)
            # Tools, verification and admissible edits remain identical even when
            # the native diagnostic feed changes. Only instructions can vary.
            common_policy = identity({k: v for k, v in policy.items() if k != "instructions"})
            if self._policies.setdefault(cell.block, common_policy) != common_policy:
                self._fatal("SUBSTITUTION", token)
            for i, account in enumerate(steps[0]["accounting"]):
                ticket = account["reservation"]
                if ticket in self._reservations or i >= 4:
                    self._fatal("LEDGER", token)
                self._reservations[ticket] = (cell.arm, image.solver.identity, cell.seed, i,
                                               raw_digest(image.material))
        self._log("sealed-edit", access.now, ticket=token, base=base, candidate=candidate.identity,
                  disposition=disposition, attempts=record)
        self._patches[token] = (cell, candidate, disposition, record)
        self._pins.update((record, candidate.identity))
        del self._active[token]

    @_locked
    def edits_statement(self, ledger):
        require(self._phase == "EDIT" and not self._active and len(self._patches)
                == len(self._f.blocks) * self._f._registration["copies"], "BLIND_INCOMPLETE_EDITS")
        require(type(ledger) is ResourceLedger and ledger.plan.identity == self._f.plan.identity,
                "BLIND_LEDGER")
        snapshot = ledger.snapshot()
        require(snapshot["complete"], "BLIND_LEDGER")
        # Compare the actual dispatches with the private assignment, once per ledger.
        remaining = dict(self._reservations)
        with ledger.read_transaction() as con:
            require(audit_chain(con)["head"] == snapshot["head"], "BLIND_LEDGER")
            for raw, ticket in con.execute("SELECT payload,digest FROM audit WHERE kind='reserved'"):
                request = decode(raw)["request"]
                slot = request["slot"]
                match = (slot["arm"], slot["target"], slot["seed"], slot["index"], request["context"])
                if ticket in remaining and (remaining.pop(ticket) != match or request["tool"] != "scicert.edit"):
                    self._fatal("SUBSTITUTION", ticket)
                if request["context"] != self._materials[slot["target"]] or request["evidence"]:
                    self._fatal("EXPOSURE", ticket)
        require(not remaining, "BLIND_LEDGER")
        return {"format": "scicert-blind-edits/1", "registration": self._f.seal,
                "head": self._head, "budget": snapshot["head"], "n": len(self._patches)}

    @_locked
    def close_edits(self, ledger, *, access, proof):
        self._guard(access, "EDIT", audit=True)
        body = self.edits_statement(ledger)
        pin = self._remember(access, proof, body, self._f.people.operator, "origin", self._time)
        self._log("all-edits", access.now, proof=pin, statement=body)
        self._closure = self._head
        self._phase = "SCORE"
        for cell, _, _, _ in self._patches.values():
            for case in self._f.cases[cell.block]:
                self._jobs[self._f.case_ticket(cell, case)] = (cell.ticket, case)

    @_locked
    def run_view(self, family, *, access):
        """Return randomly ordered pending one-use tickets to the custodian."""
        self._guard(access, "SCORE")
        require(family in FAMILIES, "BLIND_FAMILY")
        return tuple(sorted(t for t, (_, case) in self._jobs.items()
                            if case.family == family and t not in self._used))

    @_locked
    def reserve_case(self, token, *, isolation, access):
        self._guard(access, "SCORE")
        require(token in self._jobs and token not in self._used, "BLIND_REUSED")
        ticket, case = self._jobs[token]
        cell, candidate, _, _ = self._patches[ticket]
        self._isolate(isolation, token)
        self._log("case-exposure", access.now, token=token, isolation=asdict(isolation))
        self._used.add(token)
        return Job(token, candidate, case.original, case.permission,
                   opaque(self._f._key, "case-stream", cell.stream, case.original))

    @_locked
    def observe(self, token, *, evidence, meter, access):
        """Evidence is a blinded output or explicit failure record, never an editor trace."""
        self._guard(access, "SCORE")
        require(token in self._used and token not in self._evidence
                and address(evidence) and address(meter), "BLIND_OBSERVATION")
        self._log("observed", access.now, token=token, evidence=evidence, meter=meter)
        self._pins.update((evidence, meter))
        self._evidence[token] = evidence
        self._last_observation = access.now

    @_locked
    def review_view(self, family, *, access):
        self._guard(access, "SCORE")
        require(family in FAMILIES and len(self._evidence) == len(self._jobs), "BLIND_MISSING")
        return tuple(Observation(t, self._evidence[t], self._f.scoring[family])
                     for t in sorted(self._jobs) if self._jobs[t][1].family == family)

    @_locked
    def outcome_statement(self, family, scores, *, access):
        view = self.review_view(family, access=access)
        require(type(scores) is tuple and len(scores) == len(view), "BLIND_MISSING")
        rows = []
        for ob, score in zip(view, scores):
            require(type(score) is Score and ob.token == score.token and score.status in VERDICTS
                    and address(score.result), "BLIND_OUTCOME")
            rows.append(identity({"observation": asdict(ob), "score": asdict(score)}))
        return {"format": "scicert-blind-table/1", "registration": self._f.seal,
                "sealed_edits": self._closure, "family": family, "n": len(rows), "table": identity(rows)}

    @_locked
    def close_table(self, family, scores, *, access, proof):
        self._guard(access, "SCORE", audit=True)
        require(family not in self._reviews, "BLIND_REUSED")
        body = self.outcome_statement(family, scores, access=access)
        reviewer = getattr(self._f.people, family)
        pin = self._remember(access, proof, body, reviewer, "review", self._last_observation)
        self._log("signed-outcomes", access.now, reviewer=reviewer, statement=body, proof=pin)
        self._reviews[family] = pin
        self._outcomes.update((s.token, s) for s in scores)
        self._pins.update(s.result for s in scores)
        if self._reviews.keys() == set(FAMILIES):
            self._phase = "SIGNED"

    @_locked
    def open(self, *, access, key):
        self._guard(access, "SIGNED", audit=True)
        if type(key) is not bytes or raw_digest(key) != self._f.commitment()["key"]:
            self._fatal("ASSIGNMENT", self._f.seal)
        for proof, body, who, purpose, earliest in self._proofs:
            _proof(self._f, access, proof, body, who, purpose, earliest)
        require(set(self._outcomes) == set(self._jobs), "BLIND_MISSING")
        self._log("opened", access.now, reviews=self._reviews, reference=self._f.commitment()["reference"])
        self._phase = "OPEN"
        return self._head

    @_locked
    def revealed_block(self, block, *, access):
        """Only a signed, fully allocated table can be joined. Missingness remains a row."""
        self._guard(access, "OPEN")
        require(block in self._f.blocks, "BLIND_TARGET")
        result = []
        for cell in self._orders[block]:
            _, candidate, disposition, record = self._patches[cell.ticket]
            for case in self._f.cases[block]:
                score = self._outcomes[self._f.case_ticket(cell, case)]
                result.append({**asdict(cell), "family": case.family, "case": case.original,
                               "candidate": candidate.identity, "disposition": disposition,
                               "attempts": record, "score": asdict(score),
                               "edited_and_measured": disposition == "RETAIN" and score.status == "MEASURED"})
        return result
