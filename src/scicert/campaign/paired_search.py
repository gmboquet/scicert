"""Matched solver development with restricted diagnostic views and a separate transfer boundary."""
from __future__ import annotations

from collections import Counter
from dataclasses import asdict, dataclass, replace
from threading import RLock

from ..core.codec import raw_digest
from ..core.errors import VerificationError, require
from ..language.v1.campaigns import CampaignLedger
from ..language.v1.compiler import canonical, decode_json, digest
from ..language.v1.edits import Program
from .blind_editors import Access, _proof
from .editor_frame import FAMILIES, Frame, Unit, opaque
from .editor_lineage import EditorLineage, Selection
from .resource_ledger import ResourceLedger
from .resources import Dispatch, Plan, Slot, address, identity
from .revision_history import RevisionHistory
from .self_revision import DevelopmentJudge, Review, Study, _campaign, _literals


SEARCH = ("A", "B", "C", "permuted", "reset")
STAGES = ("", ".information", ".review")
ACCOUNTS = tuple(a + stage for a in SEARCH for stage in STAGES)
KINDS = ("contradiction", "obligation", "distinction", "unresolved")


@dataclass(frozen=True)
class Diagnostic:
    kind: str
    priority: int
    signal: int
    basis: str

    def __post_init__(self):
        require(self.kind in KINDS and type(self.priority) is int and 0 <= self.priority < 2**31
                and type(self.signal) is int and abs(self.signal) < 2**60 and address(self.basis),
                "PAIR_DIAGNOSTIC")
        require(self.kind != "unresolved" or self.signal == 0, "PAIR_UNRESOLVED")


def ranked_prompt(common, stratum, diagnostics):
    """Pin both the legal task material and the ordered basis of the directional hint."""
    from .self_revision import Signal
    require(type(diagnostics) is tuple and diagnostics and all(type(d) is Diagnostic for d in diagnostics)
            and len({d.basis for d in diagnostics}) == len(diagnostics), "PAIR_DIAGNOSTIC")
    ordered = sorted(diagnostics, key=lambda d: (-d.priority, KINDS.index(d.kind), d.basis))
    body = {"format": "scicert-development-prompt/1", "stratum": stratum,
            "task": raw_digest(common), "diagnoses": [asdict(d) for d in ordered]}
    return Signal(stratum, common, ordered[0].signal, digest(body)), body


@dataclass(frozen=True)
class Design:
    family: str
    study: Study
    development: Plan
    parent: Program
    frame: Frame
    inventory: tuple[Unit, ...]
    rankings: tuple[tuple[Diagnostic, ...], ...]
    transfer_rules: str
    transfer_limits: str

    def prepare(self, plan):
        require(self.family in FAMILIES and type(self.study) is Study and type(self.frame) is Frame
                and type(self.parent) is Program and self.parent.role == "solver"
                and type(self.inventory) is tuple and all(type(u) is Unit for u in self.inventory)
                and address(self.transfer_rules) and address(self.transfer_limits), "PAIR_DESIGN")
        require(type(plan) is Plan and plan.stage == "paired-search" and plan.arms == ACCOUNTS
                and plan.study == self.frame.plan.study == self.development.study
                and plan.targets == (self.parent.identity,) and self.study.editor.identity == self.frame.initial
                and (plan.transitions, plan.rounds, plan.slots) == (2, 4, 4)
                and plan.per_slot.cpu_ms > 0 and plan.per_slot.evidence_reads >= 2, "PAIR_BUDGET")
        require(identity(sorted(identity(u.record()) for u in self.inventory))
                == self.frame._registration["inventory"], "PAIR_SPLIT")
        development = {u.original: u for u in self.inventory if u.family == self.family and u.role == "revision"}
        require(self.parent.identity in development and type(self.rankings) is tuple
                and len(self.rankings) == len(self.study.prompts), "PAIR_DEVELOPMENT")
        bodies = []
        for s, diagnostics in zip(self.study.prompts, self.rankings):
            derived, body = ranked_prompt(s.common, s.stratum, diagnostics)
            require(s == derived and s.source in development and raw_digest(s.common) in development and all(
                d.basis in development for d in diagnostics), "PAIR_EXPOSURE")
            bodies.append(body)
        policy = self.study.policy(self.development)
        policy = replace(policy, budget=plan.identity, tools=digest([asdict(t) for t in plan.tools]))
        require({t.name: t.implementation for t in plan.tools} == {
            "scicert.edit": policy.verifier, "scicert.information": policy.verifier,
            "scicert.review": self.study.judge}, "PAIR_TOOLS")
        require(self.parent.source != self.study.editor.source and self.study.screening
                != self.study.judge, "PAIR_ROLES")
        manifest = {"format": "scicert-paired-search/1", "family": self.family,
                    "frame": self.frame.seal, "parent": self.parent.manifest,
                    "procedure": self.study.editor.manifest, "policy": policy.manifest,
                    "development": self.development.identity, "screen": self.study.screening,
                    "stream": self.study.stream, "inputs": [s.record() for s in self.study.prompts], "rankings": bodies,
                    "transfer_rules": self.transfer_rules, "transfer_limits": self.transfer_limits,
                    "unchanged": self.parent.identity, "plan": plan.identity}
        return policy, manifest


class PairedSearch:
    """One adopted roster, one ledger and one deterministic search order per parent and seed."""

    def __init__(self, path, design, ledger, *, adopted, judge):
        require(type(design) is Design and type(ledger) is ResourceLedger, "PAIR_DESIGN")
        policy, manifest = design.prepare(ledger.plan)
        require(adopted == digest(manifest), "PAIR_ADOPTION")
        require(type(judge) is DevelopmentJudge and (judge.identity, judge.screening) ==
                (policy.judge, design.study.screening), "PAIR_JUDGE")
        self._policy, self._design, self._ledger = policy, design, ledger
        self._judge, self._adopted = judge, adopted
        self._plans, self._chains, self._versions, self._streams = {}, {}, {}, {}
        self._generation, self._busy, self._lock = 0, False, RLock()
        self._reviewed = []
        self._freeze = None
        self._scored = False
        root, _ = design.study.editor.checked()
        self._reset = _literals(root, "study_memory")
        self._order = _literals(root, "study_retention")[0]
        originals = [design.parent.source, design.parent.memory, *design.parent.dependencies,
                     design.study.editor.source, design.study.editor.memory, *design.study.editor.dependencies,
                     *(s.common for s in design.study.prompts)]
        self._history = RevisionHistory(path, manifest, originals=originals)
        require(len(self._history.events()) == 1 and not ledger.snapshot()["slots"], "PAIR_SPENT")
        for seed in ledger.plan.seeds:
            for arm in SEARCH:
                campaign = _campaign(policy, adopted, arm, seed)
                self._plans[arm, seed] = campaign
                self._chains[arm, seed] = EditorLineage(CampaignLedger(campaign), policy,
                    editor=design.study.editor, target=replace(design.parent), mode="target", arm=arm, seed=seed)
                self._versions[arm, seed] = [design.parent]
        self._history.append("started", {"adoption": adopted, "head": ledger.snapshot()["head"]})

    def _request(self, stage, arm, seed, g, i, context, evidence=()):
        plan = self._ledger.plan
        slot = Slot(arm + stage, self._design.parent.identity, seed, g, i // 4, i % 4)
        campaign = self._plans[arm, seed]
        attempt = digest({"campaign": campaign.identity, "generation": g, "slot": i})
        if stage:
            attempt = digest([attempt, stage])
        return Dispatch(slot, attempt, digest([self._adopted, attempt]), context, plan.compute_class,
                        0, 0, plan.per_slot.cpu_ms, 0, "scicert" + (stage or ".edit"), evidence)

    def _charged(self, request, work, measure):
        result = self._ledger.dispatch(request, work, classify=lambda _: "SUCCESS", measure=measure,
                                       output_identity=digest)
        self._ledger.close(request.slot, "SUCCESS")
        return result

    def _step(self, arm, seed, g, clock, measure):
        chain = self._chains[arm, seed]
        current = chain.target
        entries, eligible, reviews = [], [], []
        require(current == self._versions[arm, seed][g], "PAIR_PARENT")
        self._history.append("begin", {"arm": arm, "seed": seed, "generation": g,
                            "parent": current.identity, "editor": chain.active.identity})
        stopped = False
        for i in range(16):
            stages = (".information", "", ".review")
            if stopped:
                for stage in stages:
                    self._ledger.close(self._request(stage, arm, seed, g, i, self._adopted).slot, "UNUSED")
                continue
            # Determine the disclosed input before charging, without giving the editor
            # the private study, strata, identities of other arms or any evaluator field.
            raw, donor = self._design.study.prompt(arm, g, i, current.identity)
            record = decode_json(raw)
            record["stream"] = digest([record["stream"], seed])
            raw = canonical(record)
            source = self._design.study.prompts[g * 16 + i]
            basis = (raw_digest(source.common),) + ((donor,) if donor else ())
            index = 0
            request = self._request(stages[index], arm, seed, g, i, raw_digest(raw), basis)
            try:
                info = self._charged(request, lambda ticket: {"ticket": ticket, "input": raw_digest(raw),
                                     "donor": donor, "roster": source.source}, measure)
                self._history.append("information", info, raw)
                index = 1
                request = self._request(stages[index], arm, seed, g, i, raw_digest(raw))
                p = chain.budgeted_offer(raw, resources=self._ledger, request=request,
                                         clock=clock, measure=measure)
                entries.append(p)
                if arm in ("A", "B"):
                    key = (seed, g, i, current.identity)
                    common = (raw_digest(raw), p.status, p.patch.identity if p.patch else None)
                    require(self._streams.setdefault(key, common) == common, "PAIR_PROPOSAL_ORDER")
                self._history.append("proposal", {"arm": arm, "seed": seed, "generation": g, "index": i,
                                     "entry": p.manifest}, *(v for v in (
                                     p.execution, p.candidate.source if p.candidate else None) if v is not None))
                # No judge feedback or veto details return to the generating editor.
                index = 2
                context = digest({"study": self._adopted, "parent": current.identity, "seed": seed,
                                  "generation": g, "index": i, "proposal": p.identity})
                request = self._request(stages[index], arm, seed, g, i, context)

                def evaluate(ticket):
                    verdicts = self._judge.evaluate(context, current, (p,))
                    require(type(verdicts) is tuple and len(verdicts) == 1 and type(verdicts[0]) is Review
                            and verdicts[0].proposal == p.identity and verdicts[0].context == context,
                            "PAIR_REVIEW")
                    return {"ticket": ticket, "verdict": asdict(verdicts[0])}

                receipt = self._charged(request, evaluate, measure)
                self._history.append("review", receipt)
                r = Review(**receipt["verdict"])
                reviews.append(r)
                if (p.status == "PROPOSED" and r.admissible and r.verdict == "BETTER"
                        and (arm == "A" or not r.veto) and (arm != "reset" or p.patch.site not in self._reset)):
                    eligible.append(p.identity)
            except VerificationError as e:
                if e.code != "RESOURCE_EXHAUSTED":
                    raise
                self._ledger.close(request.slot, "EXHAUSTED")
                for stage in stages[index + 1:]:
                    self._ledger.close(self._request(stage, arm, seed, g, i, self._adopted).slot, "UNUSED")
                self._history.append("exhausted", {"request": request.record()})
                stopped = True
        selected = eligible[0 if self._order == "first_strict" else -1] if eligible else None
        if len(reviews) != len(entries):
            selected = None
        verdict = ("RETAIN" if selected else "EXHAUSTED" if stopped else
                   "MISSING" if all(r.verdict == "MISSING" for r in reviews) else "REJECT")
        step = chain.close(Selection(self._policy.identity, self._policy.judge, chain.slate,
                           verdict, selected, digest([asdict(r) for r in reviews])))
        self._history.append("closed", {"step": step, "seed": seed, "arm": arm,
                             "budget": self._ledger.snapshot()["head"]}, chain.target.source)
        self._versions[arm, seed].append(chain.target)
        self._reviewed.append({"arm": arm, "seed": seed, "generation": g + 1,
                               "prior": current.identity, "after": chain.target.identity,
                               "proposals": len(entries), "reviews": len(reviews),
                               "retained": step["retained"], "outcome": verdict,
                               "findings": [r.verdict for r in reviews]})

    def advance(self, *, clock, measure):
        with self._lock:
            require(not self._busy and self._generation < 2, "PAIR_SPENT")
            self._busy = True
            for seed in self._ledger.plan.seeds:
                for arm in SEARCH:
                    self._step(arm, seed, self._generation, clock, measure)
            self._generation += 1
            self._busy = False

    def instance_report(self):
        return {"scope": "development", "study": self._adopted, "generations": self._generation,
                "rows": decode_json(canonical(self._reviewed)), "history": self._history.head,
                "resources": self._ledger.snapshot(), "interrupted": self._busy,
                "transfer_established": False, "checkpoint_authorized": False}

    @property
    def head(self):
        return self._history.head

    def freeze(self, *, access):
        with self._lock:
            require(not self._busy and self._generation == 2 and self._freeze is None, "PAIR_ORDER")
            frame = self._design.frame
            frame.check(access.trust, access.now, access.max_age)
            snapshot = self._ledger.snapshot()
            require(snapshot["complete"] and access.head == self._history.head, "PAIR_LEDGER")
            self._freeze = self._history.append("freeze", {
                "parent": self._design.parent.identity, "adopted": self._adopted,
                "versions": {f"{a}/{s}": [p.identity for p in versions]
                             for (a, s), versions in self._versions.items()},
                "at": access.now, "budget": snapshot["head"]})
            self._at = access.now
            return self._freeze

    def _jobs(self):
        require(self._freeze is not None, "PAIR_ORDER")
        jobs = {}
        cases = [u for u in self._design.inventory
                 if u.family == self._design.family and u.role == "transfer"]
        for u in cases:
            for seed in self._ledger.plan.seeds:
                baseline = self._design.parent
                versions = [("unchanged", 0, baseline)]
                versions.extend((a, g, self._versions[a, seed][g]) for a in SEARCH for g in (1, 2))
                for arm, g, program in versions:
                    token = opaque(self._design.frame._key, "solver-transfer", self._freeze, u.original, seed, arm, g)
                    jobs[token] = (u, seed, arm, g, program)
        return jobs

    def transfer_jobs(self, *, access):
        """One issue of the complete roster after freeze, to the independent runner only."""
        with self._lock:
            require(self._freeze and self._history.head == self._freeze and access.head == self._freeze
                    and access.now >= self._at, "PAIR_ORDER")
            self._design.frame.check(access.trust, access.now, access.max_age)
            jobs = self._jobs()
            self._issued = self._history.append("transfer-issued", {
                "at": access.now, "roster": digest(sorted(jobs)), "limits": self._design.transfer_limits})
            self._issued_at = access.now
            return tuple(TransferJob(t, replace(p), u.original, u.permission, seed,
                         self._design.transfer_limits) for t, (u, seed, a, g, p) in sorted(jobs.items()))

    def transfer_pairs(self):
        require(getattr(self, "_issued", None) == self._history.head and not self._scored, "PAIR_ORDER")
        jobs = self._jobs()
        expected = set()
        by_key = {(u.original, s, a, g): token for token, (u, s, a, g, p) in jobs.items()}
        for token, (u, s, arm, g, _) in jobs.items():
            if arm == "unchanged":
                continue
            control = lambda a, k: by_key[u.original, s, a, k]
            expected.add((token, control("unchanged", 0)))
            if g == 2:
                expected.add((token, control(arm, 1)))
            if arm == "C":
                expected.update((token, control(a, g)) for a in ("A", "B", "permuted", "reset"))
            if arm == "B":
                expected.add((token, control("A", g)))
        return tuple(sorted(expected))

    def transfer_statement(self, scores):
        expected = set(self.transfer_pairs())
        jobs = self._jobs()
        require(type(scores) is tuple and all(type(r) is TransferScore for r in scores)
                and len(scores) == len(expected) and {(r.candidate, r.control) for r in scores} == expected,
                "PAIR_ROSTER")
        observations = {}
        rows = []
        for r in scores:
            for token, result, costs in ((r.candidate, r.output, r.meter), (r.control, r.reference, r.other_meter)):
                require(observations.setdefault(token, (result, costs)) == (result, costs), "PAIR_CHANGED_RESULT")
            rows.append(digest(asdict(r)))
        return {"format": "scicert-solver-transfer/1", "freeze": self._freeze, "issue": self._issued,
                "family": self._design.family, "rules": self._design.transfer_rules,
                "limits": self._design.transfer_limits, "jobs": len(jobs), "comparisons": len(expected),
                "table": digest(sorted(rows))}

    def transfer_report(self, scores, *, proof, access):
        with self._lock:
            statement = self.transfer_statement(scores)
            require(type(access) is Access and access.head == self._issued, "PAIR_LEDGER")
            frame = self._design.frame
            frame.check(access.trust, access.now, access.max_age)
            blocked = access.trust.withdrawn | access.trust.advisories
            require(blocked.isdisjoint((self._freeze, self._issued, self._adopted,
                    self._design.transfer_rules, self._design.transfer_limits))
                    and all(blocked.isdisjoint((r.output, r.reference, r.evidence, r.meter, r.other_meter))
                            for r in scores), "PAIR_WITHDRAWN")
            evaluator = getattr(frame.people, self._design.family)
            pin = _proof(frame, access, proof, statement, evaluator, "review", self._issued_at)
            jobs, groups = self._jobs(), {}
            for r in scores:
                _, _, arm, g, p = jobs[r.candidate]
                _, _, ref, k, q = jobs[r.control]
                key = f"{arm}.{g}/{ref}.{k}"
                status = r.status
                if p.identity == q.identity and status in ("IMPROVEMENT", "REGRESSION"):
                    require(False, "PAIR_IDENTICAL")
                groups.setdefault(key, Counter())[status] += 1
            rows = {}
            for key, counts in sorted(groups.items()):
                # A descriptive statement over this observed roster only. An
                # independent inference policy decides any wider population claim.
                if counts["REGRESSION"] or counts["INCOMPARABLE"]:
                    verdict = "HARM_OR_TRADEOFF"
                elif set(counts) - {"IMPROVEMENT", "TIE"}:
                    verdict = "UNRESOLVED"
                elif counts["IMPROVEMENT"]:
                    verdict = "GAIN_ON_ROSTER"
                else:
                    verdict = "NO_GAIN"
                rows[key] = {"observations": sum(counts.values()), "counts": dict(counts), "scope": verdict}
            self._history.append("transfer-closed", {"statement": statement, "signature": pin},
                                 *(canonical(asdict(r)) for r in scores))
            self._scored = True
            return {"scope": "frozen transfer roster", "comparisons": rows, "review": pin,
                    "statement": statement, "population_gain": None, "editor_gain": None,
                    "checkpoint_authorized": False}


@dataclass(frozen=True)
class TransferJob:
    token: str
    program: Program
    case: str
    permission: str
    seed: int
    limits: str


@dataclass(frozen=True)
class TransferScore:
    candidate: str
    control: str
    output: str
    reference: str
    meter: str
    other_meter: str
    evidence: str
    status: str

    def __post_init__(self):
        require(all(map(address, (self.candidate, self.control, self.output, self.reference,
                self.meter, self.other_meter, self.evidence))) and self.status in {
                "IMPROVEMENT", "REGRESSION", "INCOMPARABLE", "TIE", "UNDERDETERMINED", "CONFLICT",
                "SAVINGS_ONLY", "MISSING", "INVALID", "TIMEOUT"}, "PAIR_RESULT")


def checkpoint_history(gate, campaign):
    """Display only actual host decisions. Current permission always requires a fresh gate check."""
    from .promotion import CheckpointPromotionGate
    require(type(gate) is CheckpointPromotionGate, "PAIR_PROMOTION_GATE")
    return {"scope": "checkpoint decisions", "campaign": campaign,
            "receipts": gate.decisions(campaign), "issued_by_search": False,
            "current_permission": None}
