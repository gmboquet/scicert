"""Two source-directed generations of an editor, with blinded transfer kept separate.

The adopted source controls what and how to propose. A host-owned independent
development review chooses among the actual patches, never a held outcome.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass
from threading import RLock

from ..core.codec import raw_digest
from ..core.errors import VerificationError, require
from ..language.v1.campaigns import Campaign, CampaignLedger, ExecutionIdentity
from ..language.v1.compiler import canonical, decode_json, digest, implementation_identity
from ..language.v1.edits import EditPolicy, Program
from ..language.v1.runtime import Limits
from .blind_editors import BlindStudy, Copy
from .editor_lineage import EditorLineage, Selection, carry_artifact as _carry
from .resource_ledger import ResourceLedger
from .resources import Dispatch, Plan, Slot, address, label
from .revision_history import RevisionHistory


ARMS = ("A", "B", "C", "permuted", "reset", "artifact", "frozen")
CONTROL = frozenset({"task", "judge", "custody", "limits", "budget", "verifier", "evaluation",
                     "result", "edit_policy", "edit_target", "retention", "confirmation"})
ACTIONS = ("propose", "screen", "retain", "carry_parent", "freeze", "clone")
VERDICTS = frozenset({"BETTER", "WORSE", "TIE", "INCOMPARABLE", "MISSING", "REJECT"})


def _literals(root, name):
    value = next((d["value"] for d in root.declarations if d.kind == "let" and d["name"] == name), None)
    require(value is not None and value.kind == "array" and value["items"]
            and all(v.kind == "string" and label(v["value"]) for v in value["items"]), "SELF_DECLARATION", name)
    result = tuple(v["value"] for v in value["items"])
    require(len(set(result)) == len(result), "SELF_DECLARATION", name)
    return result


@dataclass(frozen=True)
class Signal:
    """A development-only prompt. Shuffle only diagnostics within one declared stratum."""

    stratum: str
    common: bytes
    diagnostic: int
    source: str

    def __post_init__(self):
        require(address(self.stratum) and address(self.source) and type(self.diagnostic) is int
                and abs(self.diagnostic) < 2**60, "SELF_SIGNAL")
        row = decode_json(self.common)
        require(type(row) is dict and not row.keys() & (CONTROL | {"diagnostic", "informed",
                "generation", "round_index", "slot_index", "stream"}), "SELF_COMMON")

    def record(self):
        return {**asdict(self), "common": raw_digest(self.common)}


@dataclass(frozen=True)
class Study:
    editor: Program
    artifact: Program
    task: str
    comparison: str
    judge: str
    custody: str
    screening: str
    stream: str
    limits: Limits
    prompts: tuple[Signal, ...]
    controls: str = "assessment-only/1"

    def policy(self, plan):
        require(type(self.editor) is type(self.artifact) is Program and self.editor.role == "editor"
                and self.artifact.role == "artifact" and self.editor.source != self.artifact.source
                and type(self.limits) is Limits and all(map(address, (self.task, self.comparison,
                self.judge, self.custody, self.screening, self.stream))), "SELF_STUDY")
        require(type(plan) is Plan and plan.stage == "self-revision" and plan.arms == ARMS
                and set(plan.targets) == {self.editor.identity, self.artifact.identity}
                and len(plan.seeds) == 1 and (plan.transitions, plan.rounds, plan.slots) == (2, 4, 4)
                and plan.per_slot.cpu_ms > 0, "SELF_ALLOCATION")
        require(type(self.prompts) is tuple and len(self.prompts) == 32
                and all(type(s) is Signal for s in self.prompts), "SELF_ROSTER")
        require(self.controls in ("assessment-only/1", "during-development/2"), "SELF_CONTROLS")
        root, _ = self.editor.checked()
        other, _ = self.artifact.checked()
        require(_literals(root, "study_arms") == ARMS and _literals(root, "study_actions") == ACTIONS
                and _literals(root, "study_schedule") == ("generations_2", "rounds_4", "slots_4"),
                "SELF_SCHEDULE")
        rules = _literals(root, "study_rules")
        memory = _literals(root, "study_memory")
        ranking = _literals(root, "study_retention")
        require(ranking in (("first_strict",), ("last_strict",)), "SELF_RETENTION")
        sites = rules + memory
        require(len(set(sites)) == len(sites) and not CONTROL.intersection(sites)
                and all(not s.startswith("study_") for s in sites), "SELF_SITE")
        for module in (root, other):
            names = {n["name"] for n in module.declarations if n.kind == "let"}
            require(set(sites) <= names, "SELF_SITE")
        require(_carry(self.editor, self.artifact, sites).identity == self.editor.identity, "SELF_ARTIFACT")
        discipline = {}
        if self.controls == "during-development/2":
            state = set(decode_json(self.editor.memory))
            require(state == {"carry_" + name for name in sites}
                    and all(not (state & set(decode_json(s.common))) for s in self.prompts),
                    "SELF_RESERVED_STATE")
            discipline = {"controls": self.controls, "reset": "erase_selected_memory",
                          "artifact": "current_values_only"}
        # Different authorities and constraints are never editor-writable expressions.
        return EditPolicy(
            self.comparison, self.task, self.judge, digest(implementation_identity()),
            digest({"order": list(ranking), "screen": self.screening, **discipline}), self.custody,
            plan.identity, digest([asdict(t) for t in plan.tools]),
            digest({"profile": "bounded-self-editor/1", "rules": list(rules), "memory": list(memory),
                    "stream": self.stream}), sites, self.limits,
        )

    def manifest(self, plan):
        current = self.controls == "during-development/2"
        return {"format": "scicert-source-self-study/2" if current else "scicert-source-self-study/1",
                **({"controls": self.controls} if current else {}), "editor": self.editor.manifest,
                "artifact": self.artifact.manifest, "policy": self.policy(plan).manifest,
                "plan": plan.identity, "stream": self.stream, "screening": self.screening,
                "roster": [s.record() for s in self.prompts]}

    def prompt(self, arm, generation, index, parent):
        require(arm in ARMS and type(generation) is int and generation in (0, 1)
                and type(index) is int and 0 <= index < 16 and address(parent), "SELF_SLOT")
        group = self.prompts[16 * generation:16 * generation + 16]
        row = group[index]
        donor = index
        if arm == "permuted":
            # Derange within strata, with a committed stream and no outcome-dependent draw.
            peers = sorted((i for i, other in enumerate(group) if other.stratum == row.stratum),
                           key=lambda i: digest([self.stream, generation, "shuffle", i]))
            require(len(peers) > 1, "SELF_SHUFFLE")
            donor = peers[(peers.index(index) + 1) % len(peers)]
        informed = arm not in ("A", "B")
        stream = digest([self.stream, generation, index, parent])
        raw = canonical({**decode_json(row.common), "generation": generation, "round_index": index // 4,
                         "slot_index": index % 4, "stream": stream, "informed": informed,
                         "diagnostic": group[donor].diagnostic if informed else 0})
        return raw, group[donor].source if informed else None


@dataclass(frozen=True)
class Review:
    """Independent development verdict for one exact proposal against one context."""

    context: str
    proposal: str
    verdict: str
    admissible: bool
    veto: bool
    evidence: str
    charges: str

    def __post_init__(self):
        require(all(map(address, (self.context, self.proposal, self.evidence, self.charges)))
                and self.verdict in VERDICTS and type(self.admissible) is type(self.veto) is bool,
                "SELF_REVIEW")


def _campaign(policy, initial, arm, seed):
    identifier = digest({"study": initial, "arm": arm, "seed": seed})
    execution = ExecutionIdentity(initial, policy.instructions, policy.verifier)
    return Campaign(identifier, execution, protocol_identity=policy.identity,
                    selection_policy_identity=policy.retention,
                    confirmation_cutoff=2**60, selection_cutoff=2**60 + 1)


@dataclass(frozen=True)
class DevelopmentJudge:
    """Bound by the host before generation, outside the source editor."""

    identity: str
    screening: str
    evaluate: object

    def __post_init__(self):
        require(address(self.identity) and address(self.screening) and callable(self.evaluate), "SELF_JUDGE")


class RevisionDriver:
    """A single arm with all proposal slots reserved from the shared ledger."""

    def __init__(self, path, study, resources, *, arm, adoption, judge):
        require(type(study) is Study and type(resources) is ResourceLedger and arm in ARMS, "SELF_STUDY")
        require(type(judge) is DevelopmentJudge and judge.identity == study.judge
                and judge.screening == study.screening, "SELF_JUDGE")
        self._judge = judge
        plan = resources.plan
        manifest = study.manifest(plan)
        require(digest(manifest) == adoption, "SELF_ADOPTION")
        self._study, self._arm, self._resources = study, arm, resources
        self._policy, self._adoption, self._seed = study.policy(plan), adoption, plan.seeds[0]
        root, _ = study.editor.checked()
        self._memory = _literals(root, "study_memory")
        self._order = _literals(root, "study_retention")[0]
        self._campaign = _campaign(self._policy, adoption, arm, self._seed)
        artifact = arm == "artifact"
        target = study.artifact if artifact else study.editor
        self._initial = target.identity
        self._chain = EditorLineage(CampaignLedger(self._campaign), self._policy, editor=study.editor,
                                    target=target, mode="fixed" if artifact else "self",
                                    arm=arm, seed=self._seed,
                                    carry=artifact and study.controls == "during-development/2")
        originals = (study.editor.source, study.editor.memory, *study.editor.dependencies,
                     study.artifact.source, study.artifact.memory, *study.artifact.dependencies,
                     *(s.common for s in study.prompts))
        self._history = RevisionHistory(path, {"study": manifest, "arm": arm}, originals=originals)
        require(len(self._history.events()) == 1, "SELF_SPENT")
        self._lock, self._stopped = RLock(), False
        self._versions, self._targets = [study.editor], [target]
        # A rectangular plan allocates both bases. No arm may spend the other target's slots.
        unused = study.editor.identity if artifact else study.artifact.identity
        for g in range(2):
            for n in range(16):
                resources.close(Slot(arm, unused, self._seed, g, n // 4, n % 4), "UNUSED")
        self._history.append("allocated", {"head": resources.snapshot()["head"], "target": self._initial})

    @property
    def head(self):
        return self._history.head

    def _dispatch(self, generation, n, raw):
        plan = self._resources.plan
        slot = Slot(self._arm, self._initial, self._seed, generation, n // 4, n % 4)
        attempt = digest({"campaign": self._campaign.identity, "generation": generation, "slot": n})
        return Dispatch(slot, attempt, digest([self._adoption, self._arm, attempt]), raw_digest(raw),
                        plan.compute_class, 0, 0, plan.per_slot.cpu_ms, 0, "scicert.edit")

    def _select(self, generation, entries, context, reviews):
        require(type(reviews) is tuple and len(reviews) == len(entries) and all(
                type(r) is Review and r.context == context and r.proposal == p.identity
                for r, p in zip(reviews, entries)), "SELF_REVIEW")
        eligible = []
        for proposal, review in zip(entries, reviews):
            if (proposal.status != "PROPOSED" or not review.admissible or review.verdict != "BETTER"
                    or (self._arm != "A" and review.veto) or self._arm == "frozen"):
                continue
            # One replacement per transition. Removing a learned-memory-only edit
            # leaves exactly the old parent. Other source rules are still editable.
            if (self._study.controls == "assessment-only/1" and self._arm == "reset"
                    and proposal.patch.site in self._memory):
                continue
            if self._arm == "artifact":
                try:
                    _carry(self._study.editor, proposal.candidate, self._policy.sites)
                except VerificationError:
                    continue
            eligible.append(proposal.identity)
        retained = eligible[0 if self._order == "first_strict" else -1] if eligible else None
        ranked = retained
        if (self._study.controls == "during-development/2" and self._arm == "reset" and ranked
                and self._chain.original(ranked).patch.site in self._memory):
            # The chosen proposal changes exactly one site. Projection onto
            # the original memory therefore recovers the unchanged parent.
            retained = None
        outcome = "RETAIN" if retained else ("REJECT" if entries else "EXHAUSTED")
        if entries and all(r.verdict == "MISSING" for r in reviews):
            outcome = "MISSING"
        decision = {"generation": generation, "context": context, "verdicts": [asdict(r) for r in reviews],
                    "eligible": eligible, "selected": retained, "order": self._order}
        if self._study.controls == "during-development/2":
            decision.update(controls=self._study.controls, ranked=ranked, memory_erased=ranked != retained)
        self._history.append("review", decision)
        return Selection(self._policy.identity, self._policy.judge, self._chain.slate,
                         outcome, retained, digest(decision))

    def advance(self, *, clock, measure):
        """No caller-supplied proposer or patch. A broken host call cannot be retried."""
        with self._lock:
            g = len(self._versions) - 1
            require(not self._stopped and g < 2, "SELF_SPENT")
            self._stopped = True
            producer, parent = self._chain.active, self._chain.target
            require(producer == self._versions[g] and parent == self._targets[g], "SELF_PARENT")
            beginning = {"generation": g, "proposer": producer.identity, "parent": parent.identity,
                         "previous": self._chain.trace()["head"], "policy": self._policy.identity}
            self._history.append("begin", beginning)
            entries, closed = [], []
            for n in range(16):
                raw, donor = self._study.prompt(self._arm, g, n, parent.identity)
                request = self._dispatch(g, n, raw)
                if closed:
                    self._resources.close(request.slot, "UNUSED")
                    continue
                self._history.append("prepared", {"request": request.record(), "donor": donor}, raw)
                try:
                    p = self._chain.budgeted_offer(raw, resources=self._resources,
                                                   request=request, clock=clock, measure=measure)
                except VerificationError as e:
                    if e.code != "RESOURCE_EXHAUSTED":
                        raise
                    self._resources.close(request.slot, "EXHAUSTED")
                    closed.append(n)
                    self._history.append("refused", {"slot": n, "reason": e.code})
                    continue
                entries.append(p)
                archive = [part for part in (p.execution, p.candidate.source if p.candidate else None)
                           if part is not None]
                self._history.append("offered", p.manifest, *archive)
            # The independent host may inspect the development artifacts only.
            # Bind a complete slate and the evidence and cost of every review.
            context = digest({**beginning, "study": self._adoption, "slate": self._chain.slate})
            reviews = self._judge.evaluate(context, parent, tuple(entries)) if entries else ()
            choice = self._select(g, entries, context, reviews)
            step = self._chain.close(choice)
            self._history.append("transition", {"step": step, "refused": closed,
                                 "resource_head": self._resources.snapshot()["head"]},
                                 self._chain.active.source, self._chain.target.source,
                                 *([self._chain.active.memory] if self._study.controls == "during-development/2" else []))
            self._versions.append(self._chain.active)
            self._targets.append(self._chain.target)
            self._stopped = False
            return step

    def trace(self):
        with self._lock:
            require(not self._stopped, "SELF_INTERRUPTED")
            return {"format": "scicert-self-trace/1", "adoption": self._adoption, "arm": self._arm,
                    "lineage": self._chain.trace(), "events": self._history.events(),
                    "history": self.head, "versions": [p.identity for p in self._versions],
                    "artifacts": [p.identity for p in self._targets]}

    def require_trace(self, trace):
        require(canonical(trace) == canonical(self.trace()), "SELF_TRACE")

    def version(self, generation):
        require(not self._stopped and type(generation) is int and 0 <= generation < len(self._versions),
                "SELF_VERSION")
        return self._versions[generation]


class FrozenEditors:
    """Join actual frozen generation bytes with the independently assigned editor cells."""

    def __init__(self, drivers):
        require(type(drivers) is dict and drivers.keys() == set(ARMS)
                and all(type(d) is RevisionDriver and d._arm == arm and len(d._versions) == 3
                        and not d._stopped for arm, d in drivers.items()), "SELF_INCOMPLETE")
        require(len({d._adoption for d in drivers.values()}) == 1
                and len({id(d._resources) for d in drivers.values()}) == 1, "SELF_STUDY")
        first = drivers["C"]
        audit = first._resources.snapshot()
        require(audit["complete"], "SELF_METER")
        self._versions = {"E0": first.version(0)}
        for arm, d in drivers.items():
            if arm != "frozen":
                for generation in (1, 2):
                    version = d.version(generation)
                    if arm == "artifact":
                        hydrated = _carry(d._study.editor, d._targets[generation], d._policy.sites)
                        if d._study.controls == "during-development/2":
                            require(hydrated == version, "SELF_ARTIFACT_STATE")
                        version = hydrated
                    self._versions[f"{arm}.{generation}"] = version
        self.history = digest({"study": first._adoption, "resources": audit["head"],
                               "arms": {a: d.head for a, d in drivers.items()}})

    def identities(self):
        return {k: p.identity for k, p in self._versions.items()}

    def bind(self, session, *, access, proof):
        require(type(session) is BlindStudy, "SELF_ASSESSMENT")
        session.freeze(self.identities(), self.history, access=access, proof=proof)

    def for_copy(self, copy):
        require(type(copy) is Copy, "SELF_ASSESSMENT")
        if copy.editor is None:
            return None
        selected = next((p for p in self._versions.values() if p.identity == copy.editor), None)
        require(selected is not None, "SELF_VERSION")
        return Program("editor", selected.source, selected.dependencies, selected.memory)
