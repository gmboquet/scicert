"""Editor ancestry derived from original SciCert invocations and host retention choices.

A transition records a choice under an adopted rule. It confers no training,
promotion, scientific or editor-improvement authority.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass
from threading import RLock

from ..core.codec import raw_digest
from ..core.errors import require
from ..language.v1.campaigns import CampaignLedger, Observation
from ..language.v1.compiler import canonical, decode_json, digest
from ..language.v1.edits import EditPolicy, Program, _site, demand, pin, propose

MODES = {"self", "target", "fixed"}
OUTCOMES = {"RETAIN", "REJECT", "TIE", "INCOMPARABLE", "MISSING", "EXHAUSTED"}


@dataclass(frozen=True)
class Selection:
    policy: str
    judge: str
    slate: str
    disposition: str
    proposal: str | None
    review: str

    def __post_init__(self):
        for value in (self.policy, self.judge, self.slate, self.review):
            pin(value)
        demand(self.disposition in OUTCOMES and (self.disposition == "RETAIN") == (self.proposal is not None),
               "SELECTION", "only retention can select a changed candidate")
        if self.proposal is not None:
            pin(self.proposal)

    @property
    def identity(self):
        return digest({"format": "scicert-edit-selection/1", **asdict(self)})


def carry_artifact(editor, artifact, sites):
    """The fixed code gets only the retained named artifact values, never its history."""
    root, _ = artifact.checked()
    bindings = {n["name"]: n["value"] for n in root.declarations if n.kind == "let"}
    data = decode_json(editor.memory)
    for name in sites:
        value = bindings[name]
        field = "carry_" + name
        require(field in data and type(data[field]) is int and value.kind == "number"
                and value["text"].isdecimal() and len(value["text"]) <= 18, "SELF_ARTIFACT")
        data[field] = int(value["text"])
    return Program("editor", editor.source, editor.dependencies, canonical(data))


class EditorLineage:
    """One arm and seed per ledger. Keep the campaign executor fixed across versions."""

    def __init__(self, ledger, policy, *, editor, target, mode, arm, seed, carry=False):
        demand(type(ledger) is CampaignLedger and type(policy) is EditPolicy,
               "HOST", "supply the selected campaign and policy")
        campaign = ledger.campaign
        demand(campaign.protocol_identity == policy.identity
               and campaign.selection_policy_identity == policy.retention,
               "POLICY", "campaign selected a different policy or retention rule")
        demand(type(editor) is Program and editor.role == "editor" and type(target) is Program,
               "PROGRAM", "a source editor and original target are required")
        demand(mode in MODES and type(arm) is str and arm.strip() and type(seed) is int and 0 <= seed < 2**63,
               "CELL", "supply an editor mode, arm and seed")
        if mode == "self":
            demand(editor.identity == target.identity, "TARGET", "self-edit must name the active editor")
        else:
            demand(target.role in {"solver", "artifact"} and editor.source != target.source,
                   "TARGET", "separate targets require distinct solver or artifact programs")
        editor.checked()
        root, _ = target.checked()
        for site in policy.sites:
            _site(root, site)
        self._active, self._target = editor, target
        self._ledger, self._policy = ledger, policy
        demand(type(carry) is bool and (not carry or
               (mode == "fixed" and target.role == "artifact" and arm == "artifact"
                and carry_artifact(editor, target, policy.sites) == editor)),
               "ARTIFACT", "carry must start with the same fixed code and named artifact values")
        self._mode, self._carry = mode, carry
        self._initial = canonical({
            "format": "scicert-edit-lineage/2" if carry else "scicert-edit-lineage/1",
            "mode": mode, "arm": arm, "seed": seed,
            "campaign": campaign.identity, "executor": campaign.execution.to_dict(),
            "policy": policy.manifest, "editor": editor.manifest, "target": target.manifest,
        })
        self._pending = []
        self._history = []
        self._proposals = {}
        self._metered = {}
        self._billing_error = False
        self._head = raw_digest(self._initial)
        self._lock = RLock()

    @property
    def active(self):
        return self._active

    @property
    def target(self):
        return self._target

    @property
    def slate(self):
        with self._lock:
            return digest({"parent": self._head, "ordered_proposals": list(self._pending)})

    def original(self, proposal_id):
        """Return immutable patch, invocation bytes and any derived child for the controlled archive."""
        with self._lock:
            demand(proposal_id in self._proposals, "PROPOSAL", "unknown proposal")
            return self._proposals[proposal_id]

    def budgeted_offer(self, material, *, resources, request, clock, measure):
        """Tie one actual proposal to the ordered slot and close it even on failure."""
        from .resource_ledger import ResourceLedger
        from ..language.v1.compiler import implementation_identity

        with self._lock:
            demand(type(resources) is ResourceLedger and resources.plan.identity == self._policy.budget,
                   "BUDGET", "select the resource plan frozen in the edit policy")
            plan, slot = resources.plan, request.slot
            plan.require_tool(request, "scicert.edit", digest(implementation_identity()))
            initial = decode_json(self._initial)
            demand((slot.arm, slot.seed, slot.target) == (initial["arm"], initial["seed"], digest(initial["target"]))
                   and slot.transition == len(self._history)
                   and slot.round * plan.slots + slot.index == len(self._pending),
                   "BUDGET_SLOT", "resource allocation belongs to a different target or transition")
            demand(request.context == raw_digest(material), "BUDGET_CONTEXT", "different development material")
            expected = digest({"campaign": self._ledger.campaign.identity, "generation": slot.transition,
                               "slot": len(self._pending)})
            demand(request.attempt == expected, "BUDGET_ATTEMPT", "attempt does not match the editor slot")
            released = []

            def invoke(ticket):
                released.append(ticket)
                return self.offer(material, reservation=ticket, clock=clock)

            def classify(entry):
                if entry.status == "EDIT_UNCHANGED":
                    return "NO_OP"
                if "RESOURCE_LIMIT" in entry.status:
                    return "EXHAUSTED"
                return "SUCCESS" if entry.candidate is not None else "FAILED"

            try:
                entry = resources.dispatch(request, invoke, classify=classify, measure=measure)
                close = resources.close(slot, classify(entry))
            except BaseException:
                if released:
                    self._billing_error = True
                raise
            self._metered[entry.identity] = {"reservation": released[0], "closure": close}
            return entry

    def offer(self, material: bytes, *, reservation, clock):
        """A producer is loaded from the retained chain, never supplied by a patch."""
        with self._lock:
            pin(reservation)
            demand(type(material) is bytes and callable(clock), "INPUTS", "supply exact material and a clock")
            position = {"campaign": self._ledger.campaign.identity,
                        "generation": len(self._history), "slot": len(self._pending)}
            slot = digest(position)
            request = {
                "format": "scicert-edit-request/1", **position, "parent": self._head,
                "policy": self._policy.identity, "proposer": self._active.identity,
                "target": self._target.identity, "material": raw_digest(material),
                "reservation": reservation,
            }
            attempt = self._ledger.begin_edit(slot, request, at=clock())
            proposal = propose(attempt.identity, self._active, self._target, self._policy, material)
            outcome = ("SUCCESS" if proposal.candidate else
                       "RESOURCE_LIMIT" if "RESOURCE_LIMIT" in proposal.status else "FAILED")
            self._ledger.record_observation(Observation(
                digest({"terminal": slot}), attempt.attempt_id, kind="TERMINAL", role="EXPLORATORY",
                subject_identity=proposal.identity, observed_at=clock(), payload=proposal.manifest,
                output_identity=proposal.identity, outcome=outcome,
            ))
            self._pending.append(proposal.identity)
            self._proposals[proposal.identity] = proposal
            return proposal

    def close(self, choice: Selection):
        """Seal all alternatives. A rejected generation carries its unchanged parent."""
        with self._lock:
            demand(type(choice) is Selection and choice.policy == self._policy.identity
                   and choice.judge == self._policy.judge, "JUDGE", "judge or frozen policy changed")
            demand(choice.slate == self.slate, "SLATE", "review does not cover every current proposal")
            demand(self._pending or choice.disposition in {"MISSING", "EXHAUSTED"},
                   "EMPTY", "record the reason for an unused generation")
            parent, producer = self._target, self._active
            selected = choice.proposal
            successor = parent
            if selected is not None:
                demand(not self._billing_error, "BUDGET", "cannot retain after an incomplete settlement")
                demand(selected in self._pending, "TARGET", "proposal belongs to another generation")
                entry = self._proposals[selected]
                demand(entry.status == "PROPOSED" and entry.candidate is not None
                       and entry.producer == producer.identity and entry.target == parent.identity,
                       "PRODUCER", "no successful output by this editor against this parent")
                successor = entry.candidate
            next_editor = successor if self._mode == "self" else producer
            if self._carry:
                next_editor = carry_artifact(producer, successor, self._policy.sites)
            transition = {
                "format": "scicert-edit-transition/1", "generation": len(self._history),
                "previous": self._head, "policy": self._policy.identity,
                "proposer": producer.identity, "target": parent.identity,
                "proposals": [self._proposals[p].manifest for p in self._pending],
                "accounting": [self._metered.get(p) for p in self._pending],
                "accounting_complete": bool(self._pending) and not self._billing_error
                                       and all(p in self._metered for p in self._pending),
                "selection": asdict(choice), "retention": choice.identity,
                "retained": selected is not None, "next_editor": next_editor.identity,
                "next_target": successor.identity, "ledger_head": self._ledger.head,
            }
            if self._carry:
                transition.update(format="scicert-edit-transition/2", artifact_state={
                    "code": producer.manifest["code"], "from": parent.identity,
                    "before": producer.manifest["memory"], "to": successor.identity,
                    "after": next_editor.manifest["memory"], "sites": list(self._policy.sites)})
            sealed = canonical(transition)
            self._history.append(sealed)
            self._head = raw_digest(sealed)
            self._active, self._target = next_editor, successor
            self._pending.clear()
            return decode_json(sealed)

    def trace(self):
        with self._lock:
            demand(not self._pending, "UNFINISHED", "finish or reject all pending proposals")
            steps = [decode_json(raw) for raw in self._history]
            # An offered successor does not demonstrate that it edited anything.
            pairs = [i for i, (first, second) in enumerate(zip(steps, steps[1:]))
                     if self._mode == "self" and first["retained"] and second["retained"]
                     and first["next_editor"] == second["proposer"] != first["proposer"]]
            return {"initial": decode_json(self._initial), "transitions": steps, "head": self._head,
                    "successive_self_edits": pairs, "editor_improvement_established": False,
                    "fresh_target_established": False, "promotion_authorized": False}

    def require_trace(self, submitted):
        """Compare with independently produced events, never just submitted hashes."""
        actual = self.trace()
        demand(canonical(submitted) == canonical(actual), "TRACE",
               "claimed actors, proposals or successors differ from the host execution")
        return actual
