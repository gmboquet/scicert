"""Pinned, replayable development edits. Host review selects a child, never a proof.

Only a pure editor sees the supplied development material. No input search,
campaign permissions or target execution are implied by an adopted transition.
The host keeps the acknowledged history digest outside the submitted history.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass, replace

from ...campaign.editor_lineage import Selection
from ...core.codec import raw_digest
from .ast import LanguageError
from .compiler import MAX_WIRE_BYTES, _limits, _unchanged_implementation, canonical, digest
from .edits import EditPolicy, Program, Proposal, _site, demand, pin, propose


@dataclass(frozen=True)
class EditBudget:
    """Cumulative envelope for one lineage. Each dispatch also obeys EditPolicy.limits."""

    max_attempts: int = 32
    max_steps: int = 1_000_000
    max_material_bytes: int = MAX_WIRE_BYTES

    def __post_init__(self):
        demand(all(type(v) is int and v >= 0 for v in asdict(self).values())
               and 0 < self.max_attempts <= 128 and self.max_steps <= 128_000_128
               and self.max_material_bytes <= MAX_WIRE_BYTES,
               "BUDGET", "bound the lineage's attempt count, attempted steps and material bytes")

    @property
    def manifest(self):
        return {"format": "scicert-edit-budget/1", **asdict(self)}

    @property
    def identity(self):
        return digest(self.manifest)


@dataclass(frozen=True)
class EditCost:
    """Original editor charges only. Review and replay are separate host work."""

    attempts: int = 0
    material_bytes: int = 0
    execution_bytes: int = 0
    attempted_steps: int = 0
    completed_steps: int = 0
    attempted_calls: int = 0
    attempted_events: int = 0

    def plus(self, other):
        return EditCost(**{key: count + getattr(other, key) for key, count in asdict(self).items()})


@dataclass(frozen=True)
class EditAttempt:
    material: bytes
    proposal: Proposal
    costs: EditCost

    @property
    def manifest(self):
        return {"material": raw_digest(self.material), "role": "EXPLORATORY",
                "identity": self.proposal.identity, "proposal": self.proposal.manifest,
                "costs": asdict(self.costs)}


@dataclass(frozen=True)
class EditHistory:
    """A complete ordered slate and optional decision, linked to prior originals."""

    editor: Program
    target: Program
    policy: EditPolicy
    budget: EditBudget
    runtime: str
    generation: int
    previous: EditHistory | None
    previous_identity: str | None
    attempts: tuple[EditAttempt, ...]
    costs: EditCost
    selection: Selection | None = None

    @property
    def child(self):
        if self.selection is None:
            return None
        if self.selection.proposal is None:
            return self.target
        for attempt in self.attempts:
            if attempt.proposal.identity == self.selection.proposal:
                demand(attempt.proposal.status == "PROPOSED" and type(attempt.proposal.candidate) is Program,
                       "SELECTION", "a failed attempt has no child")
                return attempt.proposal.candidate
        demand(False, "SELECTION", "select only a proposal on this slate")

    @property
    def manifest(self):
        after = self.child
        selection = self.selection
        return {
            "format": "scicert-edit-history/1", "generation": self.generation,
            "previous": self.previous_identity, "implementation": self.runtime,
            "editor": self.editor.identity, "editor_program": self.editor.manifest,
            "policy": self.policy.identity, "policy_manifest": self.policy.manifest,
            "budget": self.budget.manifest, "costs": asdict(self.costs),
            "input_roles": {"edit_target": "host", "edit_policy": "host",
                            "memory": "editor-state", "material": "exposed-development"},
            "before": self.target.identity, "before_program": self.target.manifest,
            "attempts": [entry.manifest for entry in self.attempts],
            "selection": asdict(selection) if selection else None,
            "selected": selection.proposal if selection else None,
            "status": "PENDING" if not selection else "ADOPTED" if selection.proposal else "REJECTED",
            "after": after.identity if after else None, "after_program": after.manifest if after else None,
            "authority": {"observation_opened": False, "execution_authorized": False,
                          "scientific_qualification": False, "verified_compilation": False,
                          "rsi_eligibility": False, "promotion_authorized": False,
                          "editor_improvement_established": False},
        }

    @property
    def identity(self):
        return digest(self.manifest)

    def adopt(self, index, *, expected, review):
        """Bind one independently reviewed proposal, or explicitly decline all with None."""
        demand(self.selection is None, "SELECTION", "a closed generation cannot be revised")
        replay(self, expected=expected)
        return replace(self, selection=_choice(self, index, review))


def _choice(slate, index, review):
    chosen = None
    if index is not None:
        demand(type(index) is int and 0 <= index < len(slate.attempts),
               "SELECTION", "use the zero-based position of a reviewed alternative")
        entry = slate.attempts[index].proposal
        demand(entry.status == "PROPOSED" and entry.candidate is not None,
               "SELECTION", "a failed attempt cannot be retained")
        chosen = entry.identity
    return Selection(slate.policy.identity, slate.policy.judge, slate.identity,
                     "RETAIN" if chosen else "REJECT", chosen, pin(review))


def _produce(editor, target, policy, materials, budget, previous):
    demand(type(editor) is Program and editor.role == "editor" and type(target) is Program
           and type(policy) is EditPolicy and type(budget) is EditBudget and budget.identity == policy.budget,
           "POLICY", "supply the original editor, target and policy with its frozen budget")
    demand(target.role != "editor" or editor == target, "TARGET", "self edits must use the active editor")
    generation, parent, costs = 0, None, EditCost()
    if previous is not None:
        demand(previous.selection is not None and target == previous.child and policy == previous.policy
               and editor == (previous.child if previous.target.role == "editor" else previous.editor),
               "PARENT", "continue from the closed generation's actual editor, target and policy")
        generation, parent, costs = previous.generation + 1, previous.identity, previous.costs

    # Reject an inadmissible batch before invoking even its first editor.
    demand(type(materials) in (tuple, list) and 0 < len(materials) <= budget.max_attempts - costs.attempts
           and all(type(raw) is bytes for raw in materials)
           and sum(map(len, materials)) <= budget.max_material_bytes - costs.material_bytes,
           "BUDGET", "supply a bounded nonempty slate within the remaining slots and material bytes")
    materials = tuple(materials)
    _limits(policy.limits)
    editor.checked()
    root, _ = target.checked()
    for site in policy.sites:
        _site(root, site)
    runtime = digest(_unchanged_implementation())
    attempts = []
    for index, material in enumerate(materials):
        request = digest({
            "format": "scicert-history-request/1", "generation": generation, "parent": parent,
            "previous_attempt": attempts[-1].proposal.identity if attempts else None,
            "slot": index, "editor": editor.identity, "target": target.identity,
            "policy": policy.identity, "implementation": runtime, "material": raw_digest(material),
            "role": "EXPLORATORY", "spent": asdict(costs),
        })
        meter = {}
        # A failing tick is observed at max_steps + 1. Do not silently shrink
        # the frozen limits or discard a later refused alternative.
        if costs.attempted_steps + policy.limits.max_steps + 1 > budget.max_steps:
            entry = Proposal(request, editor.identity, target.identity, policy.identity,
                             None, None, None, "EDIT_BUDGET")
        else:
            entry = propose(request, editor, target, policy, material, _meter=meter)
        cost = EditCost(1, len(material), len(entry.execution or b""),
                        meter.get("attempted_steps", 0), meter.get("completed_steps", 0),
                        meter.get("attempted_calls", 0), meter.get("attempted_events", 0))
        costs = costs.plus(cost)
        attempts.append(EditAttempt(material, entry, cost))
    return EditHistory(editor, target, policy, budget, runtime, generation, previous, parent,
                       tuple(attempts), costs)


def propose_history(editor, target, policy, materials, *, budget, previous=None, expected_previous=None):
    """Run one ordered batch of original feedback bytes, preserving every admitted slot."""
    if previous is not None:
        replay(previous, expected=expected_previous)
    else:
        demand(expected_previous is None, "PARENT", "the pinned earlier history is missing")
    return _produce(editor, target, policy, materials, budget, previous)


def _apply_selection(slate, choice):
    index = next((i for i, a in enumerate(slate.attempts)
                  if a.proposal.identity == choice.proposal), None)
    return replace(slate, selection=_choice(slate, index, choice.review))


def replay(history, *, expected):
    """Reconstruct every proposal and cost before exposing a pinned comparison.

    A host-supplied review digest binds the choice. Replay cannot establish a
    reviewer's qualifications, new scientific support or independent custody.
    """
    pin(expected)
    chain = []
    current = history
    while current is not None:
        demand(type(current) is EditHistory and len(chain) < 128 and type(current.attempts) is tuple
               and 0 < len(current.attempts) <= 128
               and all(type(a) is EditAttempt and type(a.material) is bytes
                       and type(a.proposal) is Proposal and type(a.costs) is EditCost for a in current.attempts)
               and (current.selection is None or type(current.selection) is Selection),
               "HISTORY", "supply a bounded chain of complete development originals")
        demand(expected == current.identity, "HISTORY", "edited or stale history relative to the selected digest")
        chain.append(current)
        current, expected = current.previous, current.previous_identity
    demand(chain and expected is None, "PARENT", "the pinned predecessor is missing")

    prior = None
    for submitted in reversed(chain):
        fresh = _produce(submitted.editor, submitted.target, submitted.policy,
                         tuple(a.material for a in submitted.attempts), submitted.budget, prior)
        if choice := submitted.selection:
            fresh = _apply_selection(fresh, choice)
        demand(fresh.identity == submitted.identity and fresh.attempts == submitted.attempts,
               "REPLAY", "original material, execution, accounting, selection or ancestry did not reproduce")
        prior = fresh
    return {**prior.manifest, "identity": prior.identity}


def _originals(history):
    for program in (history.editor, history.target):
        yield program.source
        yield program.memory
        yield from program.dependencies
    for attempt in history.attempts:
        yield attempt.material
        if attempt.proposal.execution is not None:
            yield attempt.proposal.execution
        if attempt.proposal.candidate is not None:
            yield attempt.proposal.candidate.source


def _records(store):
    from ...campaign.revision_history import RevisionHistory

    demand(type(store) is RevisionHistory, "ARCHIVE", "select a host-owned revision history")
    rows = [event["body"] for event in store.events() if event["kind"] == "edit-history"]
    demand(len(rows) <= 256 and all(type(row) is dict and row.get("format") == "scicert-edit-history/1"
                                    for row in rows), "ARCHIVE", "invalid edit history records")
    return rows


def _follows(last, row):
    if last is not None and last["status"] == "PENDING":
        demand(type(row["selection"]) is dict and row["selection"]["slate"] == last["identity"],
               "ARCHIVE", "close exactly the archived pending slate before continuing")
    else:
        demand(row["previous"] == (last["identity"] if last else None),
               "ARCHIVE", "append only to the current history digest")


def archive(history, *, store, expected):
    """Append a slate or decision and all originals atomically to a host RevisionHistory.

    Use one lineage per store. Retain both the returned journal head and the
    independently selected edit digest outside it. No file names come from source.
    """
    rows = _records(store)
    row = replay(history, expected=expected)
    _follows(rows[-1] if rows else None, row)
    return store.append("edit-history", row, *_originals(history))


def restore(store, *, expected):
    """Replay an acknowledged journal, including every refused alternative."""
    rows = _records(store)
    demand(rows and rows[-1].get("identity") == pin(expected),
           "ARCHIVE", "select the latest acknowledged edit digest")

    def program(manifest):
        return Program(manifest["role"], store.original(pin(manifest["code"])),
                       tuple(store.original(pin(key)) for key in manifest["library"]),
                       store.original(pin(manifest["memory"])))

    prior = last = None
    try:
        for row in rows:
            _follows(last, row)
            if prior is not None and prior.selection is None:
                fresh = prior
            else:
                params = dict(row["policy_manifest"])
                del params["format"]
                params["sites"] = tuple(params["sites"])
                params["limits"] = _limits(params["limits"])
                budget = dict(row["budget"])
                del budget["format"]
                materials = tuple(store.original(pin(item["material"])) for item in row["attempts"])
                fresh = _produce(program(row["editor_program"]), program(row["before_program"]),
                                 EditPolicy(**params), materials, EditBudget(**budget), prior)
            if row["selection"] is not None:
                fresh = _apply_selection(fresh, Selection(**row["selection"]))
            demand(canonical(row) == canonical({**fresh.manifest, "identity": fresh.identity}),
                   "REPLAY", "journal entry differs from the reconstructed transition")
            for raw in _originals(fresh):
                demand(store.original(raw_digest(raw)) == raw,
                       "REPLAY", "journal original differs from the reconstructed edit")
            prior, last = fresh, row
    except LanguageError:
        raise
    except (KeyError, TypeError, ValueError) as error:
        raise LanguageError("EDIT_ARCHIVE", "invalid archived edit fields") from error
    return prior
