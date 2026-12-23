"""Host-side evidence history. A finding is scoped to one checked proposition."""
from __future__ import annotations

from dataclasses import dataclass
from threading import RLock

from .compiler import canonical, digest
from .question_identity import _pin
from .question_support import SupportReview, need, reason_text


@dataclass(frozen=True)
class Original:
    """One node of the evaluator's independently selected inventory, never a candidate field."""

    content: str
    producer: str
    kind: str
    parents: tuple[str, ...] = ()

    def __post_init__(self):
        _pin(self.content)
        _pin(self.producer)
        need(type(self.kind) is str and self.kind and type(self.parents) is tuple,
             "ORIGIN", "missing original role or ancestry")
        for parent in self.parents:
            _pin(parent)


class Findings:
    """One evaluator's append-only book. Only private route implementations add findings."""

    def __init__(self):
        self._records = {}
        self._withdrawals = {}
        self._access = {}
        self._limits, self._links = {}, {}
        self._view = None
        self._lock = RLock()

    def review(self):
        """Return a snapshot. Take a new one before relying on an old finding."""
        with self._lock:
            if self._view is None:
                self._view = SupportReview(self)
            return self._view

    def lineage(self, output, *, kind, parents):
        """Register actual provenance before admitting a cache, alias or derived witness."""
        _pin(output)
        parents = tuple(sorted({_pin(p) for p in parents}))
        need(kind in {"cache", "alias", "derived"} and parents and (kind != "alias" or len(parents) == 1),
             "LINEAGE", "specify the original inputs of this witness")
        with self._lock:
            if output in self._links:
                need(self._links[output] == (kind, parents), "LINEAGE", "this origin is already bound")
                return
            need(len(self._links) < 16384, "HISTORY_LIMIT", "witness history limit reached")
            self._links[output] = kind, parents
            try:
                self._view = SupportReview(self)
            except BaseException:
                del self._links[output]
                raise

    def _reserve(self, attempt, ancestry, limit, scope, premises, seen):
        # Do this before the trusted reader sees the pin, including failed reads.
        with self._lock:
            view = self.review()
            view.require_usable(ancestry | premises, scope)
            ancestry = view.origins(ancestry)
            need(ancestry.isdisjoint(view.origins(seen)), "EXPOSED", "previously disclosed original")
            need(len(self._access) < 4096, "HISTORY_LIMIT", "observation history limit reached")
            need(all(ancestry.isdisjoint(view.origins(previous)) for previous in self._access),
                 "EXPOSED", "observation or ancestor already exposed")
            need(sum(value == attempt for value in self._access.values()) < limit,
                 "OBSERVATIONS", "no observation budget remains")
            self._access[tuple(sorted(ancestry))] = attempt

    def _record(self, *, claim, edge, route, premises, depends, detail, establishes, leaves_open,
                attempt, original, source, authority, ancestry, exposure):
        with self._lock:
            need(len(self._records) < 4096, "HISTORY_LIMIT", "finding history limit reached")
            dependencies = sorted(set(depends))
            roots = set(premises)
            ancestors = set(ancestry)
            evaluated = route in {"artifact", "witness", "counterexample", "finite_deduction", "bound",
                                  "necessary_exclusion"}
            conditions = {name: digest({"format": "scicert-question-condition/1",
                                        "comparison": claim["comparison"], "source": source,
                                        "question": claim["question"], "name": name})
                          for name in (*claim["assumptions"], *claim["constraints"]) if evaluated}
            roots.update(conditions.values())
            evidence = attempt.evidence(original=original, source=source, authority=authority)
            roots.update((evidence, original, source, authority, *ancestors))
            direct = sorted(roots)
            for ref in dependencies:
                parent = self.read(ref)
                need(parent["current_edge"] == "SUPPORT", "PREMISE", "premise lacks current support")
                need(parent["claim"]["comparison"] == claim["comparison"], "COMPARISON",
                     "premise belongs to another comparison")
                need(parent["claim"]["scope"] == claim["scope"], "SCOPE",
                     "a change of scope requires a separate warranted implication")
                roots.update(parent["basis"])
                roots.add(ref)
                ancestors.update(parent["ancestry"])
            roots.add(digest(claim))
            need(not roots & self._withdrawals.keys(), "RETRACTED", "a premise has been withdrawn")
            row = {
                "format": "scicert-question-finding/1", "claim": claim, "claim_id": digest(claim),
                "route": route, "edge": edge, "attempt": attempt.identity,
                "candidate": attempt.candidate, "procedure": attempt.procedure,
                "evidence": evidence,
                "original": original, "source": source, "authority": authority,
                "dependencies": dependencies, "direct_basis": direct, "basis": sorted(roots),
                "conditions": conditions,
                "ancestry": sorted(ancestors), "exposure": sorted(exposure),
                "detail": detail, "establishes": establishes, "leaves_open": leaves_open,
                "independent_confirmation": False, "improvement_established": False,
            }
            key = digest(row)
            if key in self._records:
                return self.read(key)
            self._records[key] = canonical(row)
            try:
                view = SupportReview(self)
                current = view.read(key)
                need(current["current_edge"] in {"SUPPORT", "OPEN", "CONTRADICT", "CONFLICT"},
                     "PREMISE", "an original is withdrawn, out of scope or lacks support")
            except BaseException:
                del self._records[key]
                raise
            self._view = view
            return current

    def read(self, key):
        return self.review().read(key)

    def claim(self, pin):
        return self.review().claim(pin)

    def withdraw(self, pin, reason):
        """Retain original edges and exposures. Withdrawal cannot restore access."""
        _pin(pin)
        with self._lock:
            self._withdrawals.setdefault(pin, reason_text(reason))
            self._view = None
            return self.review().withdrawn_by(pin)

    def restrict(self, pin, *, scopes, reason):
        """Successive permissions intersect. No implicit subtyping of scope names."""
        _pin(pin)
        need(type(scopes) in (list, tuple, set, frozenset) and scopes
             and all(type(s) is str and 0 < len(s.strip()) <= 1024 for s in scopes),
             "SCOPE", "give the exact remaining scopes or withdraw the premise")
        with self._lock:
            terms = (tuple(sorted(set(scopes))), reason_text(reason))
            self._limits.setdefault(pin, set()).add(terms)
            self._view = None
            return self.review().affected(pin)

    def sync_custody(self, journal):
        """Import all revoked pins, even for evidence arriving after this call."""
        from ...campaign.input_custody import CustodyJournal

        need(type(journal) is CustodyJournal, "CUSTODY", "select the evaluator's custody history")
        head, _, pins = journal.snapshot()
        with self._lock:
            for pin in sorted(pins):
                self._withdrawals.setdefault(pin, "Revoked in custody history " + head)
            self._view = None
            return head

    def shared_ancestry(self, first, second):
        a, b = self.read(first), self.read(second)
        return sorted(set(a["ancestry"]) & set(b["ancestry"]))
