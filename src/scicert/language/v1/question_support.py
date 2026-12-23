"""Project immutable witness records onto the currently defensible propositions."""
from __future__ import annotations

from collections import defaultdict, deque
from contextlib import ExitStack
from graphlib import CycleError, TopologicalSorter

from .ast import LanguageError
from .compiler import decode_json
from .question_identity import _pin


def need(condition, code, message):
    if not condition:
        raise LanguageError("QUESTION_" + code, message)


def reason_text(reason):
    need(type(reason) is str and 0 < len(reason.strip()) <= 1024, "RETRACTION", "give a reason")
    return reason


REPAIR = {
    "WITHDRAWN": "Obtain a replacement original or authorization and recheck this route.",
    "RESTRICTED": "Use an admitted scope or obtain a fresh permission and review.",
    "CONFLICT": "Resolve the incompatible originals under the same assumptions or distinguish their scopes.",
    "CONTRADICT": "Address the counterexample before relying on this premise.",
    "OPEN": "Supply an independently checked witness for this premise.",
}


def _order(edges):
    try:
        return tuple(TopologicalSorter(edges).static_order())
    except CycleError as exc:
        path = " -> ".join(exc.args[1][:10])
        raise LanguageError("QUESTION_SUPPORT_CYCLE", "circular support through " + path) from None


class SupportReview:
    """One point-in-time union of evaluator books. It grants no access to originals."""

    def __init__(self, *books):
        from .question_findings import Findings

        need(books and all(type(b) is Findings for b in books), "HISTORY", "supply evaluator histories")
        self._raw, self._links, self._withdrawn = {}, {}, {}
        self._limits = {}
        with ExitStack() as stack:
            for book in sorted(set(books), key=id):
                stack.enter_context(book._lock)
            for book in books:
                self._raw.update(book._records)
                for output, link in book._links.items():
                    need(self._links.setdefault(output, link) == link, "LINEAGE", "incompatible origin histories")
                for pin, reason in book._withdrawals.items():
                    self._withdrawn.setdefault(pin, reason)
                for pin, terms in book._limits.items():
                    self._limits.setdefault(pin, set()).update(terms)
        self._rows = {k: decode_json(raw) for k, raw in self._raw.items()}
        self._claims = defaultdict(list)
        for key, row in self._rows.items():
            self._claims[row["claim_id"]].append(key)
        self._edges = self._graph()
        self._order = _order(self._edges)
        self._causes, self._states, self._conflicts = {}, {}, {}
        self._project()

    def _graph(self):
        need(not self._links.keys() & (self._rows.keys() | self._claims.keys()),
             "LINEAGE", "a finding or proposition cannot be rebound as an alias or cache")
        edges = {key: set(ids) for key, ids in self._claims.items()}
        for key, row in self._rows.items():
            # An explicit reference to an earlier witness for the same
            # proposition is acyclic. A reference to the proposition itself
            # would let the new witness discharge its own precondition.
            parents = set(row["direct_basis"]) | set(row["dependencies"])
            for parent in tuple(parents):
                if parent in self._rows:
                    owner = self._rows[parent]["claim_id"]
                    if owner != row["claim_id"] or parent not in row["dependencies"]:
                        parents.add(owner)
            edges[key] = parents
        for key, (_, parents) in self._links.items():
            edges[key] = set(parents)
            # A cached copy of a witness must survive the proposition's
            # contradiction check as well as its own withdrawal check.
            edges[key].update(self._rows[p]["claim_id"] for p in parents if p in self._rows)
        return edges

    def _project(self):
        # Restrictions on a raw original travel to its first use. Once
        # applied, a blocked route cannot be revived by changing scope.
        permissions = defaultdict(set)
        domains = defaultdict(set)
        for key in self._order:
            causes = {}
            if key in self._withdrawn:
                causes["WITHDRAWN", key] = self._withdrawn[key]
            if key in self._limits:
                permissions[key].add(key)
            if key in self._claims:
                domains[key].add(self._rows[self._claims[key][0]]["claim"]["scope"])
                self._resolve(key, causes, permissions[key])
                continue
            for parent in self._edges.get(key, ()):
                causes.update(self._causes[parent])
                permissions[key].update(permissions[parent])
                domains[key].update(domains[parent])
                if parent in self._rows and self._states[parent] != "SUPPORT" and not self._causes[parent]:
                    causes[self._states[parent], parent] = "Required witness does not support its proposition."
            if key in self._rows:
                row = self._rows[key]
                claim = row["claim_id"]
                if claim in self._withdrawn:
                    causes["WITHDRAWN", claim] = self._withdrawn[claim]
                self._restrict(causes, permissions[key] | {claim}, row["claim"]["scope"])
                for other in domains[key] - {row["claim"]["scope"]}:
                    causes["RESTRICTED", claim] = "An input finding applies only to " + other
                domains[key].add(row["claim"]["scope"])
                self._states[key] = row["edge"] if not causes else self._blocked(causes)
            self._causes[key] = causes
        self._permissions, self._domains = permissions, domains

    def require_usable(self, pins, scope):
        """Refuse an inadmissible premise before asking a reader to disclose a value."""
        for pin in pins:
            blockers = dict(self._causes.get(pin, {}))
            self._restrict(blockers, set(self._permissions.get(pin, ())) | {pin}, scope)
            need(pin not in self._withdrawn and not any(k == "WITHDRAWN" for k, _ in blockers),
                 "RETRACTED", "measurement lineage was withdrawn")
            need(not blockers and not set(self._domains.get(pin, ())) - {scope},
                 "PREMISE", "measurement premise outside scope or unresolved")
            if pin in self._rows:
                need(self.read(pin)["current_edge"] == "SUPPORT", "PREMISE", "unusable witness")

    def origins(self, pins):
        seen, pending = set(), list(pins)
        while pending:
            pin = pending.pop()
            if pin not in seen:
                seen.add(pin)
                if pin in self._links:
                    pending.extend(self._links[pin][1])
        return seen

    def _restrict(self, causes, premises, scope):
        for pin in premises:
            for allowed, reason in sorted(self._limits.get(pin, ())):
                if scope not in allowed:
                    causes["RESTRICTED", pin] = reason

    @staticmethod
    def _blocked(causes):
        codes = {code for code, _ in causes}
        if "WITHDRAWN" in codes:
            return "RETRACTED"
        if "RESTRICTED" in codes:
            return "RESTRICTED"
        return "BLOCKED"

    def _resolve(self, claim, causes, permissions):
        routes = self._claims[claim]
        scope = self._rows[routes[0]]["claim"]["scope"]
        self._restrict(causes, permissions, scope)
        live = {k for k in routes if self._states[k] in ("SUPPORT", "CONTRADICT")}
        signs = {self._states[k] for k in live}
        if len(signs) == 2:
            status = "CONFLICT"
            self._conflicts[claim] = sorted(live)
            causes["CONFLICT", claim] = "Live witnesses give opposite answers to the same proposition."
        elif "SUPPORT" in signs:
            status = "SUPPORT"
        elif "CONTRADICT" in signs:
            status = "CONTRADICT"
            causes["CONTRADICT", claim] = "A live counterexample contradicts the required proposition."
        else:
            for key in routes:
                causes.update(self._causes[key])
            if any(self._states[k] == "OPEN" for k in routes):
                status = "OPEN"
                causes["OPEN", claim] = "No current route establishes this proposition."
            else:
                status = self._blocked(causes)
        self._states[claim] = status
        self._causes[claim] = causes

    def _path(self, start, end):
        """Shortest dependency chain, with stable ties and source condition names."""
        queue, prior = deque([start]), {start: None}
        while queue:
            key = queue.popleft()
            if key == end:
                break
            parents = set(self._edges.get(key, ()))
            if key in self._rows and self._rows[key]["claim_id"] == end:
                parents.add(end)
            for parent in sorted(parents):
                if parent not in prior:
                    prior[parent] = key
                    queue.append(parent)
        need(end in prior, "LINEAGE", "issue has no dependency path")
        path, key = [], end
        while key is not None:
            if key in self._rows:
                kind = "finding"
            elif key in self._claims:
                kind = "claim"
            else:
                kind = self._links[key][0] if key in self._links else "original"
            entry = {"pin": key, "kind": kind}
            if prior[key] in self._rows:
                for name, pin in self._rows[prior[key]]["conditions"].items():
                    if key == pin:
                        entry.update(kind="condition", name=name)
            path.append(entry)
            key = prior[key]
        return path[::-1]

    def _issues(self, start, causes):
        issues = []
        for (code, pin), reason in sorted(causes.items()):
            issue = {"code": code, "premise": pin, "reason": reason, "repair": REPAIR[code],
                     "path": self._path(start, pin)}
            if code == "CONFLICT":
                issue["witnesses"] = [{"finding": key, "edge": self._rows[key]["edge"],
                                       "original": self._rows[key]["original"]}
                                      for key in self._conflicts[pin]]
            issues.append(issue)
        return issues

    def read(self, key):
        need(key in self._rows, "FINDING", "unknown finding")
        item = decode_json(self._raw[key])
        claim = item["claim_id"]
        state, causes = self._states[key], self._causes[key]
        if state in ("SUPPORT", "CONTRADICT") and claim in self._conflicts:
            state, causes = "CONFLICT", self._causes[claim]
        return {**item, "id": key, "current_edge": state,
                "withdrawn": {pin: reason for (code, pin), reason in causes.items() if code == "WITHDRAWN"},
                "issues": self._issues(key, causes)}

    def claim(self, pin):
        """Keep failed routes visible even when another witness still works."""
        need(pin in self._claims, "FINDING", "unknown proposition")
        routes = [self.read(k) for k in sorted(self._claims[pin])]
        return {"claim_id": pin, "claim": routes[0]["claim"], "status": self._states[pin],
                "support": [r["id"] for r in routes if r["current_edge"] == "SUPPORT"],
                "routes": [{"finding": r["id"], "original": r["original"], "edge": r["edge"],
                            "current_edge": r["current_edge"], "issues": r["issues"],
                            "dependencies": r["dependencies"]} for r in routes]}

    def contains_claim(self, pin):
        return _pin(pin) in self._claims

    def has_original(self, pin):
        return any(pin == row["original"] or pin in row["ancestry"] or pin in row["exposure"]
                   for row in self._rows.values())

    def extends(self, earlier):
        """A later comparison must retain failures, provenance and restrictions."""
        return (type(earlier) is SupportReview and earlier._raw.keys() <= self._raw.keys()
                and earlier._links.items() <= self._links.items()
                and earlier._withdrawn.keys() <= self._withdrawn.keys()
                and all(terms <= self._limits.get(pin, set()) for pin, terms in earlier._limits.items()))

    def withdrawn_by(self, pin):
        return [k for k in self._rows if ("WITHDRAWN", pin) in self._causes[k]]

    def affected(self, pin):
        _pin(pin)
        return [self.claim(c) for c in sorted(self._claims)
                if any(any(p == pin for _, p in self._causes[k]) for k in self._claims[c])
                or any(p == pin for _, p in self._causes[c])]
