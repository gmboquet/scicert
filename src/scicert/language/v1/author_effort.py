"""Author study instrumentation. Only the independent host owns a Meter and its sink."""
from __future__ import annotations

from contextlib import contextmanager
from contextvars import ContextVar
from time import monotonic_ns

from scicert.campaign.resources import UNITS
from .author_inventory import IGNORE, PIN, account, require, tokenizer_identity
from .compiler import canonical, decode_json, digest
from .modules import source_digest

METHODS = ("baseline", "scicert")
FAMILIES = ("scheduling", "archive", "GC040", "GC075")
ROLES = ("person", "agent", "assisted")
ACTIVE = ("reading", "diagnosis", "correction", "authoring", "evidence", "review")
PHASES = (*ACTIVE, "tutorial", "waiting", "interruption", "compute")
BLOCKERS = {"unauthorized", "hidden_glue", "manual_evidence", "stale", "misunderstanding",
            "wrong_constraints", "hardcoded", "intervention", "unjustified_rebuild", "omission"}
MEASURING = ContextVar("scicert_author_measurement", default=None)
PINS = ("task", "brief", "parent", "observations", "constraints", "obligations", "match",
        "budget", "permissions", "review", "order", "stop", "exposure", "analysis", "denominators")
ARM_PINS = ("revision", "libraries", "tools", "participant", "variant", "resource_plan")


def pinned(value):
    return type(value) is str and PIN.fullmatch(value) is not None


def freeze(pair):
    """An independent operator adopts the returned identity before the brief."""
    p = decode_json(canonical(pair))
    require(set(p) == set(PINS) | {"id", "family", "role", "stage", "variant", "rates",
                                  "lexers", "arms", "format"}
            and p["format"] == "author-pair/1" and pinned(p["id"])
            and p["family"] in FAMILIES and p["role"] in ROLES
            and p["stage"] in ("study", "change") and p["variant"] in ("known", "unseen")
            and all(pinned(p[k]) for k in PINS) and p["lexers"] == tokenizer_identity(),
            "pair missing its design or tokenizer")
    require(set(p["rates"]) == set(UNITS)
            and all(type(n) is int and n >= 0 for n in p["rates"].values())
            and all(p["rates"][u] > 0 for u in ("input_tokens", "generated_tokens", "tool_calls")),
            "freeze all resource rates in one integer currency unit")
    require(set(p["arms"]) == set(METHODS), "paired comparator required")
    for arm in p["arms"].values():
        require(set(arm) == set(ARM_PINS) | {"excluded"} and all(pinned(arm[k]) for k in ARM_PINS),
                "incomplete author arm")
        for name, entry in arm["excluded"].items():
            require(name and type(entry) is list and len(entry) == 2 and entry[0] in IGNORE
                    and pinned(entry[1]), "invalid pre-existing file")
    return digest(p)


class Meter:
    """Feed from the host's editor, workspace observer and dispatch broker.

    A sink receives canonical events synchronously, in order, in a private
    namespace bound to one arm. It must retain the first event per ordinal.
    Each arm has a dedicated ResourceLedger. Charges include all retries.
    """

    def __init__(self, pair, adopted, method, *, ledger, sink, clock=monotonic_ns):
        self.p = decode_json(canonical(pair))
        require(method in METHODS and freeze(self.p) == adopted, "unadopted comparator")
        self.arm = self.p["arms"][method]
        require(ledger.plan.identity == self.arm["resource_plan"], "wrong resource allocation")
        self.method, self.adopted = method, adopted
        self.excluded = {k: tuple(v) for k, v in self.arm["excluded"].items()}
        self.ledger, self.sink, self.clock = ledger, sink, clock
        self.totals = dict.fromkeys(PHASES, 0)
        self.latest, self.edits, self.counts = {}, {}, {}
        self.records, self.blocks, self.gaps = set(), set(), set()
        self.phase, self.head, self.number = "reading", adopted, 0
        self.start = self.last = clock()
        self.event("brief", {"id": self.p["brief"]})

    def event(self, kind, payload):
        now = self.clock()
        require(self.phase is not None and type(now) is int and now >= self.last,
                "closed or nonmonotonic attempt")
        row = {"pair": self.adopted, "method": self.method, "sequence": self.number,
               "previous": self.head, "elapsed_ns": now - self.start, "phase": self.phase,
               "kind": kind, "body": payload}
        self.sink(canonical(row))
        self.head = digest(row)
        self.number += 1
        self.totals[self.phase] += now - self.last
        self.last = now
        self.counts[kind] = self.counts.get(kind, 0) + 1

    def switch(self, phase):
        require(phase in PHASES, "unregistered activity")
        self.event("switch", {"to": phase})
        self.phase = phase

    def notice(self, kind, receipt):
        require(kind in BLOCKERS | {"retry", "diagnostic", "impact", "proposal", "failed_call",
                                    "missing_capture", "evidence", "withdrawal"} and pinned(receipt),
                "retain only the private receipt identity")
        self.event(kind, {"receipt": receipt})
        if kind in BLOCKERS:
            self.blocks.add(kind)
        if kind == "missing_capture":
            self.gaps.add(kind)

    def attempt(self, channel, key, record):
        require(channel in {"capture", "agent"} and pinned(key) and pinned(record),
                "unbound tool attempt")
        if (channel, key) in self.records:
            self.notice("retry", record)
        self.records.add((channel, key))
        self.event(channel, {"key": key, "receipt": record})

    def observe(self, name, raw, language, role, *, embedded=()):
        """Save, import, executable input or removal. Deletion retains the last charged bytes."""
        prior = self.latest.get(name)
        if raw is None:
            require(prior is not None, "undeclared removal")
            self.event("remove", {"name": name, "digest": prior["digest"]})
            self.edits[name] = self.edits.get(name, 0) + 1
            return
        row = account(name, raw, language, role, excluded=self.excluded, embedded=embedded)
        if role in {"compiler", "plugin", "verifier"} and not row["omitted"]:
            self.blocks.add("tool_change")
        if self.method == "scicert" and set(row["languages"]) - {"scicert"}:
            self.blocks.add("auxiliary")
        if not row["complete"]:
            self.gaps.add("incomplete_inventory")
        if prior is not None and prior["role"] != role:
            self.gaps.add("role_changed")
        if prior == row:
            return
        self.event("source", row)
        self.edits[name] = self.edits.get(name, 0) + int(prior is not None or name in self.excluded)
        # Reverting an edited generated file must not erase its last charge.
        if not row["omitted"] or prior is None:
            self.latest[name] = row

    @contextmanager
    def observing(self):
        require(MEASURING.get() is None, "nested measurement")
        token = MEASURING.set(self)
        try:
            yield
        finally:
            MEASURING.reset(token)

    def bind(self, originals):
        for raw in originals:
            identity = source_digest(raw)
            self.event("input", {"digest": identity})
            if all(x["digest"] != identity for x in self.latest.values()):
                self.gaps.add("unobserved_source")

    def finish(self, outcome, *, inventory, submission):
        require(outcome in {"submitted", "failed", "withdrawn", "interrupted", "exhausted"}
                and pinned(submission) and pinned(inventory), "missing closure identities")
        if inventory != digest(self.latest):
            self.gaps.add("unreconciled_inventory")
        self.event("end", {"outcome": outcome, "submission": submission, "inventory": inventory})
        self.phase = None
        usage = self.ledger.snapshot(include_unused=True)
        if not usage["complete"] or usage["plan"] != self.arm["resource_plan"]:
            self.gaps.add("resources")
        if usage["overrun"]:
            self.blocks.add("overrun")
        spent = {k: sum(s["spent"][k] for s in usage["slots"]) for k in UNITS}
        if self.p["role"] != "person" and not (spent["input_tokens"] + spent["generated_tokens"]):
            self.gaps.add("unmetered_inference")
        if self.p["lexers"] != tokenizer_identity():
            self.blocks.add("tool_change")
        rows = list(self.latest.values())
        code = {k: sum(r[k] for r in rows) for k in ("tokens", "lines", "logical_lines", "bytes")}
        if not code["tokens"]:
            self.gaps.add("empty_inventory")
        result = {"format": "author-attempt/1", "pair": self.adopted, "method": self.method,
                  "head": self.head, "n": self.number, "events": self.counts,
                  "outcome": outcome, "submission": submission, "inventory": inventory,
                  "sources": rows, "edits": self.edits, "code": code,
                  "wall_ns": self.last - self.start, "times_ns": self.totals,
                  "active_ns": sum(self.totals[k] for k in ACTIVE), "spent": spent,
                  "cost": sum(spent[k] * self.p["rates"][k] for k in UNITS),
                  "ledger": digest(usage), "blocks": sorted(self.blocks), "gaps": sorted(self.gaps)}
        self.sink(canonical(result))
        return decode_json(canonical(result))
