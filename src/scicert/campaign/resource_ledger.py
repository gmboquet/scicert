"""Durable resource reservations. SQL serializes admission before any external call."""
from __future__ import annotations

from dataclasses import asdict
from threading import RLock

from ..core.codec import decode, digest
from ..core.errors import require
from .database import Database, append_event
from .resources import Dispatch, Plan, Slot, Usage, ZERO, address

OUTCOMES = frozenset({"SUCCESS", "FAILED", "TIMED_OUT", "DROPPED", "REJECTED", "NO_OP",
                      "CANCELLED", "EXHAUSTED", "INVALID"})
TERMINAL = OUTCOMES | {"UNUSED"}


class _View:
    """Derived totals only. Recovery always starts from the durable event chain."""

    def __init__(self, plan):
        self.plan = plan
        self.sequence = 0
        self.head = None
        self.held, self.spent = {}, {}
        self.attempts, self.operations = {}, {}
        self.assigned = {}
        self.opened, self.settled = {}, {}
        self.closed, self.denied, self.binding = {}, {}, {}
        self.exposed = set()
        self.invalid = False

    def admission(self, request):
        cell = request.slot
        accounts = self.plan.accounts(cell)
        require(not self.invalid, "RESOURCE_OVERRUN")
        require(cell not in self.closed and cell not in self.denied, "RESOURCE_SLOT_CLOSED")
        require(self.attempts.get(cell, request.attempt) == request.attempt, "RESOURCE_SLOT_USED")
        require(self.assigned.get(request.attempt, cell) == cell, "RESOURCE_ATTEMPT_REUSED")
        require(request.operation not in self.operations, "RESOURCE_DUPLICATE_DISPATCH")
        ceiling = request.ceiling(self.plan)
        record = {"request": request.record(), "ceiling": asdict(ceiling)}
        for key, cap in accounts:
            spent = self.spent.get(key, ZERO)
            total = spent.plus(self.held.get(key, ZERO)).plus(ceiling)
            limiting = spent.full(cap) or total.excess(cap)
            if limiting:
                return "denied", {**record, "scope": key[0], "unit": limiting[0]}
        return "reserved", record

    def completion(self, ticket, outcome, usage, output=None):
        require(output is None or address(output), "RESOURCE_OUTPUT")
        require(outcome in OUTCOMES and type(usage) is Usage, "RESOURCE_OUTCOME")
        require(ticket in self.opened, "RESOURCE_NOT_PENDING")
        request, hold = self.opened[ticket]
        if outcome == "DROPPED":
            require(usage == Usage(), "RESOURCE_UNWITNESSED_USAGE")
        charged = usage.charged(hold)
        binding = []
        for key, cap in self.plan.accounts(request.slot):
            total = self.spent.get(key, ZERO).plus(charged)
            binding.extend([key[0], unit] for unit in total.full(cap))
        return {"ticket": ticket, "outcome": outcome, "usage": asdict(usage),
                "charged": asdict(charged), "overrun": charged.excess(hold),
                "binding": binding, **({"output": output} if output is not None else {})}

    def closing(self, cell, outcome):
        self.plan.accounts(cell)
        require(outcome in TERMINAL and cell not in self.closed, "RESOURCE_SLOT_CLOSED")
        require(not any(req.slot == cell for req, _ in self.opened.values()), "RESOURCE_PENDING")
        require((outcome == "UNUSED") == (cell not in self.attempts), "RESOURCE_UNUSED")
        if cell in self.denied:
            require(outcome == "EXHAUSTED", "RESOURCE_EXHAUSTED")
        if outcome == "SUCCESS":
            require(any(row["slot"] == cell and row["outcome"] == "SUCCESS" and not row["overrun"]
                        for row in self.settled.values()), "RESOURCE_NO_SUCCESS")
        return {"slot": asdict(cell), "outcome": outcome}

    def apply(self, kind, payload, key):
        if self.sequence == 0:
            require(kind == "plan" and payload == self.plan.manifest, "RESOURCE_PLAN_CHANGED")
        elif kind in ("reserved", "denied"):
            req = Dispatch.from_record(payload["request"])
            require((kind, payload) == self.admission(req), "RESOURCE_ADMISSION_HISTORY")
            self.attempts[req.slot] = req.attempt
            self.assigned[req.attempt] = req.slot
            self.operations[req.operation] = key
            if kind == "denied":
                self.denied[req.slot] = payload["scope"], payload["unit"]
            else:
                hold = req.ceiling(self.plan)
                self.opened[key] = req, hold
                self.exposed.update(req.evidence)
                for account, _ in self.plan.accounts(req.slot):
                    self.held[account] = self.held.get(account, ZERO).plus(hold)
        elif kind == "settled":
            ticket = payload["ticket"]
            usage = Usage(**payload["usage"])
            require(payload == self.completion(ticket, payload["outcome"], usage, payload.get("output")),
                    "RESOURCE_SETTLEMENT_HISTORY")
            req, hold = self.opened.pop(ticket)
            charge = usage.charged(hold)
            for account, _ in self.plan.accounts(req.slot):
                self.held[account] = self.held[account].minus(hold)
                self.spent[account] = self.spent.get(account, ZERO).plus(charge)
            for scope, unit in payload["binding"]:
                self.binding.setdefault(req.slot, (scope, unit))
            self.settled[ticket] = {**payload, "slot": req.slot, "settlement": key}
            self.invalid |= bool(payload["overrun"])
        elif kind == "closed":
            cell = Slot(**payload["slot"])
            require(payload == self.closing(cell, payload["outcome"]), "RESOURCE_CLOSURE_HISTORY")
            self.closed[cell] = payload["outcome"]
        else:
            require(False, "RESOURCE_EVENT")
        self.sequence += 1
        self.head = key

    def sync(self, con):
        # A second worker may have committed while this view was idle.
        if self.sequence:
            previous = con.execute("SELECT digest FROM audit WHERE seq=?", (self.sequence - 1,)).fetchone()
            require(previous == (self.head,), "RESOURCE_HISTORY_ROLLBACK")
        for seq, prev, kind, raw, key in con.execute(
            "SELECT seq,previous,kind,payload,digest FROM audit WHERE seq>=? ORDER BY seq", (self.sequence,)
        ):
            row = decode(raw)
            require(seq == self.sequence and prev == self.head and key == digest(
                {"seq": seq, "previous": prev, "kind": kind, "payload": row}), "RESOURCE_AUDIT")
            self.apply(kind, row, key)


class ResourceLedger(Database):
    """One dedicated database per adopted plan, shared by all its workers."""

    def __init__(self, path, plan: Plan, *, expected_head=None):
        require(type(plan) is Plan, "RESOURCE_PLAN")
        super().__init__(path)
        self._lock, self._view = RLock(), _View(plan)
        with self.transaction() as con:
            present = con.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='audit'").fetchone()
            if not present:
                require(expected_head is None, "RESOURCE_HISTORY_ROLLBACK")
                append_event(con, "plan", plan.manifest)
            self._view.sync(con)
            require(self._view.sequence > 0, "RESOURCE_PLAN_MISSING")
            require(expected_head is None or self._view.head == expected_head, "RESOURCE_HISTORY_ROLLBACK")

    @property
    def plan(self):
        return self._view.plan

    def require_prefix(self, head):
        """Reject a restarted allocation that lost an acknowledged audit prefix."""
        require(address(head), "RESOURCE_HISTORY_ROLLBACK")
        with self._lock, self.read_transaction() as con:
            self._view.sync(con)
            require(con.execute("SELECT 1 FROM audit WHERE digest=?", (head,)).fetchone() is not None,
                    "RESOURCE_HISTORY_ROLLBACK")

    def preview(self, request):
        """Check a proposed ceiling without authorizing a call or consuming a slot."""
        require(type(request) is Dispatch, "RESOURCE_DISPATCH")
        with self._lock, self.read_transaction() as con:
            self._view.sync(con)
            kind, row = self._view.admission(request)
            return {"admissible": kind == "reserved", "head": self._view.head,
                    "ceiling": row["ceiling"], "scope": row.get("scope"), "unit": row.get("unit")}

    def reserve(self, request):
        require(type(request) is Dispatch, "RESOURCE_DISPATCH")
        with self._lock:
            with self.transaction() as con:
                self._view.sync(con)
                kind, row = self._view.admission(request)
                ticket = append_event(con, kind, row)
            self._view.apply(kind, row, ticket)
        # The exhausted attempt is already recorded when refusal reaches the caller.
        if kind == "denied":
            require(False, "RESOURCE_EXHAUSTED", row["scope"] + " " + row["unit"])
        return ticket

    def settle(self, ticket, *, outcome, usage, output=None):
        require(address(ticket) and type(usage) is Usage, "RESOURCE_SETTLEMENT")
        with self._lock:
            with self.transaction() as con:
                self._view.sync(con)
                old = self._view.settled.get(ticket)
                if old is not None:
                    require(old["outcome"] == outcome and old["usage"] == asdict(usage)
                            and old.get("output") == output, "RESOURCE_CHANGED_COMPLETION")
                    require(not old["overrun"], "RESOURCE_OVERRUN")
                    return old["settlement"]
                row = self._view.completion(ticket, outcome, usage, output)
                key = append_event(con, "settled", row)
            self._view.apply("settled", row, key)
        require(not row["overrun"], "RESOURCE_OVERRUN")
        return key

    def close(self, slot, outcome):
        with self._lock:
            with self.transaction() as con:
                self._view.sync(con)
                row = self._view.closing(slot, outcome)
                key = append_event(con, "closed", row)
            self._view.apply("closed", row, key)
            return key

    def snapshot(self, *, include_unused=False):
        """Rebuild the audit independently. Untouched slots remain available until explicitly closed."""
        with self._lock, self.read_transaction() as con:
            state = _View(self.plan)
            state.sync(con)
            require(state.sequence >= self._view.sequence, "RESOURCE_HISTORY_ROLLBACK")
            self._view.sync(con)
            require(state.head == self._view.head, "RESOURCE_AUDIT")
            cells = self.plan.population() if include_unused else dict.fromkeys([*state.attempts, *state.closed])
            rows = []
            for slot in cells:
                account = ("slot", slot)
                default = "IN_PROGRESS" if slot in state.attempts else "UNSPENT"
                if slot in state.denied:
                    default = "EXHAUSTED"
                first = state.binding.get(slot) or state.denied.get(slot)
                rows.append({"slot": asdict(slot), "attempt": state.attempts.get(slot),
                             "status": state.closed.get(slot, default),
                             "first_limit": list(first) if first else None,
                             "spent": asdict(state.spent.get(account, ZERO)),
                             "reserved": asdict(state.held.get(account, ZERO))})
            return {"format": "scicert-resource-history/1", "plan": self.plan.identity,
                    "head": state.head, "events": state.sequence, "slots": rows,
                    "pending": sorted(state.opened), "exposed": sorted(state.exposed),
                    "overrun": state.invalid, "complete": not state.opened and not state.invalid
                    and len(state.closed) == self._slot_count()}

    def _slot_count(self):
        p = self.plan
        return len(p.arms) * len(p.targets) * len(p.seeds) * p.transitions * p.rounds * p.slots

    def calls(self, slot):
        """Read the original per-tool requests, holds and outcomes for one slot."""
        self.plan.accounts(slot)
        with self._lock, self.read_transaction() as con:
            self._view.sync(con)
            view = _View(self.plan)
            view.sync(con)
            require(view.head == self._view.head, "RESOURCE_AUDIT")
            rows = []
            for kind, raw, key in con.execute(
                "SELECT kind,payload,digest FROM audit WHERE kind IN ('reserved','denied') ORDER BY seq"
            ):
                data = decode(raw)
                if data["request"]["slot"] == asdict(slot):
                    result = view.settled.get(key)
                    rows.append({"ticket": key, "admission": kind, **data,
                                 "completion": None if result is None else
                                 {k: v for k, v in result.items() if k != "slot"}})
            return rows

    def dispatch(self, request, invoke, *, classify, measure, output_identity=None):
        """Reserve before invoking the host. Missing or lost meters cannot refund a call."""
        require(all(callable(fn) for fn in (invoke, classify, measure)), "RESOURCE_HOST")
        ticket = self.reserve(request)
        try:
            value = invoke(ticket)
            outcome = classify(value)
            require(outcome in OUTCOMES, "RESOURCE_OUTCOME")
            output = None if output_identity is None else output_identity(value)
            require(output is None or address(output), "RESOURCE_OUTPUT")
        except BaseException:
            try:
                partial = measure()
            except BaseException:
                partial = None
            self.settle(ticket, outcome="FAILED", usage=partial if type(partial) is Usage else Usage())
            raise
        try:
            usage = Usage() if outcome == "DROPPED" else measure()
            require(type(usage) is Usage, "RESOURCE_USAGE")
        except BaseException:
            self.settle(ticket, outcome="FAILED", usage=Usage())
            raise
        self.settle(ticket, outcome=outcome, usage=usage, output=output)
        return value
