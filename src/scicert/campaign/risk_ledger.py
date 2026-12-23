from fractions import Fraction
import re

from .database import Database,append_event,audit_chain
from ..core.codec import decode, digest
from ..core.errors import require
from ..numerics.rational import probability,rational,format_q

_TRANSITIONS = {
    "ALLOCATED": {"STARTED", "ABORTED"},
    "STARTED": {"FINISHED", "ABORTED"},
    "FINISHED": set(),
    "ABORTED": set(),
}


class FamilyLedger(Database):
    def __init__(self,path,total,family):
        require(type(family) is str and bool(family),'FAMILY_ID_TYPE')
        super().__init__(path);self.total=probability(total);self.family=family
        with self.transaction() as con:
            con.execute('CREATE TABLE IF NOT EXISTS metadata (singleton INTEGER PRIMARY KEY CHECK(singleton=1), family TEXT NOT NULL, total TEXT NOT NULL)')
            old=con.execute('SELECT family,total FROM metadata').fetchone()
            if old is None:
                con.execute('INSERT INTO metadata VALUES (1,?,?)',(family,format_q(self.total)));append_event(con,'family-created',{'family':family,'total':format_q(self.total)})
            else:require(old==(family,format_q(self.total)),'FAMILY_METADATA_CONFLICT')
            con.execute('CREATE TABLE IF NOT EXISTS allocations (id TEXT PRIMARY KEY, amount TEXT NOT NULL, protocol TEXT NOT NULL, state TEXT NOT NULL)')
    def allocate(self,allocation,amount,protocol):
        require(type(allocation) is str and bool(allocation) and type(protocol) is str and bool(protocol),'ALLOCATION_ID_TYPE')
        with self.transaction() as con:
            return self._allocate(con, allocation, amount, protocol)

    @staticmethod
    def _allocate(con, allocation, amount, protocol):
        """Reserve unrefundable risk within the caller's locked transaction."""
        amount = probability(amount)
        old = con.execute("SELECT amount,protocol FROM allocations WHERE id=?",
                          (allocation,)).fetchone()
        if old is not None:
            require(old == (format_q(amount), protocol), "IDEMPOTENCY_CONFLICT")
            return "EXISTING"
        total = rational(con.execute("SELECT total FROM metadata WHERE singleton=1").fetchone()[0])
        used = FamilyLedger._spent(con)
        require(used + amount <= total, "FAMILY_RISK_EXHAUSTED")
        con.execute("INSERT INTO allocations VALUES (?,?,?,?)",
                    (allocation, format_q(amount), protocol, "ALLOCATED"))
        append_event(con, "risk-allocated", {"allocation": allocation, "amount": format_q(amount),
                                             "protocol": protocol})
        return "ALLOCATED"

    def transition(self, allocation, state):
        require(type(allocation) is str and bool(allocation), "ALLOCATION_ID_TYPE")
        require(state in ("STARTED", "FINISHED", "ABORTED"), "ALLOCATION_STATE")
        with self.transaction() as con:
            row = con.execute("SELECT state FROM allocations WHERE id=?", (allocation,)).fetchone()
            require(row is not None, "UNKNOWN_ALLOCATION")
            old = row[0]
            if old == state:
                return "EXISTING"
            require(state in _TRANSITIONS[old], "ALLOCATION_TRANSITION")
            con.execute("UPDATE allocations SET state=? WHERE id=?", (state, allocation))
            append_event(con, "allocation-state", {"allocation": allocation, "old": old, "new": state})
            return state
    def abort(self,allocation):return self.transition(allocation,'ABORTED')

    @staticmethod
    def _spent(con):
        return sum((rational(row[0]) for row in con.execute("SELECT amount FROM allocations")), Fraction(0))

    def total_spent(self):
        with self.read_transaction() as con:
            return self._spent(con)

    def audit(self):
        with self.read_transaction() as con:
            return audit_chain(con)

    def snapshot(self):
        """Report the immutable budget and local allocation history at one commit."""
        with self.read_transaction() as con:
            family, total = con.execute("SELECT family,total FROM metadata WHERE singleton=1").fetchone()
            return {
                "format": "scicert-selection-family-snapshot/0.1",
                "family": family, "total": total, "total_spent": format_q(self._spent(con)),
                "audit": audit_chain(con), "global_completeness_established": False,
            }

    def verify_allocation(self, allocation, amount, protocol, *, family, expected_head):
        """Verify one allocation and its nonrefundable spend at a host-selected audit head."""
        require(type(allocation) is str and bool(allocation) and
                type(protocol) is str and bool(protocol), "ALLOCATION_ID_TYPE")
        require(type(expected_head) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", expected_head) is not None,
                "FAMILY_RISK_HEAD_REQUIRED")
        amount = format_q(probability(amount))
        require(family == self.family, "FAMILY_RISK_SCOPE_MISMATCH")

        with self.read_transaction() as con:
            audit = audit_chain(con)
            require(audit["head"] == expected_head, "FAMILY_RISK_HEAD_MISMATCH")
            total = format_q(self.total)
            require(con.execute(
                "SELECT family,total FROM metadata WHERE singleton=1",
            ).fetchone() == (family, total), "FAMILY_RISK_SCOPE_MISMATCH")
            allocations, spent = self._verified_allocations(con, family, total)
            require(allocation in allocations, "FAMILY_RISK_ALLOCATION_MISSING")
            reserved, selected_protocol, state = allocations[allocation]
            require((reserved, selected_protocol) == (amount, protocol), "FAMILY_RISK_ALLOCATION_MISMATCH")
            require(state != "ABORTED", "FAMILY_RISK_ALLOCATION_ABORTED")

        return {
            "format": "scicert-selection-family-allocation/1",
            "family": family, "total": total, "total_spent": format_q(spent),
            "allocation": allocation, "protocol": protocol, "amount": amount, "state": state,
            "audit": audit, "global_completeness_established": False,
        }

    @staticmethod
    def _verified_allocations(con, family, total):
        allocations, spent = FamilyLedger._audited_allocations(con, family, total)
        stored = {
            name: (amount, protocol, state)
            for name, amount, protocol, state in con.execute(
                "SELECT id,amount,protocol,state FROM allocations",
            )
        }
        require(allocations == stored, "FAMILY_RISK_STATE_MISMATCH")
        return allocations, spent

    @staticmethod
    def _audited_allocations(con, family, total):
        rows = con.execute(
            "SELECT kind,payload FROM audit WHERE kind IN "
            "('family-created','risk-allocated','allocation-state') ORDER BY seq"
        )
        return _reconstruct_allocations(((kind, decode(raw)) for kind, raw in rows), family, total)


def verify_family_audit(events, *, family, total, expected_head):
    """Reconstruct one independently selected family audit from portable records."""
    code = "FAMILY_RISK_AUDIT_MISMATCH"
    require(type(events) is list and bool(events), code)
    previous = None
    rows = []
    for sequence, event in enumerate(events):
        require(type(event) is dict and event.keys() == {"seq", "previous", "kind", "payload", "digest"}, code)
        body = {key: event[key] for key in ("seq", "previous", "kind", "payload")}
        require(type(body["seq"]) is int and (body["seq"], body["previous"]) == (sequence, previous)
                and body["kind"] in ("family-created", "risk-allocated", "allocation-state")
                and digest(body) == event["digest"], code)
        previous = event["digest"]
        rows.append((body["kind"], body["payload"]))
    require(previous == expected_head, "FAMILY_RISK_HEAD_MISMATCH")
    return _reconstruct_allocations(rows, family, total)


def _reconstruct_allocations(rows, family, total):
    initialized = False
    allocations = {}
    spent = Fraction(0)
    cap = probability(total)
    for kind, event in rows:
        if kind == "family-created":
            require(not initialized and event == {"family": family, "total": total},
                    "FAMILY_RISK_AUDIT_MISMATCH")
            initialized = True
            continue
        require(initialized and type(event) is dict and
                type(event.get("allocation")) is str and bool(event["allocation"]),
                "FAMILY_RISK_AUDIT_MISMATCH")
        allocation = event["allocation"]
        if kind == "risk-allocated":
            require(set(event) == {"allocation", "amount", "protocol"} and
                    allocation not in allocations and
                    type(event["protocol"]) is str and bool(event["protocol"]),
                    "FAMILY_RISK_AUDIT_MISMATCH")
            spent += probability(event["amount"])
            require(spent <= cap, "FAMILY_RISK_EXHAUSTED")
            allocations[allocation] = (event["amount"], event["protocol"], "ALLOCATED")
            continue
        require(set(event) == {"allocation", "old", "new"} and
                allocation in allocations and type(event["new"]) is str,
                "FAMILY_RISK_AUDIT_MISMATCH")
        amount, protocol, previous = allocations[allocation]
        require(event["old"] == previous and event["new"] in _TRANSITIONS[previous],
                "FAMILY_RISK_AUDIT_MISMATCH")
        allocations[allocation] = (amount, protocol, event["new"])
    require(initialized, "FAMILY_RISK_AUDIT_MISMATCH")
    return allocations, spent
