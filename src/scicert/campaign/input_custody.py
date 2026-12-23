"""Claim-scoped selection of external originals and authorizations.

Only the evaluator constructs an inventory. Keep locators and target bytes out of
public status reports. A selected requirement is not an authorization to read.
"""
from __future__ import annotations

import csv
from dataclasses import asdict, dataclass
import re
from types import MappingProxyType

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..evidence.attestations import attestation_dependencies, verify_attestation
from ..policy.trust_snapshot import TrustSnapshot
from .database import Database, append_event, audit_chain
from .sealed_observations import require_selected_original

STATES = frozenset({"unknown", "unavailable", "requested", "restricted", "ineligible",
                    "sealed", "released", "expired", "revoked"})
PRIVATE = frozenset({"confirm", "validate"})
PIN = re.compile(r"sha256:[0-9a-f]{64}")
SLOT = re.compile(r"[A-Za-z0-9._-]{1,128}")
_MAX_BUNDLE_SLOTS = 16
_MAX_SEALED_GROUPS = 4


def _pin(value):
    return type(value) is str and PIN.fullmatch(value) is not None


def _words(*values):
    return all(type(value) is str and 0 < len(value.strip()) <= 512 for value in values)


def _time(value):
    return type(value) is int and 0 <= value < 2**63


@dataclass(frozen=True)
class Requirement:
    slot: str
    claim: str
    role: str
    use: str
    provider_team: str
    custodian_team: str
    consumer: str
    next_action: str

    def __post_init__(self):
        require(_words(*asdict(self).values()) and SLOT.fullmatch(self.slot)
                and self.use in PRIVATE | {"develop", "predict", "adopt", "prove", "release"},
                "CUSTODY_REQUIREMENT")


def required_inputs(lines, *, claim):
    """Select public role templates. Expand the case before binding or signing a row."""
    require(_words(claim), "CUSTODY_CLAIM")
    case = re.fullmatch(r"GC(?:00[1-9]|0[1-9][0-9]|100)", claim)
    pilot = re.fullmatch(r"pilot/([A-Z][A-Z0-9_]+)", claim)
    category = "GCnnn" if case else "pilot" if pilot else claim
    reader = csv.DictReader(lines)
    require(reader.fieldnames == list(Requirement.__annotations__), "CUSTODY_COLUMNS")
    selected = []
    for row in reader:
        require(None not in row and _words(*row.values()), "CUSTODY_COLUMNS")
        if row["claim"] != category:
            continue
        row["claim"] = claim
        if case:
            row["consumer"] = row["consumer"].replace("GCnnn", claim)
        if pilot:
            row["consumer"] = row["consumer"].replace("PILOT-*", "PILOT-" + pilot[1])
        selected.append(Requirement(**row))
    require(selected and claim not in {"GCnnn", "pilot"}, "CUSTODY_CLAIM")
    return tuple(selected)


@dataclass(frozen=True)
class Asset:
    """Unfilled fields preserve missing information. Only complete, signed rows can release bytes."""

    status: str = "unknown"
    owner: str | None = None
    provider: str | None = None
    producer: str | None = None
    custodian: str | None = None
    location: str | None = None
    version: str | None = None
    original: str | None = None
    normalized: str | None = None
    acquired_at: int | None = None
    available_at: int | None = None
    received_at: int | None = None
    cutoff: int | None = None
    not_before: int | None = None
    expires: int | None = None
    license: str | None = None
    consent: str | None = None
    group: str | None = None
    ancestors: tuple[str, ...] = ()
    fixture: bool = False

    def __post_init__(self):
        require(self.status in STATES and type(self.fixture) is bool, "CUSTODY_STATUS")
        require(self.location is None or _pin(self.location), "CUSTODY_PRIVATE_LOCATION")
        require(type(self.ancestors) is tuple and len(self.ancestors) <= 4096
                and all(map(_pin, self.ancestors)), "CUSTODY_LINEAGE")

    def body(self):
        return {**asdict(self), "ancestors": list(self.ancestors)}

    def lineage(self):
        return {x for x in (self.original, self.normalized, self.group, *self.ancestors) if _pin(x)}


class CustodyJournal(Database):
    """Dedicated append-only access history. Reserve before invoking an original reader.

    An anchor permits descendants. An expected head selects one read-only snapshot.
    """

    def __init__(self, path, *, read_only=False, anchor=None, expected_head=None):
        super().__init__(path, read_only=read_only)
        require((read_only and _pin(anchor)) or (not read_only and anchor is None),
                "CUSTODY_REVIEW_ANCHOR")
        require(expected_head is None or (read_only and _pin(expected_head)), "CUSTODY_REVIEW_HEAD")
        self._review_anchor = anchor
        self._review_head = expected_head
        if read_only:
            return
        with self.transaction() as con:
            con.execute("CREATE TABLE IF NOT EXISTS custody (version INTEGER PRIMARY KEY CHECK(version=1))")
            if not con.execute("SELECT 1 FROM custody").fetchone():
                con.execute("INSERT INTO custody VALUES(1)")
                append_event(con, "custody-created", {"version": 1})

    def _snapshot(self, con):
        head = audit_chain(con)["head"]
        if self._review_head is not None:
            require(head == self._review_head, "CUSTODY_REVIEW_HEAD")
        seen, revoked, private = set(), set(), set()
        for kind, raw in con.execute("SELECT kind,payload FROM audit ORDER BY seq"):
            record = decode(raw)
            if kind == "custody-access":
                seen.update(record["lineage"])
                if record["private"]:
                    private.update(record["lineage"])
            elif kind == "candidate-sealed":
                require(_pin(record.get("plan")) and _pin(record.get("candidate"))
                        and _time(record.get("at")), "CUSTODY_SEAL")
            elif kind == "custody-revocation":
                revoked.add(record["pin"])
            else:
                require(kind == "custody-created", "CUSTODY_JOURNAL")
        return head, seen, private, revoked

    def snapshot(self):
        with self.read_transaction() as con:
            head, seen, _, revoked = self._snapshot(con)
            if self._review_anchor is not None:
                require(con.execute("SELECT version FROM custody").fetchall() == [(1,)]
                        and con.execute("SELECT 1 FROM audit WHERE digest=?", (self._review_anchor,)).fetchone()
                        is not None, "CUSTODY_REVIEW_ANCHOR")
            return head, frozenset(seen), frozenset(revoked)

    def seal_candidate(self, *, plan, candidate, at, expected_head):
        """Reserve a single immutable submission for this scope, across reader restarts."""
        require(_pin(plan) and _pin(candidate) and _time(at), "CUSTODY_SEAL")
        with self.transaction() as con:
            head, _, _, revoked = self._snapshot(con)
            require(head == expected_head, "CUSTODY_STALE_HISTORY")
            require({plan, candidate}.isdisjoint(revoked), "CUSTODY_REVOKED")
            for raw, in con.execute("SELECT payload FROM audit WHERE kind='candidate-sealed'"):
                require(decode(raw)["plan"] != plan, "CUSTODY_ALREADY_SEALED")
            return append_event(con, "candidate-sealed", {"plan": plan, "candidate": candidate, "at": at})

    def sealed_at(self, *, seal, plan, candidate):
        require(all(map(_pin, (seal, plan, candidate))), "CUSTODY_SEAL")
        with self.read_transaction() as con:
            _, _, _, revoked = self._snapshot(con)
            require({plan, candidate, seal}.isdisjoint(revoked), "CUSTODY_REVOKED")
            row = con.execute("SELECT payload FROM audit WHERE kind='candidate-sealed' AND digest=?",
                              (seal,)).fetchone()
            require(row is not None, "CUSTODY_SEAL")
            event = decode(row[0])
            require(event["plan"] == plan and event["candidate"] == candidate, "CUSTODY_SEAL")
            return event["at"]

    def _review_range(self, con, anchor, execution_head):
        require(_pin(anchor) and _pin(execution_head) and self._review_anchor == anchor,
                "CUSTODY_REVIEW_ANCHOR")
        records = dict(con.execute("SELECT digest,seq FROM audit WHERE digest IN (?,?)",
                                   (anchor, execution_head)))
        require(con.execute("SELECT version FROM custody").fetchall() == [(1,)]
                and anchor in records and execution_head in records
                and records[anchor] < records[execution_head], "CUSTODY_REVIEW_ANCHOR")
        return records[anchor], records[execution_head]

    def reviewed_lineage(self, *, anchor, execution_head):
        """Reopen held lineage and revocations in an independently anchored audit chain."""
        with self.read_transaction() as con:
            head, _, held, revoked = self._snapshot(con)
            self._review_range(con, anchor, execution_head)
            return head, frozenset(held), frozenset(revoked)

    def reviewed_forecast_reads(self, *, anchor, execution_head, current_head, started_at, completed_at,
                                allowed_originals):
        """Check the exact independently selected history and its forecast execution slice."""
        require(_pin(current_head) and self._review_head == current_head, "CUSTODY_REVIEW_HEAD")
        require(_time(started_at) and _time(completed_at) and started_at <= completed_at
                and type(allowed_originals) is frozenset and all(map(_pin, allowed_originals)),
                "CUSTODY_EXECUTION_SCOPE")
        with self.read_transaction() as con:
            _, _, held, revoked = self._snapshot(con)
            first, last = self._review_range(con, anchor, execution_head)
            reads = {}
            for head, raw in con.execute("SELECT digest,payload FROM audit "
                                         "WHERE kind='custody-access' AND seq>? AND seq<=? ORDER BY seq",
                                         (first, last)):
                row = decode(raw)
                originals = row.get("released_originals")
                require(row.get("private") is False and type(originals) is list and bool(originals)
                        and all(map(_pin, originals)) and set(originals) <= allowed_originals
                        and _time(row.get("at")) and started_at <= row["at"] <= completed_at,
                        "CUSTODY_EXECUTION_ACCESS")
                reads[head] = row
            require(bool(reads), "CUSTODY_EXECUTION_ACCESS")
            return frozenset(held), frozenset(revoked), reads

    def revoke(self, pin, *, reason_pin, at):
        require(_pin(pin) and _pin(reason_pin) and _time(at), "CUSTODY_REVOCATION")
        with self.transaction() as con:
            self._snapshot(con)
            return append_event(con, "custody-revocation", {"pin": pin, "reason": reason_pin, "at": at})

    def reserve(self, *, selection, lineage, private, basis, at, exposure, expected_head,
                released_originals=()):
        require(type(released_originals) is tuple and all(map(_pin, released_originals))
                and (not released_originals or (private is False and set(released_originals) <= lineage)),
                "CUSTODY_RELEASED_ORIGINALS")
        with self.transaction() as con:
            head, seen, held, revoked = self._snapshot(con)
            require(head == expected_head, "CUSTODY_STALE_HISTORY")
            require(revoked.isdisjoint(basis), "CUSTODY_REVOKED")
            require(lineage.isdisjoint(seen | exposure if private else held), "CUSTODY_LEAKED_SPLIT")
            return append_event(con, "custody-access", {
                "selection": selection, "lineage": sorted(lineage), "private": private,
                "at": at, "basis": sorted(basis),
                **({"released_originals": sorted(set(released_originals))} if released_originals else {}),
            })


class InputInventory:
    """One registered claim. Signatures apply to a single slot in that claim's exact plan."""

    def __init__(self, *, claim, comparison, scope, proposer, evaluator,
                 requirements, assets, data_free=False):
        rows = tuple(requirements)
        require(_words(claim, scope, proposer, evaluator) and _pin(comparison), "CUSTODY_SCOPE")
        require(type(data_free) is bool and data_free == (not rows), "CUSTODY_EMPTY_PLAN")
        require(len(rows) <= 4096 and all(type(row) is Requirement and row.claim == claim for row in rows),
                "CUSTODY_CLAIM")
        slots = {row.slot: row for row in rows}
        require(len(slots) == len(rows) and set(assets) <= slots.keys()
                and all(type(a) is Asset for a in assets.values()), "CUSTODY_ASSETS")
        self._rows = MappingProxyType(slots)
        self._assets = MappingProxyType({key: assets.get(key, Asset()) for key in slots})
        self._proposer, self._evaluator = proposer, evaluator
        self._comparison = comparison
        self._plan = canonical({
            "format": "scicert-input-selection/1", "claim": claim, "comparison": comparison,
            "scope": scope, "proposer": proposer, "evaluator": evaluator, "data_free": data_free,
            "requirements": [asdict(slots[key]) for key in sorted(slots)],
        })

    @property
    def identity(self):
        return raw_digest(self._plan)

    @property
    def comparison(self):
        return self._comparison

    def requirement(self, key):
        require(key in self._rows, "CUSTODY_NOT_SELECTED")
        return self._rows[key]

    def status(self):
        # Never disclose private references, target hashes or participants.
        return [{**asdict(row), "status": self._assets[key].status} for key, row in self._rows.items()]

    def statement(self, key):
        return {"format": "scicert-input-permission/1", "plan": self.identity,
                "requirement": asdict(self.requirement(key)), "asset": self._assets[key].body()}

    def selection(self, key):
        return raw_digest(canonical(self.statement(key)))

    def _guard(self, key, *, trust, now, max_age, cutoff):
        row = self.requirement(key)
        a = self._assets[key]
        require(a.status in {"released", "sealed"}, "CUSTODY_" + a.status.upper())
        require(_words(a.owner, a.provider), "CUSTODY_MISSING_OWNER")
        require(_words(a.version, a.custodian, a.producer) and _pin(a.original)
                and _pin(a.normalized) and _pin(a.location), "CUSTODY_INCOMPLETE")
        require(_pin(a.license), "CUSTODY_LICENSE")
        require(a.consent == "not-applicable" or _pin(a.consent), "CUSTODY_CONSENT")
        require(not a.fixture or row.use == "develop", "CUSTODY_FIXTURE")
        require(row.use in PRIVATE or a.status == "released", "CUSTODY_SPLIT")
        require(row.use != "confirm" or a.status == "sealed", "CUSTODY_SPLIT")
        require(a.status != "sealed" or _pin(a.group), "CUSTODY_GROUP")
        require(all(map(_time, (a.acquired_at, a.available_at, a.received_at, a.not_before,
                                 a.expires, now, cutoff, a.cutoff))), "CUSTODY_CLOCK")
        require(cutoff == a.cutoff, "CUSTODY_CUTOFF")
        require(a.not_before <= now, "CUSTODY_TOO_EARLY")
        require(now < a.expires, "CUSTODY_EXPIRED")
        require(a.acquired_at <= a.received_at and max(a.received_at, a.available_at) <= min(cutoff, now),
                "CUSTODY_LATE_INPUT")
        require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), "CUSTODY_STALE_TRUST")
        parties = (self._proposer, a.producer, a.custodian, self._evaluator)
        issuers = trust.issuers
        require(all(who in issuers for who in parties), "CUSTODY_UNTRUSTED")
        keys = [issuers[who]["public_key"] for who in parties]
        require(keys[3] not in keys[:3] and keys[2] not in keys[:2], "CUSTODY_SELF_APPROVED")
        require(row.use not in PRIVATE or keys[0] != keys[1], "CUSTODY_SELF_PRODUCED")
        require(all(issuers[p]["valid_from"] <= now <= issuers[p]["valid_until"] for p in parties),
                "CUSTODY_EXPIRED")
        basis = a.lineage() | {self.identity, self.selection(key), a.location, a.license, *parties, *keys}
        basis.update("issuer:" + p for p in parties)
        basis.update("issuer-key:" + k for k in keys)
        if _pin(a.consent):
            basis.add(a.consent)
        require(basis.isdisjoint(trust.withdrawn | trust.advisories), "CUSTODY_REVOKED")
        return basis

    def _authorize(self, key, *, trust, now, max_age, cutoff, signatures, attachments):
        basis = self._guard(key, trust=trust, now=now, max_age=max_age, cutoff=cutoff)
        selected = self.selection(key)
        for purpose, issuer in (("origin", self._assets[key].custodian), ("review", self._evaluator)):
            payload = signatures.get(key, {}).get(purpose)
            require(type(payload) is dict and payload.get("signer_id") == issuer, "CUSTODY_SIGNATURE")
            signed = verify_attestation(
                payload, attachments, trust.issuers, subject=selected, purpose=purpose,
                evaluation_time=now, max_age=max_age, withdrawn=trust.withdrawn | trust.advisories,
            )
            require(canonical(signed) == canonical(self.statement(key)), "CUSTODY_PERMISSION")
            basis.update((payload["payload"]["sha256"], payload["signature"]["sha256"]))
        return basis

    def measurement(self, key, *, trust):
        """Bind the selected slot to the evaluator's question and signing identities."""
        row = self.requirement(key)
        asset = self._assets[key]
        require(row.use in PRIVATE and asset.status == "sealed", "CUSTODY_SPLIT")
        require(type(trust) is TrustSnapshot, "CUSTODY_STALE_TRUST")
        parties = (self._proposer, self._evaluator, asset.producer)
        issuers = trust.issuers
        require(all(name in issuers for name in parties), "CUSTODY_UNTRUSTED")
        keys = tuple(raw_digest(bytes.fromhex(issuers[name]["public_key"])) for name in parties)
        plan = decode(self._plan)
        return plan["comparison"], plan["scope"], self.selection(key), asset.original, keys

    def open(self, key, *, trust, clock, max_age, cutoff, signatures, attachments,
             journal, expected_head, exposed, read, split_lineage=None, split_evidence=None,
             prerequisites=(), commitments=()):
        """Verify both signatures and record contact even if the original read fails."""
        return self._open_selected((key,), trust=trust, clock=clock, max_age=max_age, cutoff=cutoff,
                                   signatures=signatures, attachments=attachments, journal=journal,
                                   expected_head=expected_head, exposed=exposed, read=read,
                                   split_lineage=split_lineage, split_evidence=split_evidence,
                                   prerequisites=prerequisites, commitments=commitments)[key]

    @staticmethod
    def _bundle_slots(keys):
        require(type(keys) is tuple and 1 <= len(keys) <= _MAX_BUNDLE_SLOTS
                and all(type(key) is str for key in keys) and len(set(keys)) == len(keys), "CUSTODY_BUNDLE")

    def open_sealed_bundle(self, keys, *, trust, clock, max_age, cutoff, signatures, attachments,
                           journal, expected_head, exposed, read, split_lineage=None, split_evidence=None):
        """Reserve related private originals in one use before contacting any locator."""
        self._bundle_slots(keys)
        return self._open_selected(tuple(sorted(keys)), bundle=True, trust=trust, clock=clock, max_age=max_age,
                                   cutoff=cutoff, signatures=signatures, attachments=attachments, journal=journal,
                                   expected_head=expected_head, exposed=exposed, read=read,
                                   split_lineage=split_lineage, split_evidence=split_evidence)

    def sealed_grouped_bundle_statement(self, groups, *, expected_head):
        """Return the review statement for an explicitly partitioned private selection."""
        require(_pin(expected_head), "CUSTODY_BUNDLE_REVIEW_HEAD")
        require(type(groups) is dict and 2 <= len(groups) <= _MAX_SEALED_GROUPS
                and all(type(name) is str and SLOT.fullmatch(name) for name in groups), "CUSTODY_BUNDLE_GROUPS")
        taken = set()
        selected = {}
        for name, slots in groups.items():
            self._bundle_slots(slots)
            require(taken.isdisjoint(slots), "CUSTODY_BUNDLE_GROUPS")
            taken.update(slots)
            selected[name] = {key: self.selection(key) for key in slots}
        return {"format": "scicert-sealed-grouped-input-bundle/1", "inventory": self.identity,
                "comparison": self.comparison, "expected_head": expected_head, "groups": selected}

    def open_sealed_grouped_bundle(self, groups, *, approval, trust, clock, max_age, cutoff, signatures, attachments,
                                   journal, expected_head, exposed, read, split_lineage=None, split_evidence=None):
        """Reserve an independently reviewed partition in one access event."""
        statement = self.sealed_grouped_bundle_statement(groups, expected_head=expected_head)
        keys = tuple(sorted(key for selected in statement["groups"].values() for key in selected))
        return self._open_selected(keys, bundle=True, trust=trust, clock=clock, max_age=max_age,
                                   cutoff=cutoff, signatures=signatures, attachments=attachments, journal=journal,
                                   expected_head=expected_head, exposed=exposed, read=read, split_lineage=split_lineage,
                                   split_evidence=split_evidence, grouped=(statement, approval))

    def _grouped_authority(self, statement, approval, *, trust, now, max_age, attachments):
        selected = raw_digest(canonical(statement))
        require(type(approval) is dict and approval.get("signer_id") == self._evaluator, "CUSTODY_BUNDLE_REVIEW")
        approved = verify_attestation(
            approval, attachments, trust.issuers, subject=selected, purpose="review", evaluation_time=now,
            max_age=max_age, withdrawn=trust.withdrawn | trust.advisories,
        )
        require(approved == statement, "CUSTODY_BUNDLE_REVIEW")
        basis = {selected, raw_digest(canonical(approval)), *attestation_dependencies(approval, trust.issuers[self._evaluator])}
        return selected, basis

    def _open_selected(self, keys, *, trust, clock, max_age, cutoff, signatures, attachments,
                       journal, expected_head, exposed, read, bundle=False, split_lineage=None, split_evidence=None,
                       prerequisites=(), commitments=(), grouped=None):
        require(type(journal) is CustodyJournal and callable(clock) and callable(read), "CUSTODY_HOST")
        now = clock()
        checks = dict(trust=trust, max_age=max_age, cutoff=cutoff,
                      signatures=signatures, attachments=attachments)
        require(type(prerequisites) is tuple and len(prerequisites) <= len(self._rows)
                and all(type(k) is str for k in prerequisites)
                and type(commitments) is tuple and all(map(_pin, commitments)), "CUSTODY_LINEAGE")
        # Parents are covered by the same reservation, but only explicitly
        # requested keys are passed to the physical reader.
        protected = (*keys, *prerequisites)
        for key in protected:
            self.requirement(key)
        bases = {key: self._authorize(key, now=now, **checks) for key in protected}
        assets = {key: self._assets[key] for key in keys}
        private = assets[keys[0]].status == "sealed"
        selections = {key: self.selection(key) for key in keys}
        group_basis = set()
        if bundle:
            require(all(asset.status == "sealed" and self.requirement(key).use in PRIVATE
                        for key, asset in assets.items())
                    and all(len({getattr(asset, field) for asset in assets.values()}) == len(keys)
                            for field in ("original", "normalized", "location")), "CUSTODY_BUNDLE")
            if grouped is None:
                selected = raw_digest(canonical({"format": "scicert-sealed-input-bundle/1", "members": selections}))
            else:
                selected, group_basis = self._grouped_authority(*grouped, trust=trust, now=now,
                                                               max_age=max_age, attachments=attachments)
        else:
            selected = selections[keys[0]]
        public = set(exposed)
        require(all(map(_pin, public)), "CUSTODY_EXPOSURE")
        if prerequisites:
            require(all((self._assets[k].status == "sealed") == private for k in prerequisites), "CUSTODY_SPLIT")
        lineage = set().union(*(self._assets[k].lineage() for k in protected))
        if prerequisites or commitments:
            lineage.update(self._assets[k].location for k in protected)
        if split_lineage is not None:
            require(type(split_lineage) is frozenset and all(map(_pin, split_lineage)), "CUSTODY_SPLIT_LINEAGE")
            lineage.update(split_lineage)
        for record in self._assets.values():
            if record.status in {"released", "sealed"} and (record.status == "sealed") != private:
                require(lineage.isdisjoint(record.lineage()), "CUSTODY_LEAKED_SPLIT")
        basis = set().union(*bases.values(), lineage, {selected, *commitments}, group_basis)
        if split_evidence is not None:
            require(type(split_evidence) is frozenset and all(map(_pin, split_evidence)), "CUSTODY_SPLIT_EVIDENCE")
            basis.update(split_evidence)
        require(basis.isdisjoint(trust.withdrawn | trust.advisories), "CUSTODY_REVOKED")
        released = () if private else tuple(asset.original for asset in assets.values())
        head = journal.reserve(selection=selected, lineage=lineage, private=private, basis=basis, at=now,
                               exposure=public, expected_head=expected_head, released_originals=released)
        originals = {key: require_selected_original(read(asset.location), source=asset.original,
                                                    normalized=asset.normalized) for key, asset in assets.items()}
        end = clock()
        require(_time(end) and end >= now, "CUSTODY_CLOCK")
        require(all(self._authorize(key, now=end, **checks) == bases[key] for key in protected), "CUSTODY_CHANGED")
        if grouped is not None:
            require(self._grouped_authority(*grouped, trust=trust, now=end, max_age=max_age,
                                            attachments=attachments) == (selected, group_basis), "CUSTODY_CHANGED")
        _, _, revoked = journal.snapshot()
        require(basis.isdisjoint(revoked), "CUSTODY_REVOKED")
        return {key: (originals[key], {"plan": self.identity, "selection": selections[key], "access_head": head,
                                     "original": asset.original, "at": now, "checked_at": end,
                                     "basis": sorted(x for x in basis if _pin(x)), "trust": trust.identity(),
                                     **({"bundle": selected} if grouped is not None else {})})
                for key, asset in assets.items()}
