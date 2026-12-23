"""One authoritative draw and testing-level register for independent training stores.

Only a signed finite-panel comparison can claim an ordinal. Allocation commits
before a draw leaves the coordinator. A worker failure may leave an unused
ticket, which can only be retrieved for the byte-identical original request.
"""
from fractions import Fraction
from pathlib import Path
from secrets import token_bytes
import os
import sqlite3

from . import promotion_panel
from .database import Database, append_event, audit_chain
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q, rational
from ..policy.trust_snapshot import TrustSnapshot

FORMAT = "scicert-shared-promotion-risk-family/1"
BIND = "REGISTER_SHARED_PROMOTION_FAMILY"
FAMILY_EVENT = "shared-promotion-family"
TICKET_EVENT = "shared-promotion-draw"


def _chunks(raw):
    return [raw[i:i+4096].hex() for i in range(0,len(raw),4096)]


def _original(chunks):
    return b"".join(bytes.fromhex(chunk) for chunk in chunks)


class SharedPromotionRisk(Database):
    """Use the same coordinator database for every store in the signed family."""

    def __init__(self, path, *, expected_identity=None):
        require(str(path) not in ("", ":memory:"), "SHARED_RISK_DURABLE_DATABASE")
        path = Path(path).resolve()
        if expected_identity is None:
            # Only initialize a new or zero-byte dedicated file. Never put the
            # journal alongside an unrelated database, even if it has no tables.
            try:
                fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
            except FileExistsError:
                pass
            else:
                os.close(fd)
        require(path.is_file(), "SHARED_RISK_REGISTRY_MISSING")
        info = path.stat()
        self._file = info.st_dev, info.st_ino
        super().__init__(path)
        with self.transaction() as con:
            tables = set(con.execute("SELECT type,name FROM sqlite_master"))
            if ("table", "shared_registry") not in tables:
                require(expected_identity is None and not tables and info.st_size == 0, "SHARED_RISK_REGISTRY_HISTORY")
                con.execute("CREATE TABLE shared_registry (singleton INTEGER PRIMARY KEY CHECK(singleton=1), id TEXT NOT NULL)")
                self.identity = raw_digest(token_bytes(32))
                con.execute("INSERT INTO shared_registry VALUES (1,?)", (self.identity,))
                append_event(con, "shared-promotion-registry", {"registry":self.identity})
            else:
                row = con.execute("SELECT id FROM shared_registry WHERE singleton=1").fetchone()
                require(row is not None, "SHARED_RISK_REGISTRY_HISTORY")
                self.identity = row[0]
                require(expected_identity is None or self.identity == expected_identity, "SHARED_RISK_REGISTRY_MISMATCH")
                self._history(con)

    def connect(self):
        # Reopening an authoritative journal may never implicitly create an empty replacement.
        path = Path(self.path)
        info = path.stat()
        require((info.st_dev, info.st_ino) == self._file, "SHARED_RISK_REGISTRY_MISMATCH")
        con = sqlite3.connect(path.as_uri() + "?mode=rw", uri=True, timeout=30, isolation_level=None)
        con.execute("PRAGMA foreign_keys=ON")
        con.execute("PRAGMA synchronous=FULL")
        return con

    def _history(self, con):
        """The journal is authoritative; a derived local counter cannot release an ordinal."""
        require(con.execute("SELECT 1 FROM sqlite_master WHERE name='audit'").fetchone(), "SHARED_RISK_REGISTRY_HISTORY")
        require(con.execute("SELECT singleton,id FROM shared_registry").fetchall() == [(1, self.identity)],
                "SHARED_RISK_REGISTRY_MISMATCH")
        audit_chain(con)
        rows = con.execute("SELECT kind,payload FROM audit ORDER BY seq").fetchall()
        require(rows and rows[0] == ("shared-promotion-registry",canonical({"registry":self.identity})), "SHARED_RISK_REGISTRY_HISTORY")
        if len(rows) == 1:
            return None, {}
        require(rows[1][0] == FAMILY_EVENT, "SHARED_RISK_REGISTRY_HISTORY")
        family = decode(rows[1][1])
        tickets = {}
        for kind, raw in rows[2:]:
            require(kind == TICKET_EVENT, "SHARED_RISK_REGISTRY_HISTORY")
            entry = decode(raw)
            ticket = entry["ticket"]
            sequence = tickets.setdefault(ticket["campaign"], [])
            require(ticket["index"] == len(sequence)+1 and ticket["registry"] == self.identity and
                    ticket["family"] == family["id"], "SHARED_RISK_REGISTRY_HISTORY")
            sequence.append(entry)
        return family, tickets

    def _family(self, raw, trust):
        from .promotion import _fields, _name
        doc = decode(raw)
        _fields(doc, ("format","registry","family","alpha","allocator","campaigns"), "SHARED_RISK_FAMILY")
        require(doc["format"] == FORMAT and doc["registry"] == self.identity, "SHARED_RISK_REGISTRY_MISMATCH")
        _name(doc["family"])
        _name(doc["allocator"])
        alpha = rational(doc["alpha"],128)
        require(0 < alpha < 1 and type(doc["campaigns"]) is list and doc["campaigns"], "SHARED_RISK_FAMILY")
        members, total = {}, Fraction()
        issuers = trust.issuers
        require(doc["allocator"] in issuers, "SHARED_RISK_FAMILY_AUTHORITY")
        for row in doc["campaigns"]:
            _fields(row, ("campaign","adopter","adopter_public_key","weight"), "SHARED_RISK_MEMBER")
            for field in ("campaign","adopter"):
                _name(row[field])
            share = rational(row["weight"],128)
            require(0 < share <= 1 and row["campaign"] not in members, "SHARED_RISK_MEMBER")
            issuer = issuers.get(row["adopter"])
            require(issuer is not None and row["adopter_public_key"] == issuer["public_key"] !=
                    issuers[doc["allocator"]]["public_key"], "SHARED_RISK_FAMILY_AUTHORITY")
            total += share
            members[row["campaign"]] = row
        require(total <= 1, "SHARED_RISK_OVERALLOCATED")
        return doc, members, format_q(alpha*total)

    def _family_authority(self, record, trust, now):
        from .promotion import _authority_dependencies, _restore, _signed
        raw = _original(record["original"])
        key = raw_digest(raw)
        require(key == record["id"] and record["reserved_at"] <= now, "SHARED_RISK_REGISTRY_HISTORY")
        doc, members, bound = self._family(raw,trust)
        envelope, files = _restore(record["approval"])
        for actor in {doc["allocator"], *(m["adopter"] for m in members.values())}:
            issuer = trust.issuers[actor]
            require(issuer["valid_from"] <= now <= issuer["valid_until"], "SHARED_RISK_FAMILY_AUTHORITY")
        checked = _signed(key,doc["allocator"],"risk-allocation",BIND,envelope,files,trust,now,None)
        deps = _authority_dependencies(checked) | {key,self.identity,raw_digest(bytes.fromhex(trust.issuers[doc["allocator"]]["public_key"]))}
        for member in members.values():
            deps.update((member["adopter"],raw_digest(bytes.fromhex(member["adopter_public_key"]))))
        require(deps.isdisjoint(trust.withdrawn | trust.advisories), "SHARED_RISK_AUTHORITY_WITHDRAWN")
        return doc, members, bound, deps

    def register(self, raw, attestation, attachments, *, trust, now, max_age):
        from .promotion import CheckpointPromotionGate, _signed
        CheckpointPromotionGate._fresh(trust,now,max_age)
        doc, members, bound = self._family(raw,trust)
        key = raw_digest(raw)
        witness = _signed(key,doc["allocator"],"risk-allocation",BIND,attestation,attachments,trust,now,max_age)
        with self.transaction() as con:
            family, _ = self._history(con)
            if family is None:
                family = {"id":key, "original":_chunks(raw),
                          "approval":witness, "reserved_at":now}
                self._family_authority(family,trust,now)
                append_event(con,FAMILY_EVENT,family)
            else:
                require(family["id"] == key and family["approval"] == witness, "SHARED_RISK_FAMILY_RESET")
                self._family_authority(family,trust,now)
            return {"registry":self.identity,"family":key,"familywise_alpha":doc["alpha"],"allocated_alpha":bound,
                    "reserved_at":family["reserved_at"],"campaigns":sorted(members)}

    def _authorized(self, raw, adoption, family, doc, members, bound, trust, now):
        from .promotion import _authority_dependencies, _protocol, _restore, _roles, _signed, identity, original_dependencies
        p = _protocol(raw)
        plan = p.get("paired_skill_test", {})
        seq = plan.get("campaign_risk", {})
        key = identity(p)
        require(promotion_panel.enabled(p) and seq.get("shared_family") == family["id"], "SHARED_RISK_FAMILY_MISSING")
        member = members.get(p["campaign"])
        require(member is not None and member["adopter"] == p["adopter"], "SHARED_RISK_MEMBER")
        _roles(p,trust)
        allocator_key = trust.issuers[doc["allocator"]]["public_key"]
        require(all(trust.issuers[p[role]]["public_key"] != allocator_key for role in ("producer","adopter","evaluator","reviewer")),
                "SHARED_RISK_FAMILY_AUTHORITY")
        envelope, files = _restore(adoption)
        checked = _signed(key,p["adopter"],"protocol-commitment","ADOPT",envelope,files,trust,now,None)
        require(family["reserved_at"] <= envelope["issued_at"] <= now, "SHARED_RISK_ORDER")
        level = rational(doc["alpha"])*rational(member["weight"])
        require(rational(seq["familywise_alpha"]) == level, "SHARED_RISK_MEMBER_LEVEL")
        deps = _authority_dependencies(checked) | {raw_digest(raw), key, p["baseline"], p["candidate"],
                p["suite_digest"], p["harness_digest"], p["confirmation"]["generation"], *(r["holdout"] for r in p["confirmation"]["cases"])}
        deps.update(original_dependencies(p))
        fixed = {"registry":self.identity,"family":family["id"],"campaign":p["campaign"],"candidate":p["candidate"],
                 "index":seq["index"],"protocol":key,"original_sha256":raw_digest(raw),"adoption_sha256":identity(adoption),
                 "local_alpha":plan["alpha"],"familywise_alpha":doc["alpha"],"allocated_family_alpha":bound}
        return p, fixed, deps

    @staticmethod
    def _verify_ticket(p, fixed, ticket, now):
        require(all(ticket.get(k)==v for k,v in fixed.items()), "SHARED_RISK_ORDINAL_USED")
        expected = promotion_panel.replay_draw(p, fixed["protocol"], ticket["panel_draw"])
        require(canonical(ticket["panel_draw"]) == canonical(expected) and ticket["issued_at"] <= now,
                "SHARED_RISK_REGISTRY_HISTORY")

    def ticket(self, raw, adoption, *, trust, now, create=False):
        """Reopen the signed comparison and its immutable ticket, or allocate the next ordinal."""
        from .promotion import identity
        require(type(trust) is TrustSnapshot and type(now) is int and trust.as_of <= now <= trust.expires_at, "PROMOTION_STALE_TRUST")
        with self.transaction() as con:
            family, history = self._history(con)
            require(family is not None, "SHARED_RISK_FAMILY_MISSING")
            doc, members, bound, deps = self._family_authority(family,trust,now)
            p, fixed, member_deps = self._authorized(raw,adoption,family,doc,members,bound,trust,now)
            require(member_deps.isdisjoint(trust.withdrawn | trust.advisories), "SHARED_RISK_AUTHORITY_WITHDRAWN")
            index = fixed["index"]
            sequence = history.get(p["campaign"], [])
            if index <= len(sequence):
                ticket = sequence[index-1]["ticket"]
                self._verify_ticket(p,fixed,ticket,now)
                require(_original(sequence[index-1]["original"]) == raw and sequence[index-1]["adoption"] == adoption,
                        "SHARED_RISK_REGISTRY_HISTORY")
            else:
                require(create and index == len(sequence)+1, "SHARED_RISK_ORDINAL_MISSING")
                require(not any(e["ticket"]["candidate"] == p["candidate"] for e in sequence), "SHARED_RISK_CANDIDATE_REUSE")
                require(all(entries[-1]["ticket"]["issued_at"] <= now for entries in history.values()), "SHARED_RISK_ORDER")
                ticket = {**fixed, "issued_at":now, "panel_draw":promotion_panel.issue(p,fixed["protocol"])}
                append_event(con,TICKET_EVENT,{"ticket":ticket, "original":_chunks(raw), "adoption":adoption})
        # The charge must survive even if the chosen ticket is itself withdrawn.
        ticket_id = identity(ticket)
        require(ticket_id not in (trust.withdrawn | trust.advisories), "SHARED_RISK_AUTHORITY_WITHDRAWN")
        return ticket, deps | member_deps | {ticket_id}

    def audit(self, family_id, *, trust, now, max_age):
        """Verify originals and report every charged draw, including abandoned worker attempts."""
        from .promotion import CheckpointPromotionGate, identity
        CheckpointPromotionGate._fresh(trust,now,max_age)
        with self.transaction() as con:
            family, history = self._history(con)
            require(family is not None and family["id"] == family_id, "SHARED_RISK_FAMILY_MISSING")
            # Audit the signed acts at their own dates. A later withdrawal or
            # retirement stops new allocations without hiding the earlier charges.
            require(family["reserved_at"] <= now, "SHARED_RISK_ORDER")
            historical = TrustSnapshot(trust.as_of, trust.expires_at, trust.issuers)
            doc, members, bound, family_deps = self._family_authority(family,historical,family["reserved_at"])
            issuers = historical.issuers
            actors = {doc["allocator"], *(member["adopter"] for member in members.values())}
            first_valid = max(issuers[actor]["valid_from"] for actor in actors)
            last_valid = min(issuers[actor]["valid_until"] for actor in actors)
            expired_actors = sorted(actor for actor in actors if issuers[actor]["valid_until"] < now)
            withdrawn_family = sorted(family_deps & (trust.withdrawn | trust.advisories))
            charges, total = [], Fraction()
            for name in members:
                rows = []
                for entry in history.get(name, []):
                    ticket = entry["ticket"]
                    raw = _original(entry["original"])
                    require(first_valid <= ticket["issued_at"] <= last_valid, "SHARED_RISK_FAMILY_AUTHORITY")
                    p, fixed, deps = self._authorized(raw,entry["adoption"],family,doc,members,bound,historical,ticket["issued_at"])
                    self._verify_ticket(p,fixed,ticket,now)
                    deps |= {identity(ticket)}
                    rows.append({"ticket":ticket,"original":entry["original"],"signed_adoption":entry["adoption"],
                                 "withdrawn_or_advised":sorted(deps & (trust.withdrawn | trust.advisories))})
                spent = sum((rational(row["ticket"]["local_alpha"]) for row in rows), Fraction())
                limit = rational(doc["alpha"])*rational(members[name]["weight"])
                require(spent == limit * len(rows)/(len(rows)+1), "SHARED_RISK_REGISTRY_HISTORY")
                total += spent
                charges.append({"campaign":name,"allocated_alpha":format_q(limit),"charged_alpha":format_q(spent),
                                "remaining_alpha":format_q(limit-spent),"draws":rows})
            return {"registry":self.identity,"family":family_id,"journal_head":audit_chain(con)["head"],
                    "family_original":family["original"],"signed_allocation":family["approval"],
                    "familywise_alpha":doc["alpha"],"allocated_alpha":bound,"charged_alpha":format_q(total),
                    "campaigns":charges,"family_authority_dependencies":sorted(family_deps),
                    "family_withdrawn_or_advised":withdrawn_family,"expired_family_issuers":expired_actors,
                    "family_authority_current":not (expired_actors or withdrawn_family),
                    "scope":"registered finite-panel comparisons sharing this authoritative journal",
                    "external_comparisons_included":False,"journal_replication_verified":False}
