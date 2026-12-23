"""Evaluator-private journal of a fixed population, its paired issues and assessments.

The independent host owns the directory, retains the returned head outside
this database and supplies a freshly reviewed registration. Neither paths nor
private snapshots belong in a proposal. A committed reservation is an attempt,
even if the process dies before it can record what happened.
"""
from dataclasses import dataclass, field
import os
from pathlib import Path
import secrets
import stat

from scicert.campaign.database import Database, append_event, audit_chain
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require

from . import compiler
from .assurance import _is_digest
from .ast import LanguageError


FORMAT = "scicert-graph-cycle-store/1"
MAX_PAYLOAD = 16_000_000
PHASES = ("issue", "assessment")


def _encode(record):
    require(type(record) is dict, "CYCLE_RECORD")
    try:
        raw = compiler.canonical(record)
    except LanguageError as error:
        raise VerificationError("CYCLE_PAYLOAD_LIMIT" if error.code == "ARTIFACT_RESOURCE_LIMIT"
                                else "CYCLE_RECORD") from None
    require(len(raw) <= MAX_PAYLOAD, "CYCLE_PAYLOAD_LIMIT")
    return raw


def _decode(raw):
    try:
        result = compiler.decode_json(raw)
    except LanguageError:
        raise VerificationError("CYCLE_CORRUPT") from None
    require(type(result) is dict and _encode(result) == raw, "CYCLE_CORRUPT")
    return result


def _store_record(con, kind, event, raw):
    head = append_event(con, kind, {**event, "payload_sha256": raw_digest(raw)})
    con.execute("INSERT INTO cycle_private (event, content) VALUES (?, ?)", (head, raw))
    return head


def _registration(record):
    # The review signature and current trust are verified by the host. Retain
    # only the stable commitment and the exact population needed for ordering.
    require(type(record) is dict and _is_digest(record.get("trial")) and _is_digest(record.get("identity")),
            "CYCLE_REGISTRATION")
    members = record.get("members")
    require(type(members) is list and members and all(map(_is_digest, members))
            and members == sorted(set(members)), "CYCLE_POPULATION")
    return {"identity": record["identity"], "trial": record["trial"], "members": list(members)}


def _result(item, member, phase, issue, seals):
    require(type(item) is dict and item.get("member") == member and "seal" in item, "CYCLE_RECORD")
    seal, status = item["seal"], item.get("status")
    if phase == "issue":
        require(status in ("ISSUED", "UNAVAILABLE") and type(item.get("reads")) is list
                and {"pair", "failure"} <= item.keys()
                and (item["pair"] is None or type(item["pair"]) is dict)
                and (seal is None or _is_digest(seal)), "CYCLE_ISSUE")
        if status == "ISSUED":
            require(seal is not None and item["pair"] is not None and item["failure"] is None, "CYCLE_ISSUE")
        else:
            require(type(item["failure"]) is str and item["failure"].strip(), "CYCLE_REASON")
        if seal is not None:
            require(seal not in seals, "CYCLE_SEAL_REPLAY")
            seals.add(seal)
    else:
        require(issue is not None and seal == issue["seal"] and status in ("PAIRED", "INCONCLUSIVE", "UNAVAILABLE")
                and (issue["status"] == "ISSUED" or status == "UNAVAILABLE"), "CYCLE_ASSESSMENT")
        verdict = item.get("verdict")
        require(verdict in ("REVISED_BETTER", "BASELINE_BETTER", "TIED", "UNRESOLVED")
                and (status == "PAIRED" or verdict == "UNRESOLVED"), "CYCLE_VERDICT")


@dataclass
class _Trial:
    registration: dict
    issue: dict = field(default_factory=dict)
    assessment: dict = field(default_factory=dict)
    pending: dict | None = None
    reservation: str | None = None
    acquisition: dict | None = None

    def next_slot(self):
        if self.pending is not None:
            return None
        members = self.registration["members"]
        for phase in PHASES:
            index = len(getattr(self, phase))
            if index < len(members):
                return {"phase": phase, "member": members[index]}
        return None

    def reserve(self, slot, pin, acquisition=None):
        require(self.next_slot() == slot, "CYCLE_ORDER")
        if acquisition is not None:
            require(slot["phase"] == "assessment" and type(acquisition) is dict
                    and set(acquisition) == {"completion", "acquired"}
                    and _is_digest(acquisition["completion"])
                    and type(acquisition["acquired"]) is list
                    and all(map(_is_digest, acquisition["acquired"]))
                    and acquisition["acquired"] == sorted(set(acquisition["acquired"])), "CYCLE_ACQUISITION")
        self.pending, self.reservation, self.acquisition = slot, pin, acquisition

    def finish(self, slot, item, seals, *, retain=True):
        require(self.pending == slot, "CYCLE_PENDING")
        member, phase = slot["member"], slot["phase"]
        if self.acquisition is not None:
            require(all(item.get(k) == v for k, v in self.acquisition.items()), "CYCLE_ACQUISITION")
        _result(item, member, phase, self.issue.get(member), seals)
        getattr(self, phase)[member] = item if retain else {"status": item["status"], "seal": item["seal"]}
        self.pending = self.reservation = self.acquisition = None


def _guard(path):
    info = path.lstat()
    require(stat.S_ISREG(info.st_mode) and info.st_nlink == 1
            and (not hasattr(os, "getuid") or (info.st_uid == os.getuid() and info.st_mode & 0o077 == 0)),
            "CYCLE_PRIVATE_PATH", "Use a private, owner-only regular evaluator database")
    return info.st_dev, info.st_ino


class CycleStore:
    """All state transitions are atomic compare-and-append operations.

    Only an unchanged live instance may complete its reservation. An evaluator
    reopening after interruption can inspect it and record a reason for loss,
    without reissuing a forecast or reopening a protected comparison.
    """

    def __init__(self, path):
        path = Path(path).absolute()
        require(path.name != ":memory:" and not path.is_symlink(), "CYCLE_PRIVATE_PATH")
        try:
            fd = os.open(path, os.O_CREAT | os.O_EXCL | os.O_RDWR, 0o600)
        except FileExistsError:
            created = False
        else:
            os.close(fd)
            created = True
        self._path, self._file = path, _guard(path)
        self._db = Database(path)
        self._live = {}
        if created:
            with self._db.transaction() as con:
                self.initial_head = append_event(con, "cycle-created",
                                                 {"format": FORMAT, "nonce": secrets.token_hex(32)})
                con.execute("CREATE TABLE cycle_private (event TEXT PRIMARY KEY REFERENCES audit(digest), "
                            "content BLOB NOT NULL CHECK(length(content) <= 16000000))")
        else:
            with self._db.read_transaction() as con:
                tables = {r[0] for r in con.execute("SELECT name FROM sqlite_master WHERE type='table'")}
                require(tables == {"audit", "cycle_private"}, "CYCLE_PRIVATE_PATH")
                initial = con.execute("SELECT kind, digest FROM audit WHERE seq=0").fetchone()
                require(initial is not None and initial[0] == "cycle-created", "CYCLE_CORRUPT")
                self.initial_head = initial[1]

    def _load(self, con, expected_head, *, retain=None):
        require(_guard(self._path) == self._file, "CYCLE_STORE_CHANGED")
        require(_is_digest(expected_head) and audit_chain(con)["head"] == expected_head, "CYCLE_STALE_HISTORY")
        # Authenticate all payloads, including unsuccessful attempts. Keep
        # private details in memory only for the requested snapshot.
        states, seals, payloads = {}, set(), 0
        query = ("SELECT a.seq, a.kind, a.payload, a.digest, p.content FROM audit a "
                 "LEFT JOIN cycle_private p ON p.event=a.digest ORDER BY a.seq")
        for seq, kind, raw, pin, content in con.execute(query):
            event = decode(raw)
            require(type(event) is dict and canonical(event) == raw, "CYCLE_CORRUPT")
            if seq == 0:
                require(kind == "cycle-created" and pin == self.initial_head and event.get("format") == FORMAT
                        and content is None, "CYCLE_CORRUPT")
                continue
            trial = event.get("trial")
            require(_is_digest(trial) and kind in ("cycle-registered", "cycle-reserved", "cycle-finished",
                                                    "cycle-interrupted"), "CYCLE_CORRUPT")
            if kind == "cycle-reserved":
                require(trial in states, "CYCLE_CORRUPT")
                acquisition = None
                if "payload_sha256" in event:
                    require(type(content) is bytes and len(content) <= MAX_PAYLOAD
                            and raw_digest(content) == event["payload_sha256"], "CYCLE_CORRUPT")
                    payloads += 1
                    acquisition = _decode(content)
                else:
                    require(content is None, "CYCLE_CORRUPT")
                states[trial].reserve({"member": event.get("member"), "phase": event.get("phase")},
                                      pin, acquisition)
                continue
            require(type(content) is bytes and len(content) <= MAX_PAYLOAD
                    and raw_digest(content) == event.get("payload_sha256"), "CYCLE_CORRUPT")
            payloads += 1
            item = _decode(content)
            if kind == "cycle-registered":
                record = _registration(item)
                require(record["trial"] == trial and trial not in states, "CYCLE_CORRUPT")
                states[trial] = _Trial(record)
            else:
                require(trial in states and (kind != "cycle-interrupted" or item.get("status") == "UNAVAILABLE"),
                        "CYCLE_CORRUPT")
                states[trial].finish({"member": event.get("member"), "phase": event.get("phase")},
                                     item, seals, retain=trial == retain)
        require(payloads == con.execute("SELECT count(*) FROM cycle_private").fetchone()[0], "CYCLE_CORRUPT")
        return states, seals

    def register(self, registration, *, expected_head):
        stable = _registration(registration)
        raw = _encode(stable)
        with self._db.transaction() as con:
            states, _ = self._load(con, expected_head)
            require(stable["trial"] not in states and all(s.registration["identity"] != stable["identity"]
                                                          for s in states.values()), "CYCLE_ALREADY_REGISTERED")
            return _store_record(con, "cycle-registered", {"trial": stable["trial"]}, raw)

    def reserve(self, trial, member, phase, *, expected_head, acquisition=None):
        slot = {"member": member, "phase": phase}
        with self._db.transaction() as con:
            states, _ = self._load(con, expected_head)
            require(_is_digest(trial) and trial in states, "CYCLE_TRIAL")
            require(states[trial].next_slot() == slot, "CYCLE_ORDER")
            event = {"trial": trial, **slot}
            if acquisition is None:
                head = append_event(con, "cycle-reserved", event)
            else:
                raw = _encode(acquisition)
                states[trial].reserve(slot, expected_head, _decode(raw))
                head = _store_record(con, "cycle-reserved", event, raw)
        self._live[trial] = (os.getpid(), head)
        return head

    def finish(self, trial, member, phase, record, *, expected_head):
        return self._close(trial, member, phase, expected_head, record=record, interrupted=False)

    def recover(self, trial, member, phase, *, reason, expected_head, completed_at=None):
        require(type(reason) is str and reason.strip(), "CYCLE_REASON")
        require(completed_at is None or type(completed_at) is int and completed_at >= 0, "CYCLE_CLOCK")
        return self._close(trial, member, phase, expected_head, record=reason, interrupted=True,
                           completed_at=completed_at)

    def _close(self, trial, member, phase, expected_head, *, record, interrupted, completed_at=None):
        slot = {"member": member, "phase": phase}
        with self._db.transaction() as con:
            states, seals = self._load(con, expected_head)
            require(_is_digest(trial) and trial in states, "CYCLE_TRIAL")
            state = states[trial]
            require(state.pending == slot, "CYCLE_PENDING")
            if interrupted:
                seal = state.issue[member]["seal"] if phase == "assessment" else None
                record = {"status": "UNAVAILABLE", "verdict": "UNRESOLVED", "member": member, "seal": seal,
                          "failure": record, "pair": None, "reads": [], "interrupted": True}
                if state.acquisition is not None:
                    record.update(state.acquisition)
                if completed_at is not None:
                    record["completed_at"] = completed_at
            else:
                require(self._live.get(trial) == (os.getpid(), state.reservation), "CYCLE_RECOVERY_REQUIRED")
            raw = _encode(record)
            # Validate the exact immutable bytes committed, even for a mutable caller record.
            state.finish(slot, _decode(raw), seals)
            kind = "cycle-interrupted" if interrupted else "cycle-finished"
            head = _store_record(con, kind, {"trial": trial, **slot}, raw)
        self._live.pop(trial, None)
        return head

    def snapshot(self, trial, *, expected_head):
        """Private evaluator view. No authority follows from reading an old result."""
        with self._db.read_transaction() as con:
            states, _ = self._load(con, expected_head, retain=trial)
            require(_is_digest(trial) and trial in states, "CYCLE_TRIAL")
            state = states[trial]
            next_slot = state.next_slot()
            return {**state.registration, "head": expected_head, "pending": state.pending, "next": next_slot,
                    "complete": state.pending is None and next_slot is None,
                    "issue": state.issue, "assessment": state.assessment}
