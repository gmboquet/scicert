"""Durable host-anchored method/profile registry history.

Signed admission evidence and exact artifact bytes are replayed on reopen.
Every transition is in one SQLite transaction. A nonempty reopen requires the
host's last acknowledged head and fresh current trust; a valid old prefix alone
cannot establish that newer admissions or lifecycle decisions were not lost.

This is local governance persistence only. It does not establish external
chronology, production admission, deployment, or scientific qualification.
"""
from __future__ import annotations

from contextlib import contextmanager
from copy import deepcopy
from pathlib import Path
import re
import sqlite3
from typing import Any

from .codec import canonical, decode, raw_digest
from .errors import VerificationError, require
from .method_governance import MethodRegistry, UnifiedAdmissionRegistry
from .profile_registry import ProfileRegistry
from ..policy.trust_snapshot import TrustSnapshot


_FORMAT = "scicert-authenticated-registry-store/0.1"
_PREVIOUS_FORMAT = "scicert-authenticated-registry-store/0.0"
_EVENT_FORMAT = "scicert-authenticated-registry-event/0.1"
_EVENT_FIELDS = {
    "format", "store", "sequence", "previous", "kind", "record",
    "attestation", "artifacts", "attachments",
}
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
_SIGNED_KINDS = {"METHOD_ADMITTED", "PROFILE_ADMITTED", "BINDING_ADMITTED"}
_KINDS = _SIGNED_KINDS | {
    "METHOD_DEPRECATED", "PROFILE_DEPRECATED", "METHOD_ADVISORY_RECORDED",
}
_RECORD_FIELDS = {
    "METHOD_ADMITTED": {"charter", "trust", "now", "max_age"},
    "PROFILE_ADMITTED": {"manifest", "trust", "now", "max_age"},
    "BINDING_ADMITTED": {"declaration", "trust", "now", "max_age"},
    "METHOD_DEPRECATED": {"identity", "successor", "reason", "recorded_at"},
    "PROFILE_DEPRECATED": {"identity", "successor", "reason", "recorded_at"},
    "METHOD_ADVISORY_RECORDED": {"identity", "trust", "now", "max_age"},
}


def _digest(value: Any, code: str) -> str:
    require(type(value) is str and _DIGEST.fullmatch(value) is not None, code)
    return value


def _trust_data(trust: TrustSnapshot) -> dict[str, Any]:
    return {
        "as_of": trust.as_of,
        "expires_at": trust.expires_at,
        "issuers": trust.issuers,
        "withdrawn": sorted(trust.withdrawn),
        "advisories": sorted(trust.advisories),
    }


def _restore_trust(value: dict[str, Any]) -> TrustSnapshot:
    require(type(value) is dict and set(value) == {
        "as_of", "expires_at", "issuers", "withdrawn", "advisories",
    }, "REGISTRY_TRUST_FIELDS")
    return TrustSnapshot(
        value["as_of"], value["expires_at"], value["issuers"],
        withdrawn=value["withdrawn"], advisories=value["advisories"],
    )


def registry_event_identity(body: dict[str, Any]) -> str:
    require(type(body) is dict and set(body) == _EVENT_FIELDS, "REGISTRY_EVENT_FIELDS")
    return raw_digest(canonical(body))


class RegistryHistory:
    """SQLite-backed evidence chain; only committed heads are acknowledged."""

    def __init__(
        self, path, *, store: str, expected_head: str | None = None, migrate: bool = False, read_only: bool = False,
    ) -> None:
        self.path = str(path)
        self.store = _digest(store, "REGISTRY_STORE_IDENTITY")
        require(type(migrate) is bool, "REGISTRY_MIGRATION_FLAG")
        require(type(read_only) is bool and not (read_only and migrate), "REGISTRY_ACCESS_MODE")
        self._read_only = read_only
        self._head: str | None = None
        self._broken = False
        self._migration_pending = False
        self.interruption = lambda phase, event: None
        if expected_head is not None:
            _digest(expected_head, "EXPECTED_REGISTRY_HEAD")
        if not read_only:
            Path(path).parent.mkdir(parents=True, exist_ok=True)
            self._initialize(migrate)
        with self.connect() as con:
            records = self._verify_chain(con)
        actual = records[-1]["event"] if records else None
        require(not records or expected_head is not None, "EXPECTED_REGISTRY_HEAD_REQUIRED")
        require(expected_head is None or actual == expected_head, "REGISTRY_HEAD_MISMATCH")
        self._head = actual

    def connect(self):
        if self._read_only:
            uri = Path(self.path).resolve(strict=True).as_uri() + "?mode=ro"
            return sqlite3.connect(uri, uri=True, timeout=30, isolation_level=None)
        con = sqlite3.connect(self.path, timeout=30, isolation_level=None)
        con.execute("PRAGMA foreign_keys=ON")
        con.execute("PRAGMA synchronous=FULL")
        return con

    @contextmanager
    def transaction(self):
        require(not self._read_only, "REGISTRY_READ_ONLY")
        con = self.connect()
        try:
            con.execute("BEGIN IMMEDIATE")
            yield con
            con.commit()
        except BaseException:
            con.rollback()
            raise
        finally:
            con.close()

    def _initialize(self, migrate: bool) -> None:
        with self.transaction() as con:
            con.execute(
                "CREATE TABLE IF NOT EXISTS registry_metadata ("
                "singleton INTEGER PRIMARY KEY CHECK(singleton=1), format TEXT, store TEXT)"
            )
            con.execute(
                "CREATE TABLE IF NOT EXISTS registry_events ("
                "sequence INTEGER PRIMARY KEY, previous TEXT, event TEXT UNIQUE, "
                "kind TEXT, body BLOB, attestation BLOB)"
            )
            con.execute(
                "CREATE TABLE IF NOT EXISTS registry_evidence ("
                "event TEXT, role TEXT, identity TEXT, raw BLOB, "
                "PRIMARY KEY(event,role,identity), "
                "FOREIGN KEY(event) REFERENCES registry_events(event) ON DELETE CASCADE)"
            )
            row = con.execute(
                "SELECT format,store FROM registry_metadata WHERE singleton=1"
            ).fetchone()
            if row is None:
                con.execute("INSERT INTO registry_metadata VALUES (1,?,?)", (_FORMAT, self.store))
                row = (_FORMAT, self.store)
            if row[0] == _PREVIOUS_FORMAT:
                require(migrate, "REGISTRY_MIGRATION_REQUIRED")
                self._migration_pending = True
                row = (_FORMAT, row[1])
            require(row == (_FORMAT, self.store), "REGISTRY_STORE_MISMATCH")

    @staticmethod
    def _evidence(con, event: str) -> dict[str, dict[str, bytes]]:
        evidence = {"artifact": {}, "attachment": {}}
        rows = con.execute(
            "SELECT role,identity,raw FROM registry_evidence WHERE event=?", (event,),
        ).fetchall()
        for role, identity, raw in rows:
            require(role in evidence and type(raw) is bytes, "REGISTRY_HISTORY_CORRUPTION")
            _digest(identity, "REGISTRY_HISTORY_CORRUPTION")
            require(raw_digest(raw) == identity, "REGISTRY_HISTORY_CORRUPTION")
            evidence[role][identity] = raw
        return evidence

    def _decode_record(self, con, row) -> dict[str, Any]:
        sequence, previous, event, kind, raw_body, raw_attestation = row
        body = decode(raw_body)
        require(type(body) is dict and set(body) == _EVENT_FIELDS and
                body["format"] == _EVENT_FORMAT and body["store"] == self.store and
                body["kind"] == kind and kind in _KINDS and
                type(body["record"]) is dict and
                set(body["record"]) == _RECORD_FIELDS[kind] and
                type(body["sequence"]) is int and body["sequence"] == sequence and
                body["previous"] == previous and registry_event_identity(body) == event,
                "REGISTRY_HISTORY_CORRUPTION")
        evidence = self._evidence(con, event)
        require(body["artifacts"] == sorted(evidence["artifact"]) and
                body["attachments"] == sorted(evidence["attachment"]),
                "REGISTRY_HISTORY_CORRUPTION")
        attestation = None
        if kind in _SIGNED_KINDS:
            require(type(raw_attestation) is bytes, "REGISTRY_HISTORY_CORRUPTION")
            attestation = decode(raw_attestation)
            require(body["attestation"] == raw_digest(canonical(attestation)),
                    "REGISTRY_HISTORY_CORRUPTION")
        else:
            require(raw_attestation is None and body["attestation"] is None and
                    not body["artifacts"] and not body["attachments"],
                    "REGISTRY_HISTORY_CORRUPTION")
        return {
            "event": event, "body": body, "attestation": attestation,
            "artifacts": evidence["artifact"], "attachments": evidence["attachment"],
        }

    def _verify_chain(self, con) -> list[dict[str, Any]]:
        metadata = con.execute(
            "SELECT format,store FROM registry_metadata WHERE singleton=1"
        ).fetchone()
        expected_format = _PREVIOUS_FORMAT if self._migration_pending else _FORMAT
        require(metadata == (expected_format, self.store), "REGISTRY_STORE_MISMATCH")
        rows = con.execute(
            "SELECT sequence,previous,event,kind,body,attestation "
            "FROM registry_events ORDER BY sequence"
        ).fetchall()
        records = []
        previous = None
        for expected, row in enumerate(rows, 1):
            try:
                record = self._decode_record(con, row)
                require(record["body"]["sequence"] == expected and
                        record["body"]["previous"] == previous,
                        "REGISTRY_HISTORY_CORRUPTION")
            except (VerificationError, KeyError, TypeError, ValueError) as error:
                raise VerificationError("REGISTRY_HISTORY_CORRUPTION") from error
            records.append(record)
            previous = record["event"]
        return records

    def complete_migration(self) -> None:
        """Publish a requested migration only after replay and current-trust checks."""
        if not self._migration_pending:
            return
        with self.transaction() as con:
            self._current_records(con)
            con.execute(
                "UPDATE registry_metadata SET format=? WHERE singleton=1", (_FORMAT,),
            )
        self._migration_pending = False

    def _current_records(self, con) -> list[dict[str, Any]]:
        require(not self._broken, "REGISTRY_REOPEN_REQUIRED")
        records = self._verify_chain(con)
        actual = records[-1]["event"] if records else None
        require(actual == self._head, "REGISTRY_HEAD_MISMATCH")
        return records

    def check_current(self) -> None:
        """Reject stale open instances after another writer commits a newer head."""
        require(not self._broken, "REGISTRY_REOPEN_REQUIRED")
        with self.connect() as con:
            row = con.execute(
                "SELECT event FROM registry_events ORDER BY sequence DESC LIMIT 1"
            ).fetchone()
        actual = row[0] if row is not None else None
        require(actual == self._head, "REGISTRY_HEAD_MISMATCH")

    def append(
        self, kind: str, record: dict[str, Any], attestation: dict[str, Any] | None,
        attachments: dict[str, bytes], artifacts: dict[str, bytes],
    ) -> str:
        require(kind in _KINDS and type(record) is dict and
                set(record) == _RECORD_FIELDS[kind], "REGISTRY_EVENT_RECORD")
        require((attestation is not None) == (kind in _SIGNED_KINDS),
                "REGISTRY_EVENT_EVIDENCE")
        attestation_identity = (
            raw_digest(canonical(attestation)) if attestation is not None else None
        )
        with self.transaction() as con:
            records = self._current_records(con)
            previous = records[-1]["event"] if records else None
            body = {
                "format": _EVENT_FORMAT,
                "store": self.store,
                "sequence": len(records) + 1,
                "previous": previous,
                "kind": kind,
                "record": deepcopy(record),
                "attestation": attestation_identity,
                "artifacts": sorted(artifacts),
                "attachments": sorted(attachments),
            }
            event = registry_event_identity(body)
            con.execute(
                "INSERT INTO registry_events VALUES (?,?,?,?,?,?)",
                (body["sequence"], previous, event, kind, canonical(body),
                 canonical(attestation) if attestation is not None else None),
            )
            for role, values in (("artifact", artifacts), ("attachment", attachments)):
                for identity, raw in values.items():
                    _digest(identity, "REGISTRY_EVIDENCE_IDENTITY")
                    require(type(raw) is bytes and raw_digest(raw) == identity,
                            "REGISTRY_EVIDENCE_IDENTITY")
                    con.execute(
                        "INSERT INTO registry_evidence VALUES (?,?,?,?)",
                        (event, role, identity, raw),
                    )
            self.interruption("before-commit", event)
        self._head = event
        try:
            self.interruption("after-commit", event)
        except BaseException:
            self._broken = True
            raise
        return event

    def append_and_adopt(
        self, kind: str, record: dict[str, Any], attestation: dict[str, Any] | None,
        attachments: dict[str, bytes], artifacts: dict[str, bytes], adopt,
    ) -> None:
        """Do not leave stale in-memory authority usable after a durable commit."""
        previous = self._head
        try:
            event = self.append(kind, record, attestation, attachments, artifacts)
            self.interruption("before-adoption", event)
            adopt()
        except BaseException:
            if self._head != previous:
                self._broken = True
            raise

    @property
    def head(self) -> str | None:
        return self._head

    def history(self) -> list[dict[str, Any]]:
        with self.connect() as con:
            records = self._current_records(con)
        return deepcopy(records)


class _PersistentMethodRegistry(MethodRegistry):
    def __init__(self, history: RegistryHistory) -> None:
        super().__init__()
        self._history = history

    def _retained(self, identity: str):
        self._history.check_current()
        return MethodRegistry._retained(self, identity)

    def _working(self) -> MethodRegistry:
        self._history.check_current()
        working = MethodRegistry()
        for name in ("_releases", "_names", "_versions", "_deprecated", "_advisories"):
            setattr(working, name, deepcopy(getattr(self, name)))
        return working

    def _adopt(self, working: MethodRegistry) -> None:
        for name in ("_releases", "_names", "_versions", "_deprecated", "_advisories"):
            setattr(self, name, getattr(working, name))

    def admit(self, charter, attestation, attachments, artifacts, trust, *, now, max_age):
        attestation = deepcopy(attestation)
        attachments = dict(attachments)
        artifacts = artifacts.copy() if type(artifacts) is dict else artifacts
        working = self._working()
        admitted = MethodRegistry.admit(
            working, charter, attestation, attachments, artifacts, trust,
            now=now, max_age=max_age,
        )
        if admitted.identity in self._releases:
            return admitted
        self._history.append_and_adopt(
            "METHOD_ADMITTED",
            {"charter": admitted.charter, "trust": _trust_data(trust),
             "now": now, "max_age": max_age},
            attestation, attachments, artifacts, lambda: self._adopt(working),
        )
        return admitted

    def deprecate(self, identity, *, successor, reason, recorded_at):
        working = self._working()
        record = MethodRegistry.deprecate(
            working, identity, successor=successor, reason=reason, recorded_at=recorded_at,
        )
        if identity in self._deprecated:
            return record
        self._history.append_and_adopt(
            "METHOD_DEPRECATED", {
                "identity": identity, "successor": successor,
                "reason": reason, "recorded_at": recorded_at,
            }, None, {}, {}, lambda: self._adopt(working),
        )
        return record

    def record_advisory(self, identity, trust, *, now, max_age):
        working = self._working()
        record = MethodRegistry.record_advisory(
            working, identity, trust, now=now, max_age=max_age,
        )
        if record in self._advisories.get(identity, []):
            return record
        self._history.append_and_adopt(
            "METHOD_ADVISORY_RECORDED",
            {"identity": identity, "trust": _trust_data(trust),
             "now": now, "max_age": max_age}, None, {}, {},
            lambda: self._adopt(working),
        )
        return record


class _PersistentProfileRegistry(ProfileRegistry):
    def __init__(self, history: RegistryHistory) -> None:
        super().__init__()
        self._history = history

    def _retained(self, identity: str):
        self._history.check_current()
        return ProfileRegistry._retained(self, identity)

    def _working(self) -> ProfileRegistry:
        self._history.check_current()
        working = ProfileRegistry()
        for name in ("_profiles", "_names", "_versions", "_deprecated"):
            setattr(working, name, deepcopy(getattr(self, name)))
        return working

    def _adopt(self, working: ProfileRegistry) -> None:
        for name in ("_profiles", "_names", "_versions", "_deprecated"):
            setattr(self, name, getattr(working, name))

    def admit(self, manifest, attestation, attachments, artifacts, trust, *, now, max_age):
        attestation = deepcopy(attestation)
        attachments = dict(attachments)
        artifacts = artifacts.copy() if type(artifacts) is dict else artifacts
        working = self._working()
        admitted = ProfileRegistry.admit(
            working, manifest, attestation, attachments, artifacts, trust,
            now=now, max_age=max_age,
        )
        if admitted.identity in self._profiles:
            return admitted
        self._history.append_and_adopt(
            "PROFILE_ADMITTED",
            {"manifest": admitted.manifest, "trust": _trust_data(trust),
             "now": now, "max_age": max_age},
            attestation, attachments, artifacts, lambda: self._adopt(working),
        )
        return admitted

    def deprecate(self, identity, *, successor, reason, recorded_at):
        working = self._working()
        record = ProfileRegistry.deprecate(
            working, identity, successor=successor, reason=reason, recorded_at=recorded_at,
        )
        if identity in self._deprecated:
            return record
        self._history.append_and_adopt(
            "PROFILE_DEPRECATED", {
                "identity": identity, "successor": successor,
                "reason": reason, "recorded_at": recorded_at,
            }, None, {}, {}, lambda: self._adopt(working),
        )
        return record


class PersistentUnifiedAdmissionRegistry(UnifiedAdmissionRegistry):
    """Unified registry with atomic durable admissions and lifecycle history."""

    def __init__(
        self, path, *, store: str, expected_head: str | None = None,
        trust: TrustSnapshot | None = None, now: int | None = None,
        max_age: int | None = None, migrate: bool = False, read_only: bool = False,
    ) -> None:
        history = RegistryHistory(
            path, store=store, expected_head=expected_head, migrate=migrate, read_only=read_only,
        )
        methods = _PersistentMethodRegistry(history)
        profiles = _PersistentProfileRegistry(history)
        super().__init__(methods, profiles)
        self._history = history
        history.interruption = self._interruption
        with history.connect() as con:
            records = history._verify_chain(con)
        try:
            for record in records:
                self._replay(record)
        except (VerificationError, KeyError, TypeError, ValueError) as error:
            raise VerificationError("REGISTRY_HISTORY_CORRUPTION") from error
        if records:
            require(trust is not None and now is not None and max_age is not None,
                    "CURRENT_REGISTRY_TRUST_REQUIRED")
        if trust is not None or now is not None or max_age is not None:
            require(trust is not None and now is not None and max_age is not None,
                    "CURRENT_REGISTRY_TRUST_REQUIRED")
            self.recheck_current_trust(trust, now=now, max_age=max_age)
        history.complete_migration()

    def _retained(self, identity: str):
        self._history.check_current()
        return UnifiedAdmissionRegistry._retained(self, identity)

    @staticmethod
    def _interruption(phase: str, event: str) -> None:
        """Test-only subclasses may interrupt immediately around durable commit."""

    def _replay(self, record: dict[str, Any]) -> None:
        body = record["body"]
        kind = body["kind"]
        value = body["record"]
        if kind in _SIGNED_KINDS:
            trust = _restore_trust(value["trust"])
        if kind == "METHOD_ADMITTED":
            MethodRegistry.admit(
                self.methods, value["charter"], record["attestation"],
                record["attachments"], record["artifacts"], trust,
                now=value["now"], max_age=value["max_age"],
            )
        elif kind == "PROFILE_ADMITTED":
            ProfileRegistry.admit(
                self.profiles, value["manifest"], record["attestation"],
                record["attachments"], record["artifacts"], trust,
                now=value["now"], max_age=value["max_age"],
            )
        elif kind == "BINDING_ADMITTED":
            UnifiedAdmissionRegistry.bind(
                self, value["declaration"], record["attestation"],
                record["attachments"], trust, now=value["now"], max_age=value["max_age"],
            )
        elif kind == "METHOD_DEPRECATED":
            MethodRegistry.deprecate(
                self.methods, value["identity"], successor=value["successor"],
                reason=value["reason"], recorded_at=value["recorded_at"],
            )
        elif kind == "PROFILE_DEPRECATED":
            ProfileRegistry.deprecate(
                self.profiles, value["identity"], successor=value["successor"],
                reason=value["reason"], recorded_at=value["recorded_at"],
            )
        else:
            require(kind == "METHOD_ADVISORY_RECORDED", "REGISTRY_HISTORY_CORRUPTION")
            trust = _restore_trust(value["trust"])
            MethodRegistry.record_advisory(
                self.methods, value["identity"], trust,
                now=value["now"], max_age=value["max_age"],
            )

    @property
    def history_head(self) -> str | None:
        return self._history.head

    def history(self) -> list[dict[str, Any]]:
        return self._history.history()

    def bind(self, declaration, attestation, attachments, trust, *, now, max_age):
        attestation = deepcopy(attestation)
        attachments = dict(attachments)
        working = UnifiedAdmissionRegistry(self.methods, self.profiles)
        working._bindings = deepcopy(self._bindings)
        working._pairs = deepcopy(self._pairs)
        binding = UnifiedAdmissionRegistry.bind(
            working, declaration, attestation, attachments, trust, now=now, max_age=max_age,
        )
        if binding.identity in self._bindings:
            return binding

        def adopt() -> None:
            self._bindings = working._bindings
            self._pairs = working._pairs

        self._history.append_and_adopt(
            "BINDING_ADMITTED",
            {"declaration": binding.declaration, "trust": _trust_data(trust),
             "now": now, "max_age": max_age}, attestation, attachments, {}, adopt,
        )
        return binding

    def recheck_current_trust(
        self, trust: TrustSnapshot, *, now: int, max_age: int,
    ) -> None:
        """Re-evaluate retained state without turning withdrawal into history loss."""
        require(type(trust) is TrustSnapshot, "HOST_TRUST_SNAPSHOT")
        require(trust.fresh(now, max_age), "STALE_TRUST_SNAPSHOT")
        bound_methods: set[str] = set()
        bound_profiles: set[str] = set()
        for binding in self._bindings.values():
            declaration = binding.declaration
            bound_methods.add(declaration["method"])
            pending = [declaration["profile"]]
            while pending:
                current = pending.pop()
                if current in bound_profiles:
                    continue
                bound_profiles.add(current)
                pending.extend(self.profiles._retained(current).manifest["dependencies"])
        for identity in self.methods._releases:
            if (identity not in bound_methods and identity not in trust.withdrawn and
                    identity not in self.methods._deprecated):
                try:
                    MethodRegistry.require_active(self.methods, identity, trust)
                except VerificationError as error:
                    if error.code not in {"WITHDRAWN_METHOD_ARTIFACT", "WITHDRAWN_METHOD_REVIEW"}:
                        raise
        for identity in self.profiles._profiles:
            if (identity in bound_profiles or identity in trust.withdrawn or
                    identity in self.profiles._deprecated):
                continue
            try:
                ProfileRegistry.require_active(self.profiles, identity, trust)
            except VerificationError as error:
                if error.code not in {
                    "WITHDRAWN_PROFILE", "PROFILE_DEPRECATED",
                    "WITHDRAWN_PROFILE_ARTIFACT", "WITHDRAWN_PROFILE_REVIEW",
                }:
                    raise
        for identity in self._bindings:
            UnifiedAdmissionRegistry.effective_lifecycle(
                self, identity, trust, now=now, max_age=max_age,
            )
