"""Immutable development originals plus a single-writer, restartable revision history."""
from __future__ import annotations

from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..language.v1.compiler import canonical, decode_json
from .database import Database, append_event, audit_chain


class RevisionHistory(Database):
    """The host keeps the latest acknowledged head separately from this store."""

    def __init__(self, path, study, *, originals, expected_head=None):
        super().__init__(path)
        with self.transaction() as con:
            con.execute("CREATE TABLE IF NOT EXISTS originals (pin TEXT PRIMARY KEY, raw BLOB NOT NULL)")
            exists = con.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='audit'").fetchone()
            if not exists:
                require(expected_head is None, "REVISION_ROLLBACK")
                self._write(con, "study", study, originals)
            self.head = audit_chain(con)["head"]
            require(expected_head is None or expected_head == self.head, "REVISION_ROLLBACK")
        first = self.events()[0]
        require(first["kind"] == "study" and first["body"] == study, "REVISION_STUDY_CHANGED")

    @staticmethod
    def _read(con, pin):
        row = con.execute("SELECT raw FROM originals WHERE pin=?", (pin,)).fetchone()
        require(row and raw_digest(row[0]) == pin, "REVISION_ORIGINAL")
        return row[0]

    @staticmethod
    def _write(con, kind, body, originals):
        raw = canonical(body)
        for material in (*originals, raw):
            con.execute("INSERT OR IGNORE INTO originals VALUES(?,?)", (raw_digest(material), material))
        return append_event(con, kind, {"record": raw_digest(raw),
                                       "originals": [raw_digest(item) for item in originals]})

    def append(self, kind, body, *originals):
        with self.transaction() as con:
            require(audit_chain(con)["head"] == self.head, "REVISION_STALE_WRITER")
            key = self._write(con, kind, body, originals)
        self.head = key
        return key

    def original(self, pin):
        with self.read_transaction() as con:
            return self._read(con, pin)

    def events(self):
        with self.read_transaction() as con:
            require(audit_chain(con)["head"] == self.head, "REVISION_STALE_WRITER")
            rows = []
            for kind, payload, key in con.execute("SELECT kind,payload,digest FROM audit ORDER BY seq"):
                entry = decode(payload)
                for pin in entry["originals"]:
                    self._read(con, pin)
                rows.append({"kind": kind, "id": key, "body": decode_json(self._read(con, entry["record"]))})
            return rows
