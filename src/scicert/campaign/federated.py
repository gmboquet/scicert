"""Cross-client campaign registration and total recorder-scope accounting."""
from __future__ import annotations

from typing import Any

from .database import Database, append_event, audit_chain
from ..core.codec import canonical, raw_digest
from ..core.errors import require


class FederatedCampaign(Database):
    """Durable federation metadata; origin attestations are verified separately."""

    def __init__(self, path, campaign: str, protocol: str, law: str, procedure: str, family: str):
        super().__init__(path)
        for value in (campaign, protocol, law, procedure, family):
            require(type(value) is str and bool(value), "FEDERATED_IDENTITY")
        with self.transaction() as con:
            con.execute("CREATE TABLE IF NOT EXISTS federation (singleton INTEGER PRIMARY KEY CHECK(singleton=1), campaign TEXT, protocol TEXT, law TEXT, procedure TEXT, family TEXT, sealed INTEGER NOT NULL DEFAULT 0)")
            old = con.execute("SELECT campaign,protocol,law,procedure,family FROM federation").fetchone()
            if old is None:
                con.execute("INSERT INTO federation(campaign,protocol,law,procedure,family) VALUES (?,?,?,?,?)", (campaign, protocol, law, procedure, family))
                append_event(con, "federation-created", {"campaign": campaign, "protocol": protocol, "law": law, "procedure": procedure, "family": family})
            else:
                require(old == (campaign, protocol, law, procedure, family), "FEDERATION_METADATA_CONFLICT")
            con.execute("CREATE TABLE IF NOT EXISTS runs (request_id TEXT PRIMARY KEY, client TEXT, run_digest TEXT UNIQUE, registered_at INTEGER, status TEXT, outcome_digest TEXT, origin_digest TEXT, first_outcome_at INTEGER, diagnostic TEXT)")
            con.execute("CREATE TABLE IF NOT EXISTS recorders (recorder TEXT PRIMARY KEY, family TEXT, registered_at INTEGER)")
            con.execute("CREATE TABLE IF NOT EXISTS aliases (recorder TEXT, local_request_id TEXT, canonical_request_id TEXT, run_digest TEXT, registered_at INTEGER, PRIMARY KEY(recorder,local_request_id), UNIQUE(recorder,canonical_request_id), FOREIGN KEY(recorder) REFERENCES recorders(recorder), FOREIGN KEY(canonical_request_id) REFERENCES runs(request_id))")

    def _register(self, con, request_id: str, client: str, run_digest: str,
                  registered_at: int) -> str:
        require(not con.execute("SELECT sealed FROM federation").fetchone()[0], "CAMPAIGN_SEALED")
        old = con.execute("SELECT client,run_digest,registered_at FROM runs WHERE request_id=?", (request_id,)).fetchone()
        if old is not None:
            require(old == (client, run_digest, registered_at), "IDEMPOTENCY_CONFLICT")
            return "EXISTING"
        require(con.execute("SELECT 1 FROM runs WHERE run_digest=?", (run_digest,)).fetchone() is None, "DUPLICATE_REALIZED_RUN")
        con.execute("INSERT INTO runs(request_id,client,run_digest,registered_at,status) VALUES (?,?,?,?,'SCHEDULED')", (request_id, client, run_digest, registered_at))
        append_event(con, "run-registered", {"request_id": request_id, "client": client, "run_digest": run_digest, "registered_at": registered_at})
        return run_digest

    def register(self, request_id: str, client: str, run: dict[str, Any], registered_at: int) -> str:
        require(type(request_id) is str and request_id and type(client) is str and client, "REQUEST_IDENTITY")
        require(type(registered_at) is int and registered_at >= 0, "REGISTRATION_TIME")
        with self.transaction() as con:
            return self._register(con, request_id, client, raw_digest(canonical(run)), registered_at)

    def register_recorder(self, recorder: str, family: str, registered_at: int) -> str:
        require(type(recorder) is str and recorder and type(family) is str and family,
                "RECORDER_IDENTITY")
        require(type(registered_at) is int and registered_at >= 0, "REGISTRATION_TIME")
        with self.transaction() as con:
            require(not con.execute("SELECT sealed FROM federation").fetchone()[0], "CAMPAIGN_SEALED")
            require(family == self._identity(con, "family"), "RECORDER_FAMILY_MISMATCH")
            old = con.execute("SELECT family,registered_at FROM recorders WHERE recorder=?", (recorder,)).fetchone()
            if old is not None:
                require(old == (family, registered_at), "RECORDER_IDENTITY_CONFLICT")
                return "EXISTING"
            con.execute("INSERT INTO recorders VALUES (?,?,?)", (recorder, family, registered_at))
            append_event(con, "recorder-registered", {"recorder": recorder, "family": family, "registered_at": registered_at})
            return recorder

    def _alias(self, con, canonical_request_id: str, recorder: str,
               local_request_id: str, registered_at: int) -> str:
        require(not con.execute("SELECT sealed FROM federation").fetchone()[0], "CAMPAIGN_SEALED")
        require(con.execute("SELECT 1 FROM recorders WHERE recorder=?", (recorder,)).fetchone() is not None,
                "UNREGISTERED_RECORDER")
        source = con.execute("SELECT client,run_digest,registered_at,status FROM runs WHERE request_id=?", (canonical_request_id,)).fetchone()
        require(source is not None, "UNREGISTERED_RUN")
        require(con.execute("SELECT 1 FROM recorders WHERE recorder=?", (source[0],)).fetchone() is not None,
                "UNREGISTERED_SOURCE_RECORDER")
        require(registered_at >= source[2], "ALIAS_CHRONOLOGY")
        old = con.execute("SELECT canonical_request_id,run_digest,registered_at FROM aliases WHERE recorder=? AND local_request_id=?", (recorder, local_request_id)).fetchone()
        expected = (canonical_request_id, source[1], registered_at)
        if old is not None:
            require(old == expected, "ALIAS_IDENTITY_CONFLICT")
            return "EXISTING"
        require(source[3] == "SCHEDULED", "POST_OUTCOME_ALIAS")
        require(con.execute("SELECT 1 FROM aliases WHERE recorder=? AND canonical_request_id=?", (recorder, canonical_request_id)).fetchone() is None,
                "ALIAS_REASSIGNMENT")
        con.execute("INSERT INTO aliases VALUES (?,?,?,?,?)", (recorder, local_request_id, *expected))
        append_event(con, "run-alias-registered", {"recorder": recorder, "local_request_id": local_request_id, "canonical_request_id": canonical_request_id, "run_digest": source[1], "registered_at": registered_at})
        return source[1]

    def register_alias(self, canonical_request_id: str, recorder: str,
                       local_request_id: str, registered_at: int) -> str:
        for value in (canonical_request_id, recorder, local_request_id):
            require(type(value) is str and bool(value), "ALIAS_IDENTITY")
        require(type(registered_at) is int and registered_at >= 0, "REGISTRATION_TIME")
        with self.transaction() as con:
            return self._alias(con, canonical_request_id, recorder, local_request_id, registered_at)

    def register_recorder_run(self, canonical_request_id: str, recorder: str,
                              local_request_id: str, run: dict[str, Any],
                              registered_at: int) -> str:
        """Atomically register a canonical run and its recorder-local alias."""
        for value in (canonical_request_id, recorder, local_request_id):
            require(type(value) is str and bool(value), "ALIAS_IDENTITY")
        require(type(registered_at) is int and registered_at >= 0, "REGISTRATION_TIME")
        run_digest = raw_digest(canonical(run))
        with self.transaction() as con:
            require(con.execute("SELECT 1 FROM recorders WHERE recorder=?", (recorder,)).fetchone() is not None,
                    "UNREGISTERED_RECORDER")
            self._register(con, canonical_request_id, recorder, run_digest, registered_at)
            return self._alias(con, canonical_request_id, recorder, local_request_id, registered_at)

    def record_alias_outcome(self, recorder: str, local_request_id: str,
                             run: dict[str, Any], outcome: dict[str, Any],
                             first_outcome_at: int) -> str:
        require(type(first_outcome_at) is int and first_outcome_at >= 0, "OUTCOME_TIME")
        with self.connect() as con:
            row = con.execute("SELECT canonical_request_id,registered_at FROM aliases WHERE recorder=? AND local_request_id=?", (recorder, local_request_id)).fetchone()
            require(row is not None, "UNREGISTERED_ALIAS")
        require(row[1] <= first_outcome_at, "POST_OUTCOME_ALIAS")
        return self.record_outcome(row[0], run, outcome, first_outcome_at)

    @staticmethod
    def _recorded_outcome_status(outcome: dict[str, Any]) -> str:
        require(type(outcome) is dict and outcome.get("status") in
                ("COMPLETED", "FAILED", "ABORTED"), "OUTCOME_STATUS")
        origin = outcome.get("origin_digest")
        origin_valid = (
            type(origin) is str and len(origin) == 71 and origin.startswith("sha256:")
            and all(character in "0123456789abcdef" for character in origin[7:])
        )
        status = outcome["status"] if origin_valid else "UNKNOWN"
        if status == "FAILED":
            diagnostic = outcome.get("diagnostic")
            require(type(diagnostic) is str and bool(diagnostic), "FAILURE_DIAGNOSTIC")
        return status

    def record_outcome(self, request_id: str, run: dict[str, Any], outcome: dict[str, Any], first_outcome_at: int) -> str:
        require(type(first_outcome_at) is int and first_outcome_at >= 0, "OUTCOME_TIME")
        run_digest = raw_digest(canonical(run))
        outcome_digest = raw_digest(canonical(outcome))
        with self.transaction() as con:
            row = con.execute(
                "SELECT run_digest,registered_at,status,outcome_digest,first_outcome_at FROM runs WHERE request_id=?",
                (request_id,),
            ).fetchone()
            require(row is not None, "UNREGISTERED_RUN")
            require(row[0] == run_digest, "RUN_IDENTITY_REPLACEMENT")
            require(row[1] <= first_outcome_at, "POST_OUTCOME_REGISTRATION")
            if row[2] != "SCHEDULED":
                require(row[3:] == (outcome_digest, first_outcome_at), "IDEMPOTENCY_CONFLICT")
                return "EXISTING"
            require(con.execute(
                "SELECT 1 FROM aliases WHERE canonical_request_id=? AND registered_at>? LIMIT 1",
                (request_id, first_outcome_at),
            ).fetchone() is None, "POST_OUTCOME_ALIAS")
            status = self._recorded_outcome_status(outcome)
            origin = outcome.get("origin_digest")
            diagnostic = outcome.get("diagnostic")
            require(outcome.get("law") == self._identity(con, "law") and outcome.get("procedure") == self._identity(con, "procedure"), "LAW_PROCEDURE_MISMATCH")
            con.execute("UPDATE runs SET status=?,outcome_digest=?,origin_digest=?,first_outcome_at=?,diagnostic=? WHERE request_id=?", (status, outcome_digest, origin, first_outcome_at, diagnostic, request_id))
            append_event(con, "outcome-recorded", {"request_id": request_id, "run_digest": run_digest, "outcome_digest": outcome_digest, "status": status})
            return status

    @staticmethod
    def _identity(con, column: str) -> str:
        require(column in {"law", "procedure", "family"}, "FEDERATED_IDENTITY")
        return con.execute(f"SELECT {column} FROM federation").fetchone()[0]

    def seal(self, recorder_head: str, scope_complete: bool) -> str:
        require(type(scope_complete) is bool, "SCOPE_COMPLETENESS_PREMISE")
        with self.transaction() as con:
            if con.execute("SELECT sealed FROM federation").fetchone()[0]:
                return "EXISTING"
            count = con.execute("SELECT count(*) FROM runs WHERE status='SCHEDULED'").fetchone()[0]
            require(count == 0, "INCOMPLETE_RECORDER_SCOPE")
            require(audit_chain(con)["head"] == recorder_head, "RECORDER_HEAD")
            if not scope_complete:
                return "OPEN"
            con.execute("UPDATE federation SET sealed=1")
            append_event(con, "federation-sealed", {"status": "SEALED", "global_hidden_study_completeness": False})
            return "SEALED"

    def summary(self) -> dict[str, Any]:
        with self.read_transaction() as con:
            rows = con.execute("SELECT status,count(*) FROM runs GROUP BY status").fetchall()
            recorders = con.execute("SELECT count(*) FROM recorders").fetchone()[0]
            aliases = con.execute("SELECT count(*) FROM aliases").fetchone()[0]
            return {
                "outcomes": dict(rows),
                "accounted": sum(count for _, count in rows),
                "recorders": recorders,
                "aliases": aliases,
                "audit": audit_chain(con),
                "cross_recorder_completeness": "DECLARED_SCOPE_ONLY",
                "global_hidden_study_completeness": False,
                "qualification_status": "NOT_QUALIFIED",
            }
