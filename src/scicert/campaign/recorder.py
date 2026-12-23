"""Authenticated recorder enrollment and persistent local-head reuse protection.

Signed recorder heads authenticate recorder-local sequence and alias bindings;
they do not externally anchor timestamps or resolve Byzantine recorders.  A host
must retain the latest acknowledged head to detect substitution of an older,
otherwise valid database snapshot.
"""
from __future__ import annotations

from copy import deepcopy
import re
from typing import Any

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey

from .database import audit_chain
from .federated import FederatedCampaign
from ..core.budget import Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..evidence.attestations import verify_attestation
from ..policy.trust_snapshot import TrustSnapshot


_HEAD_DOMAIN = b"scicert-recorder-local-head/0.1\0"
_ENROLLMENT_FIELDS = {"format", "campaign", "recorder", "family", "public_key"}
_HEAD_FIELDS = {
    "format", "campaign", "recorder", "family", "kind", "sequence", "previous",
    "canonical_request_id", "local_request_id", "run_digest", "registered_at",
}
_SCOPE_FIELDS = ("campaign", "protocol", "law", "procedure", "family")
_ALIAS_FIELDS = ("recorder", "local_request_id", "canonical_request_id", "run_digest", "registered_at")
_ROSTER_FORMAT = "scicert-recorder-roster/1"
_REGISTRATION_ANCHOR = "scicert-recorder-registration-anchor/1"
_TERMINAL_ANCHOR = "scicert-recorder-terminal-anchor/1"
_TOTAL_FALLBACK = "scicert-recorder-total-fallback/1"


def recorder_enrollment_identity(declaration: dict[str, Any]) -> str:
    require(type(declaration) is dict and set(declaration) == _ENROLLMENT_FIELDS,
            "RECORDER_ENROLLMENT_FIELDS")
    require(declaration["format"] == "scicert-recorder-enrollment/0.1",
            "RECORDER_ENROLLMENT_FORMAT")
    for key in ("campaign", "recorder", "family"):
        require(type(declaration[key]) is str and bool(declaration[key]),
                "RECORDER_ENROLLMENT_IDENTITY")
    require(type(declaration["public_key"]) is str and
            re.fullmatch(r"[0-9a-f]{64}", declaration["public_key"]) is not None,
            "RECORDER_PUBLIC_KEY")
    return raw_digest(canonical(declaration))


def recorder_head_identity(body: dict[str, Any]) -> str:
    require(type(body) is dict and set(body) == _HEAD_FIELDS, "RECORDER_HEAD_FIELDS")
    return raw_digest(canonical(body))


def recorder_head_message(body: dict[str, Any]) -> bytes:
    """Return the domain-separated bytes a recorder signs for one local head."""
    return _HEAD_DOMAIN + canonical(body)


def _head_audit_payload(record):
    body = record["body"]
    return {"head": record["head"], **{key: body[key] for key in (
        "recorder", "sequence", "previous", "kind", "canonical_request_id", "local_request_id", "run_digest",
    )}}


def _sha256(value: Any, code: str) -> None:
    require(type(value) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", value) is not None,
            code)


class AuthenticatedRecorderCampaign(FederatedCampaign):
    """Strict recorder consumer sharing the durable federation schema."""

    def __init__(self, path, campaign: str, protocol: str, law: str, procedure: str, family: str):
        super().__init__(path, campaign, protocol, law, procedure, family)
        with self.transaction() as con:
            con.execute(
                "CREATE TABLE IF NOT EXISTS recorder_enrollments ("
                "recorder TEXT PRIMARY KEY, enrollment TEXT UNIQUE, declaration BLOB, "
                "public_key TEXT, attestation BLOB, review_payload BLOB, review_signature BLOB)"
            )
            con.execute(
                "CREATE TABLE IF NOT EXISTS recorder_head_history ("
                "recorder TEXT, sequence INTEGER, head TEXT, body BLOB, signature TEXT, "
                "PRIMARY KEY(recorder,sequence), UNIQUE(recorder,head))"
            )

    @staticmethod
    def _fresh(trust: TrustSnapshot, now: int, max_age: int) -> None:
        require(type(trust) is TrustSnapshot, "HOST_TRUST_SNAPSHOT")
        require(trust.fresh(now, max_age), "STALE_TRUST_SNAPSHOT")

    def _campaign_identity(self, con) -> tuple[str, str]:
        row = con.execute("SELECT campaign,family FROM federation").fetchone()
        return row[0], row[1]

    @staticmethod
    def _verify_enrollment_review(declaration, identity, attestation, attachments, trust, *, now, max_age):
        incidents = trust.withdrawn | trust.advisories
        require(not {identity, declaration["recorder"], declaration["public_key"],
                     "issuer-key:" + declaration["public_key"]} & incidents,
                "WITHDRAWN_RECORDER")
        issuers = trust.issuers
        body = verify_attestation(
            attestation, attachments, issuers, subject=identity, purpose="origin",
            evaluation_time=now, max_age=max_age, withdrawn=incidents,
        )
        expected = {
            "format", "declaration", "decision", "campaign", "recorder", "family", "public_key",
        }
        require(type(body) is dict and set(body) == expected, "RECORDER_REVIEW_FIELDS")
        require(body["format"] == "scicert-recorder-enrollment-review/0.1" and
                body["decision"] == "ADMIT", "RECORDER_REVIEW_DECISION")
        require(body["declaration"] == identity and
                all(body[key] == declaration[key] for key in _ENROLLMENT_FIELDS - {"format"}),
                "RECORDER_REVIEW_MISMATCH")
        require(attestation["signer_id"] != declaration["recorder"] and
                issuers[attestation["signer_id"]]["public_key"] != declaration["public_key"],
                "RECORDER_SELF_ENROLLMENT")

    def enroll_recorder(
        self, declaration: dict[str, Any], attestation: dict[str, Any],
        attachments: dict[str, bytes], trust: TrustSnapshot, *, now: int, max_age: int,
    ) -> str:
        """Enroll one exact recorder key through a fresh host-origin attestation."""
        self._fresh(trust, now, max_age)
        identity = recorder_enrollment_identity(declaration)
        self._verify_enrollment_review(declaration, identity, attestation, attachments, trust, now=now, max_age=max_age)
        with self.transaction() as con:
            require(not con.execute("SELECT sealed FROM federation").fetchone()[0],
                    "CAMPAIGN_SEALED")
            audit_chain(con)
            campaign, family = self._campaign_identity(con)
            require(declaration["campaign"] == campaign, "RECORDER_CAMPAIGN_MISMATCH")
            require(declaration["family"] == family, "RECORDER_FAMILY_MISMATCH")
            recorder = declaration["recorder"]
            old = con.execute(
                "SELECT enrollment,declaration,attestation,review_payload,review_signature "
                "FROM recorder_enrollments WHERE recorder=?", (recorder,),
            ).fetchone()
            review_payload = attachments[attestation["payload"]["sha256"]]
            review_signature = attachments[attestation["signature"]["sha256"]]
            if old is not None:
                require(old == (identity, canonical(declaration), canonical(attestation),
                                review_payload, review_signature),
                        "RECORDER_IDENTITY_CONFLICT")
                return "EXISTING"
            require(con.execute("SELECT 1 FROM recorders WHERE recorder=?", (recorder,)).fetchone()
                    is None, "RECORDER_IDENTITY_CONFLICT")
            registered_at = attestation["issued_at"]
            con.execute("INSERT INTO recorders VALUES (?,?,?)", (recorder, family, registered_at))
            con.execute(
                "INSERT INTO recorder_enrollments VALUES (?,?,?,?,?,?,?)",
                (recorder, identity, canonical(declaration), declaration["public_key"],
                 canonical(attestation), review_payload, review_signature),
            )
            from .database import append_event
            append_event(con, "recorder-enrolled", {
                "recorder": recorder, "enrollment": identity,
                "reviewer": attestation["signer_id"], "trust_snapshot": trust.identity(),
            })
            return identity

    def _enrollment(self, con, recorder: str, trust: TrustSnapshot) -> dict[str, Any]:
        row = con.execute(
            "SELECT enrollment,declaration,public_key,attestation,review_payload,review_signature "
            "FROM recorder_enrollments WHERE recorder=?", (recorder,),
        ).fetchone()
        require(row is not None, "UNAUTHENTICATED_RECORDER")
        identity, raw_declaration, public_key, raw_attestation, review_payload, review_signature = row
        declaration = decode(raw_declaration)
        attestation = decode(raw_attestation)
        require(recorder_enrollment_identity(declaration) == identity and
                declaration["recorder"] == recorder and declaration["public_key"] == public_key,
                "RECORDER_ENROLLMENT_CORRUPTION")
        campaign, family = self._campaign_identity(con)
        require(declaration["campaign"] == campaign and declaration["family"] == family,
                "RECORDER_ENROLLMENT_CORRUPTION")
        attachments = {
            attestation["payload"]["sha256"]: review_payload,
            attestation["signature"]["sha256"]: review_signature,
        }
        # Reauthenticate under the current issuer configuration without imposing
        # a new freshness window on the historical enrollment statement.
        self._verify_enrollment_review(
            declaration, identity, attestation, attachments, trust, now=attestation["issued_at"], max_age=None,
        )
        registered = con.execute(
            "SELECT family,registered_at FROM recorders WHERE recorder=?", (recorder,),
        ).fetchone()
        require(registered == (family, attestation["issued_at"]),
                "RECORDER_ENROLLMENT_CORRUPTION")
        return declaration

    @staticmethod
    def _verify_head(record: dict[str, Any], declaration: dict[str, Any]) -> None:
        require(type(record) is dict and set(record) == {"head", "body", "signature"},
                "RECORDER_HEAD_RECORD_FIELDS")
        body = record["body"]
        require(type(body) is dict and set(body) == _HEAD_FIELDS, "RECORDER_HEAD_FIELDS")
        require(body["format"] == "scicert-recorder-local-head/0.1" and
                body["kind"] in {"RUN_ALIAS", "ALIAS"}, "RECORDER_HEAD_FORMAT")
        require(all(body[key] == declaration[key] for key in ("campaign", "recorder", "family")),
                "RECORDER_HEAD_ENROLLMENT_MISMATCH")
        require(type(body["sequence"]) is int and body["sequence"] >= 1,
                "RECORDER_HEAD_SEQUENCE")
        require(body["previous"] is None or type(body["previous"]) is str,
                "RECORDER_HEAD_PREVIOUS")
        if body["previous"] is not None:
            _sha256(body["previous"], "RECORDER_HEAD_PREVIOUS")
        for key in ("canonical_request_id", "local_request_id"):
            require(type(body[key]) is str and bool(body[key]), "ALIAS_IDENTITY")
        _sha256(body["run_digest"], "RUN_IDENTITY")
        require(type(body["registered_at"]) is int and body["registered_at"] >= 0,
                "REGISTRATION_TIME")
        require(record["head"] == recorder_head_identity(body), "RECORDER_HEAD_IDENTITY")
        require(type(record["signature"]) is str and
                re.fullmatch(r"[0-9a-f]{128}", record["signature"]) is not None,
                "RECORDER_HEAD_SIGNATURE")
        try:
            Ed25519PublicKey.from_public_bytes(bytes.fromhex(declaration["public_key"])).verify(
                bytes.fromhex(record["signature"]), recorder_head_message(body),
            )
        except (ValueError, InvalidSignature) as error:
            raise VerificationError("INVALID_SIGNATURE") from error

    def _recorder_history(self, con, recorder: str, trust: TrustSnapshot):
        declaration = self._enrollment(con, recorder, trust)
        rows = con.execute(
            "SELECT sequence,head,body,signature FROM recorder_head_history "
            "WHERE recorder=? ORDER BY sequence", (recorder,),
        )
        previous = None
        for expected, (sequence, head, raw_body, signature) in enumerate(rows, 1):
            try:
                record = {"head": head, "body": decode(raw_body), "signature": signature}
                self._verify_head(record, declaration)
            except VerificationError as error:
                raise VerificationError("RECORDER_HISTORY_CORRUPTION") from error
            require(sequence == expected and record["body"]["sequence"] == expected and
                    record["body"]["previous"] == previous, "RECORDER_HISTORY_CORRUPTION")
            previous = head
            yield record

    def _current_head(self, con, recorder: str, trust: TrustSnapshot) -> dict[str, Any] | None:
        current = None
        for current in self._recorder_history(con, recorder, trust):
            pass
        return current

    def current_recorder_head(
        self, recorder: str, trust: TrustSnapshot, *, now: int, max_age: int,
        expected_head: str | None = None,
    ) -> dict[str, Any] | None:
        """Return authenticated local state and optionally reject host-observed rollback."""
        self._fresh(trust, now, max_age)
        if expected_head is not None:
            _sha256(expected_head, "EXPECTED_RECORDER_HEAD")
        with self.read_transaction() as con:
            audit_chain(con)
            current = self._current_head(con, recorder, trust)
            actual = current["head"] if current is not None else None
            require(expected_head is None or actual == expected_head, "RECORDER_HEAD_ROLLBACK")
            return deepcopy(current)

    def commit_recorder_head(
        self, record: dict[str, Any], trust: TrustSnapshot, *, now: int, max_age: int,
        run: dict[str, Any] | None = None,
    ) -> str:
        """Atomically verify and persist one new signed run/alias head."""
        self._fresh(trust, now, max_age)
        with self.transaction() as con:
            require(not con.execute("SELECT sealed FROM federation").fetchone()[0],
                    "CAMPAIGN_SEALED")
            audit_chain(con)
            body = record.get("body") if type(record) is dict else None
            recorder = body.get("recorder") if type(body) is dict else None
            require(type(recorder) is str and bool(recorder), "RECORDER_IDENTITY")
            declaration = self._enrollment(con, recorder, trust)
            self._verify_head(record, declaration)
            current = self._current_head(con, recorder, trust)
            if current is not None and record == current:
                return "EXISTING"
            expected_sequence = 1 if current is None else current["body"]["sequence"] + 1
            expected_previous = None if current is None else current["head"]
            require(body["sequence"] == expected_sequence and
                    body["previous"] == expected_previous, "STALE_RECORDER_HEAD")

            if body["kind"] == "RUN_ALIAS":
                require(type(run) is dict and raw_digest(canonical(run)) == body["run_digest"],
                        "RUN_IDENTITY")
                registered = self._register(
                    con, body["canonical_request_id"], recorder, body["run_digest"],
                    body["registered_at"],
                )
                require(registered != "EXISTING", "RUN_HEAD_REUSE")
            else:
                source = con.execute(
                    "SELECT client FROM runs WHERE request_id=?",
                    (body["canonical_request_id"],),
                ).fetchone()
                require(source is not None, "UNREGISTERED_RUN")
                require(con.execute(
                    "SELECT 1 FROM recorder_enrollments WHERE recorder=?", (source[0],),
                ).fetchone() is not None, "UNAUTHENTICATED_SOURCE_RECORDER")
            aliased = self._alias(
                con, body["canonical_request_id"], recorder, body["local_request_id"],
                body["registered_at"],
            )
            require(aliased != "EXISTING", "ALIAS_HEAD_REUSE")
            require(aliased == body["run_digest"], "RECORDER_ALIAS_RUN_MISMATCH")
            con.execute(
                "INSERT INTO recorder_head_history VALUES (?,?,?,?,?)",
                (recorder, body["sequence"], record["head"], canonical(body), record["signature"]),
            )
            from .database import append_event
            append_event(con, "recorder-local-head", _head_audit_payload(record))
            return record["head"]


    def register_recorder(self, recorder: str, family: str, registered_at: int) -> str:
        require(False, "LEGACY_RECORDER_PATH_FORBIDDEN")

    def register_alias(self, canonical_request_id: str, recorder: str,
                       local_request_id: str, registered_at: int) -> str:
        require(False, "LEGACY_RECORDER_PATH_FORBIDDEN")

    def register_recorder_run(self, canonical_request_id: str, recorder: str,
                              local_request_id: str, run: dict[str, Any],
                              registered_at: int) -> str:
        require(False, "LEGACY_RECORDER_PATH_FORBIDDEN")

    def verify_assessment_run(
        self, run: dict[str, Any], trust: TrustSnapshot, *, now: int, max_age: int,
        expected_heads: dict[str, str] | None = None, attested_first_outcome_at: int | None = None,
        expected_scope: dict[str, str] | None = None,
    ) -> dict[str, Any]:
        """Bind an assessed run to sealed, authenticated local accounting history.

        A supplied expected-head map covers exactly the recorders aliased to this
        run.  Passing None explicitly selects operation without a host rollback
        anchor; it does not relax enrollment or stored-history authentication.
        A cross-project consumer can additionally pin all federation metadata.
        """
        self._fresh(trust, now, max_age)
        require(expected_heads is None or type(expected_heads) is dict,
                "EXPECTED_RECORDER_HEADS")
        require(attested_first_outcome_at is None or
                (type(attested_first_outcome_at) is int and attested_first_outcome_at >= 0), "OUTCOME_TIME")
        run_digest = raw_digest(canonical(run))
        with self.read_transaction() as con:
            audit_chain(con)
            campaign, protocol, law, procedure, family, sealed = con.execute(
                "SELECT campaign,protocol,law,procedure,family,sealed FROM federation",
            ).fetchone()
            scope = dict(zip(_SCOPE_FIELDS, (campaign, protocol, law, procedure, family)))
            require(expected_scope is None or expected_scope == scope, "RECORDER_CAMPAIGN_SCOPE_MISMATCH")
            require(sealed == 1, "CAMPAIGN_NOT_SEALED")
            row = con.execute(
                "SELECT request_id,status,origin_digest,first_outcome_at FROM runs WHERE run_digest=?", (run_digest,),
            ).fetchone()
            require(row is not None, "UNREGISTERED_ASSESSMENT_RUN")
            canonical_request_id, accounting_status, origin_digest, first_outcome_at = row
            require(accounting_status == "COMPLETED", "RUN_OUTCOME_INADMISSIBLE")
            if attested_first_outcome_at is not None:
                origin = run.get("origin_attestation")
                require(type(origin) is dict and origin.get("digest") == origin_digest,
                        "RECORDER_ORIGIN_MISMATCH")
                require(first_outcome_at == attested_first_outcome_at, "RECORDER_OUTCOME_TIME_MISMATCH")
            aliases = con.execute(
                "SELECT recorder,local_request_id,registered_at FROM aliases "
                "WHERE canonical_request_id=? ORDER BY recorder,local_request_id",
                (canonical_request_id,),
            ).fetchall()
            require(bool(aliases), "UNAUTHENTICATED_ASSESSMENT_ALIAS")
            require(type(first_outcome_at) is int and all(row[2] <= first_outcome_at for row in aliases),
                    "POST_OUTCOME_ALIAS")
            unknown_history = con.execute(
                "SELECT h.recorder FROM recorder_head_history h "
                "LEFT JOIN recorder_enrollments e ON e.recorder=h.recorder "
                "WHERE e.recorder IS NULL LIMIT 1",
            ).fetchone()
            require(unknown_history is None, "UNAUTHENTICATED_RECORDER")
            assessed_recorders = {recorder for recorder, _, _ in aliases}
            if expected_heads is not None:
                require(set(expected_heads) == assessed_recorders,
                        "EXPECTED_RECORDER_HEADS_RECORDER_SET")
                for recorder in assessed_recorders:
                    _sha256(expected_heads[recorder], "EXPECTED_RECORDER_HEAD")
            authenticated = []
            for recorder, local_request_id, registered_at in aliases:
                current = self._current_head(con, recorder, trust)
                actual = current["head"] if current is not None else None
                require(expected_heads is None or actual == expected_heads[recorder],
                        "RECORDER_HEAD_ROLLBACK")
                rows = con.execute(
                    "SELECT head,body FROM recorder_head_history WHERE recorder=? ORDER BY sequence",
                    (recorder,),
                ).fetchall()
                matches = []
                for head, raw_body in rows:
                    body = decode(raw_body)
                    if (body["canonical_request_id"], body["local_request_id"],
                            body["run_digest"], body["registered_at"]) == (
                                canonical_request_id, local_request_id, run_digest, registered_at,
                            ):
                        matches.append(head)
                require(len(matches) == 1, "UNAUTHENTICATED_ASSESSMENT_ALIAS")
                authenticated.append({
                    "recorder": recorder, "local_request_id": local_request_id,
                    "alias_head": matches[0], "current_head": current["head"],
                })
            return {
                "format": "scicert-authenticated-run-accounting/0.1",
                "campaign": campaign, "family": family,
                "canonical_request_id": canonical_request_id, "run_digest": run_digest,
                "accounting_status": accounting_status, "aliases": authenticated,
                "origin_digest": origin_digest, "first_outcome_at": first_outcome_at,
                "host_recorder_heads_matched": expected_heads is not None,
                "scope": "authenticated-recorder-accounting-only",
                "external_chronology_established": False,
                "byzantine_consensus_established": False,
                "global_hidden_study_completeness": False,
            }

    def verify_terminal_inventory(
        self, roster_original: bytes, outcome_originals: dict[str, bytes],
        trust: TrustSnapshot, *, now: int, max_age: int, expected_roster: str,
        expected_audit_head: str, expected_heads: dict[str, str],
    ) -> dict[str, Any]:
        """Account for every host-selected slot in a sealed, authenticated snapshot."""
        self._fresh(trust, now, max_age)
        _sha256(expected_roster, "RECORDER_ROSTER_IDENTITY")
        _sha256(expected_audit_head, "RECORDER_HEAD")
        roster = decode(roster_original)
        require(raw_digest(roster_original) == expected_roster, "RECORDER_ROSTER_IDENTITY")
        require(type(roster) is dict and set(roster) == {*_SCOPE_FIELDS, "format", "slots"} and
                roster["format"] == _ROSTER_FORMAT and type(roster["slots"]) is list and
                bool(roster["slots"]), "RECORDER_ROSTER_FIELDS")
        scope = {key: roster[key] for key in _SCOPE_FIELDS}
        require(all(type(value) is str and value for value in scope.values()), "FEDERATED_IDENTITY")
        slots = {}
        for slot in roster["slots"]:
            require(type(slot) is dict and set(slot) == {"request_id", "run_digest"},
                    "RECORDER_ROSTER_SLOT")
            request_id = slot["request_id"]
            require(type(request_id) is str and bool(request_id) and request_id not in slots,
                    "RECORDER_ROSTER_SLOT")
            _sha256(slot["run_digest"], "RUN_IDENTITY")
            slots[request_id] = slot["run_digest"]
        require(len(set(slots.values())) == len(slots), "DUPLICATE_REALIZED_RUN")
        require(type(outcome_originals) is dict and set(outcome_originals) == set(slots) and
                all(type(raw) is bytes for raw in outcome_originals.values()), "RECORDER_OUTCOME_SET")
        require(sum(map(len, outcome_originals.values())) <= Limits().bytes, "BYTE_LIMIT")
        require(type(expected_heads) is dict and bool(expected_heads), "EXPECTED_RECORDER_HEADS")
        outcome_originals = dict(outcome_originals)
        expected_heads = dict(expected_heads)

        with self.read_transaction() as con:
            audit = audit_chain(con)
            require(audit["head"] == expected_audit_head, "RECORDER_HEAD")
            snapshot = con.execute(
                "SELECT campaign,protocol,law,procedure,family,sealed FROM federation",
            ).fetchone()
            require(snapshot[:-1] == tuple(scope.values()), "RECORDER_CAMPAIGN_SCOPE_MISMATCH")
            require(snapshot[-1] == 1 and con.execute(
                "SELECT kind FROM audit ORDER BY seq DESC LIMIT 1",
            ).fetchone() == ("federation-sealed",), "CAMPAIGN_NOT_SEALED")
            kind, raw = con.execute("SELECT kind,payload FROM audit WHERE seq=0").fetchone()
            require(kind == "federation-created" and decode(raw) == scope,
                    "RECORDER_CAMPAIGN_SCOPE_MISMATCH")
            registered, aliases = self._verify_roster_heads(con, trust, expected_heads)
            require({key: row["run_digest"] for key, row in registered.items()} == slots,
                    "RECORDER_ROSTER_MISMATCH")
            outcome_times = dict(con.execute("SELECT request_id,first_outcome_at FROM runs"))
            require(outcome_times.keys() == slots.keys() and all(
                type(when) is int and when >= registered[request_id]["registered_at"]
                for request_id, when in outcome_times.items()
            ), "RECORDER_OUTCOME_ORDER")
            terminal = {}
            registrations_seen = set()
            aliases_seen, heads_seen, local_heads = set(), set(), {}
            for kind, raw in con.execute(
                "SELECT kind,payload FROM audit "
                "WHERE kind IN ('run-registered','run-alias-registered','recorder-local-head','outcome-recorded') "
                "ORDER BY seq",
            ):
                event = decode(raw)
                require(type(event) is dict, "RECORDER_TERMINAL_EVENT")
                if kind in ("run-alias-registered", "recorder-local-head"):
                    key = (event.get("recorder"), event.get("local_request_id"))
                    require(all(type(value) is str for value in key) and key in aliases,
                            "RECORDER_ALIAS_AUDIT_MISMATCH")
                    record = aliases[key]
                    body = record["body"]
                    request_id = body["canonical_request_id"]
                    require(request_id in registrations_seen and request_id not in terminal
                            and body["registered_at"] <= outcome_times[request_id], "RECORDER_ALIAS_AUDIT_ORDER")
                    if kind == "run-alias-registered":
                        require(key not in aliases_seen and event == {field: body[field] for field in _ALIAS_FIELDS},
                                "RECORDER_ALIAS_AUDIT_MISMATCH")
                        aliases_seen.add(key)
                    else:
                        require(event == _head_audit_payload(record) and key not in heads_seen,
                                "RECORDER_HEAD_AUDIT_MISMATCH")
                        require(key in aliases_seen and local_heads.get(key[0]) == body["previous"],
                                "RECORDER_ALIAS_AUDIT_ORDER")
                        local_heads[key[0]] = record["head"]
                        heads_seen.add(key)
                    continue
                require(type(event.get("request_id")) is str, "RECORDER_TERMINAL_EVENT")
                request_id = event["request_id"]
                if kind == "run-registered":
                    require(request_id not in registrations_seen and
                            event == registered.get(request_id), "RECORDER_ROSTER_MISMATCH")
                    registrations_seen.add(request_id)
                else:
                    require(request_id in registrations_seen and request_id not in terminal,
                            "RECORDER_OUTCOME_ORDER")
                    outcome_raw = outcome_originals[request_id]
                    outcome = decode(outcome_raw)
                    require(type(outcome) is dict and outcome.get("law") == scope["law"] and
                            outcome.get("procedure") == scope["procedure"], "LAW_PROCEDURE_MISMATCH")
                    status = self._recorded_outcome_status(outcome)
                    outcome_digest = raw_digest(outcome_raw)
                    require(event == {"request_id": request_id, "run_digest": slots[request_id],
                                      "outcome_digest": outcome_digest, "status": status},
                            "RECORDER_OUTCOME_MISMATCH")
                    terminal[request_id] = {
                        "request_id": request_id, "run_digest": slots[request_id],
                        "status": status, "outcome_digest": outcome_digest, "outcome": outcome,
                    }
            require(set(terminal) == set(slots), "INCOMPLETE_RECORDER_SCOPE")
            require(aliases_seen == aliases.keys(), "RECORDER_ALIAS_AUDIT_MISMATCH")
            require(heads_seen == aliases.keys() and local_heads == expected_heads, "RECORDER_HEAD_AUDIT_MISMATCH")

        return {
            "format": "scicert-recorder-terminal-inventory/1",
            "scope": scope, "roster_sha256": expected_roster,
            "audit_head": expected_audit_head, "recorder_heads": expected_heads,
            "completeness": "DECLARED_SCOPE_ONLY",
            "terminal_rows": [terminal[request_id] for request_id in slots],
            "external_chronology_established": False,
            "sampling_provenance_established": False,
            "global_hidden_study_completeness": False,
        }

    def _verify_roster_heads(self, con, trust: TrustSnapshot, expected_heads: dict[str, str]):
        recorders = {row[0] for row in con.execute(
            "SELECT DISTINCT recorder FROM recorder_head_history",
        )}
        require(set(expected_heads) == recorders, "EXPECTED_RECORDER_HEADS_RECORDER_SET")
        registered = {}
        aliases = {}
        for recorder, expected_head in expected_heads.items():
            _sha256(expected_head, "EXPECTED_RECORDER_HEAD")
            head = None
            for record in self._recorder_history(con, recorder, trust):
                head = record["head"]
                body = record["body"]
                request_id = body["canonical_request_id"]
                key = (recorder, body["local_request_id"])
                require(key not in aliases, "RECORDER_ALIAS_ROSTER_MISMATCH")
                aliases[key] = record
                if body["kind"] == "RUN_ALIAS":
                    require(request_id not in registered, "RECORDER_ROSTER_MISMATCH")
                    registered[request_id] = {
                        "request_id": request_id, "client": recorder,
                        "run_digest": body["run_digest"], "registered_at": body["registered_at"],
                    }
            require(head == expected_head, "RECORDER_HEAD_ROLLBACK")
        expected_aliases = set()
        for record in aliases.values():
            body = record["body"]
            row = tuple(body[field] for field in _ALIAS_FIELDS)
            _, _, request_id, run_digest, registered_at = row
            source = registered.get(request_id)
            require(source is not None and source["run_digest"] == run_digest and
                    source["registered_at"] <= registered_at, "RECORDER_ALIAS_RUN_MISMATCH")
            expected_aliases.add(row)
        stored_aliases = con.execute(
            "SELECT recorder,local_request_id,canonical_request_id,run_digest,registered_at FROM aliases",
        ).fetchall()
        require(len(expected_aliases) == len(stored_aliases) and expected_aliases == set(stored_aliases),
                "RECORDER_ALIAS_ROSTER_MISMATCH")
        return registered, aliases

    def verify_anchored_terminal_inventory(
        self, roster_original, outcome_originals, trust, *, now, max_age,
        expected_roster, expected_audit_head, expected_heads,
        chronology_issuer, registration, terminal, attachments, fallback_originals,
    ):
        """Bind the selected recorder inventory to independent registration and closeout attestations."""
        inventory = self.verify_terminal_inventory(
            roster_original, outcome_originals, trust, now=now, max_age=max_age,
            expected_roster=expected_roster, expected_audit_head=expected_audit_head,
            expected_heads=expected_heads,
        )
        issuers = trust.issuers
        unavailable = trust.withdrawn | trust.advisories
        require(type(chronology_issuer) is str and chronology_issuer in issuers and
                chronology_issuer not in inventory["recorder_heads"] and
                all(type(envelope) is dict and envelope.get("signer_id") == chronology_issuer
                    for envelope in (registration, terminal)), "RECORDER_CHRONOLOGY_ISSUER")
        start = verify_attestation(
            registration, attachments, issuers, subject=expected_roster,
            purpose="protocol-commitment", evaluation_time=now, withdrawn=unavailable,
        )
        finish = verify_attestation(
            terminal, attachments, issuers, subject=expected_audit_head,
            purpose="origin", evaluation_time=now, withdrawn=unavailable,
        )
        require(type(start) is dict and set(start) == {"format", "roster_sha256", "registration_head"} and
                start["format"] == _REGISTRATION_ANCHOR and start["roster_sha256"] == expected_roster,
                "RECORDER_REGISTRATION_ANCHOR")
        prefix_head = start["registration_head"]
        _sha256(prefix_head, "RECORDER_REGISTRATION_ANCHOR")
        registration_identity = raw_digest(canonical(registration))
        terminal_identity = raw_digest(canonical(terminal))
        require(type(finish) is dict and
                set(finish) == {"format", "registration", "audit_head", "recorder_heads", "runs"} and
                finish["format"] == _TERMINAL_ANCHOR and finish["registration"] == registration_identity and
                finish["audit_head"] == expected_audit_head and
                finish["recorder_heads"] == inventory["recorder_heads"],
                "RECORDER_TERMINAL_ANCHOR")
        require(not unavailable.intersection({
            prefix_head, registration_identity, terminal_identity, *inventory["recorder_heads"].values(),
            *inventory["scope"].values(), *(row["outcome_digest"] for row in inventory["terminal_rows"]),
        }), "RECORDER_CHRONOLOGY_WITHDRAWN")

        rows = inventory["terminal_rows"]
        require(type(finish["runs"]) is list and len(finish["runs"]) == len(rows),
                "RECORDER_TERMINAL_ANCHOR")
        require(type(fallback_originals) is dict and
                all(type(raw) is bytes for raw in fallback_originals.values()), "RECORDER_FALLBACK_ORIGINAL")
        require(sum(map(len, fallback_originals.values())) <= Limits().bytes, "BYTE_LIMIT")
        fallback_originals = dict(fallback_originals)
        witnessed = {}
        fallbacks = set()
        for scoped, row in zip(rows, finish["runs"], strict=True):
            require(type(row) is dict and set(row) == {
                "request_id", "outcome_digest", "first_outcome_at", "fallback_sha256",
            } and row["request_id"] == scoped["request_id"] and
                    row["outcome_digest"] == scoped["outcome_digest"], "RECORDER_TERMINAL_ANCHOR")
            when = row["first_outcome_at"]
            require(type(when) is int and registration["issued_at"] < when <= terminal["issued_at"],
                    "RECORDER_EXTERNAL_CHRONOLOGY")
            request_id = scoped["request_id"]
            fallback_pin = row["fallback_sha256"]
            if fallback_pin is not None:
                _sha256(fallback_pin, "RECORDER_FALLBACK_ORIGINAL")
                raw = fallback_originals.get(request_id)
                require(scoped["status"] == "FAILED" and raw is not None and
                        raw_digest(raw) == fallback_pin and fallback_pin not in unavailable,
                        "RECORDER_FALLBACK_ORIGINAL")
                fallback = decode(raw)
                fields = {"format", "procedure", "run_digest", "outcome_digest", "diagnostic", "fallback"}
                require(type(fallback) is dict and set(fallback) == fields and
                        fallback["format"] == _TOTAL_FALLBACK and fallback["procedure"] == inventory["scope"]["procedure"] and
                        fallback["run_digest"] == scoped["run_digest"] and
                        fallback["outcome_digest"] == scoped["outcome_digest"] and
                        fallback["diagnostic"] == scoped["outcome"]["diagnostic"] and
                        type(fallback["fallback"]) is dict and bool(fallback["fallback"]),
                        "RECORDER_FALLBACK_BINDING")
                fallbacks.add(request_id)
            witnessed[request_id] = when
        require(fallbacks == fallback_originals.keys(), "RECORDER_FALLBACK_ORIGINAL")

        with self.read_transaction() as con:
            require(audit_chain(con)["head"] == expected_audit_head, "RECORDER_HEAD")
            self._verify_registration_prefix(con, prefix_head, registration["issued_at"], witnessed)
            # A distinct issuer name cannot reuse an enrolled recorder's key.
            for recorder in inventory["recorder_heads"]:
                enrolled = self._enrollment(con, recorder, trust)
                require(enrolled["public_key"] != issuers[chronology_issuer]["public_key"],
                        "RECORDER_CHRONOLOGY_ISSUER")
        return {
            **inventory, "format": "scicert-recorder-anchored-terminal-inventory/1",
            "external_chronology_established": True,
            "chronology_scope": "independently attested pre-outcome registration and terminal inventory",
            "chronology_issuer": chronology_issuer, "trust_snapshot": trust.identity(),
            "registration_head": prefix_head, "registration_attestation": registration_identity,
            "terminal_attestation": terminal_identity, "witnessed_outcomes": finish["runs"],
            "fallback_mathematics_verified": False,
            "formal_intake": "GEOLEAN-IN-W49-A01",
            "required_theorem": "GeoLean.RecordedRun.replay_accounts_for_each_scheduled_slot",
            "kernel_checked": False,
        }

    @staticmethod
    def _verify_registration_prefix(con, head, registered_by, witnessed):
        prefix = con.execute("SELECT seq FROM audit WHERE digest=?", (head,)).fetchone()
        first_outcome = con.execute("SELECT min(seq) FROM audit WHERE kind='outcome-recorded'").fetchone()[0]
        require(prefix is not None and first_outcome is not None and prefix[0] < first_outcome,
                "RECORDER_REGISTRATION_ANCHOR")
        registered = set()
        for (raw,) in con.execute(
            "SELECT payload FROM audit WHERE kind='run-registered' AND seq<=?", (prefix[0],),
        ):
            row = decode(raw)
            require(row["registered_at"] <= registered_by, "RECORDER_REGISTRATION_ANCHOR")
            registered.add(row["request_id"])
        require(registered == witnessed.keys(), "RECORDER_REGISTRATION_ANCHOR")
        require(dict(con.execute("SELECT request_id,first_outcome_at FROM runs")) == witnessed,
                "RECORDER_EXTERNAL_CHRONOLOGY")
