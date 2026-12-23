"""Persistent authenticated method/profile activation and lifecycle history.

Each event is independently attested and bound to exact registry receipts, a
host trust snapshot, and a monotonic previous-event chain. Reopening a nonempty
store requires the host's last acknowledged head: signatures alone cannot
detect substitution of a valid truncated prefix or an alternate valid fork.

SQLite transactions make each append atomic. Local signatures, sequence numbers,
and transaction commits do not establish external chronology, Byzantine
consensus, production deployment, scientific qualification, or independent
production review. Registry admission remains a separate prerequisite.
"""
from __future__ import annotations

from copy import deepcopy
import re
from typing import Any

from .database import Database
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.method_governance import UnifiedAdmissionRegistry
from ..evidence.attestations import verify_attestation
from ..policy.trust_snapshot import TrustSnapshot


_EVENT_FIELDS = {
    "format", "store", "sequence", "previous", "kind", "activation",
    "method_profile", "method", "profile", "method_release_receipt",
    "profile_admission_receipt", "method_profile_binding_receipt",
    "trust_snapshot", "trust", "recorded_at", "max_age", "lifecycle",
}
_CONTEXT_FIELD = "context"
_IDENTITY_FIELDS = {
    "method_profile", "method", "profile", "method_release_receipt",
    "profile_admission_receipt", "method_profile_binding_receipt",
}
_LIFECYCLE_FIELDS = {
    "format", "binding", "method", "profile", "dependencies", "status",
    "admission_decision", "withdrawal_deprecation_reasons", "advisories",
    "method_lifecycle", "profile_lifecycle", "trust_snapshot", "scope",
    "qualification_status",
}
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")


def _digest(value: Any, code: str) -> str:
    require(type(value) is str and _DIGEST.fullmatch(value) is not None, code)
    return value


def _limits() -> dict[str, Any]:
    return {
        "scope": "persistent-authenticated-local-lifecycle-only",
        "qualification_status": "NOT_QUALIFIED",
        "external_chronology_established": False,
        "byzantine_consensus_established": False,
        "production_deployment_established": False,
        "independent_production_review_established": False,
    }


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
    }, "LIFECYCLE_TRUST_FIELDS")
    return TrustSnapshot(
        value["as_of"], value["expires_at"], value["issuers"],
        withdrawn=value["withdrawn"], advisories=value["advisories"],
    )


def method_profile_activation_identity(value: dict[str, Any]) -> str:
    """Return the stable activation identity over exact admission receipts."""
    require(type(value) is dict and _IDENTITY_FIELDS <= set(value),
            "LIFECYCLE_ACTIVATION_FIELDS")
    body = {
        "format": "scicert-method-profile-activation/0.1",
        **{key: value[key] for key in sorted(_IDENTITY_FIELDS)},
    }
    return raw_digest(canonical(body))


def lifecycle_event_identity(declaration: dict[str, Any]) -> str:
    fields = set(declaration) if type(declaration) is dict else set()
    require(fields == _EVENT_FIELDS or fields == _EVENT_FIELDS | {_CONTEXT_FIELD},
            "LIFECYCLE_EVENT_FIELDS")
    require(_CONTEXT_FIELD not in fields or type(declaration[_CONTEXT_FIELD]) is dict,
            "LIFECYCLE_CONTEXT_FIELDS")
    return raw_digest(canonical(declaration))


def lifecycle_review_body(declaration: dict[str, Any]) -> dict[str, Any]:
    """Return the exact review statement required for one prepared event."""
    identity = lifecycle_event_identity(declaration)
    body = {
        "format": "scicert-method-profile-lifecycle-review/0.1",
        "event": identity,
        "decision": "ACTIVATE" if declaration["kind"] == "ACTIVATION" else "RECORD",
        **{key: declaration[key] for key in sorted(_IDENTITY_FIELDS)},
        "activation": declaration["activation"],
        "trust_snapshot": declaration["trust_snapshot"],
        "lifecycle_status": declaration["lifecycle"]["status"],
        "withdrawal_deprecation_reasons": deepcopy(
            declaration["lifecycle"]["withdrawal_deprecation_reasons"]
        ),
    }
    if _CONTEXT_FIELD in declaration:
        body[_CONTEXT_FIELD] = deepcopy(declaration[_CONTEXT_FIELD])
    return body


class AuthenticatedLifecycleStore(Database):
    """Durable signed activation/observation history for admitted exact pairs.

    The registry is deliberately not replaced by this store. Callers must reopen
    it with the same admitted method/profile/binding receipts. Deprecation and
    withdrawal decisions remain registry/trust decisions; lifecycle observations
    preserve their authenticated history without rewriting those decisions.
    """

    def __init__(
        self, path, admission: UnifiedAdmissionRegistry, *, store: str,
        expected_head: str | None = None,
    ) -> None:
        super().__init__(path)
        require(isinstance(admission, UnifiedAdmissionRegistry), "LIFECYCLE_ADMISSION_REQUIRED")
        self.admission = admission
        self.store = _digest(store, "LIFECYCLE_STORE_IDENTITY")
        if expected_head is not None:
            _digest(expected_head, "EXPECTED_LIFECYCLE_HEAD")
        with self.transaction() as con:
            con.execute(
                "CREATE TABLE IF NOT EXISTS lifecycle_metadata ("
                "singleton INTEGER PRIMARY KEY CHECK(singleton=1), format TEXT, store TEXT)"
            )
            con.execute(
                "CREATE TABLE IF NOT EXISTS lifecycle_events ("
                "sequence INTEGER PRIMARY KEY, previous TEXT, event TEXT UNIQUE, "
                "activation TEXT, body BLOB, attestation BLOB, "
                "review_payload BLOB, review_signature BLOB)"
            )
            con.execute(
                "INSERT OR IGNORE INTO lifecycle_metadata VALUES (1,?,?)",
                ("scicert-authenticated-lifecycle-store/0.1", self.store),
            )
        with self.connect() as con:
            records = self._verify_chain(con)
            actual = records[-1]["event"] if records else None
            require(not records or expected_head is not None,
                    "EXPECTED_LIFECYCLE_HEAD_REQUIRED")
            require(expected_head is None or actual == expected_head,
                    "LIFECYCLE_HEAD_MISMATCH")
            self._head = actual

    @property
    def head(self) -> str | None:
        return self._head

    @staticmethod
    def _fresh(trust: TrustSnapshot, now: int, max_age: int) -> None:
        require(type(trust) is TrustSnapshot, "HOST_TRUST_SNAPSHOT")
        require(trust.fresh(now, max_age), "STALE_TRUST_SNAPSHOT")

    def _identities(self, binding: str) -> dict[str, str]:
        retained = self.admission._retained(binding)
        method = self.admission.methods._retained(retained.declaration["method"])
        profile = self.admission.profiles._retained(retained.declaration["profile"])
        require(retained.binding_receipt["method"] == method.identity and
                retained.binding_receipt["profile"] == profile.identity,
                "METHOD_PROFILE_BINDING_RETAINED_RECEIPT")
        return {
            "method_profile": retained.identity,
            "method": method.identity,
            "profile": profile.identity,
            "method_release_receipt": method.receipt_identity,
            "profile_admission_receipt": profile.receipt_identity,
            "method_profile_binding_receipt": retained.receipt_identity,
        }

    def _expected_event(
        self, binding: str, kind: str, sequence: int, previous: str | None,
        trust: TrustSnapshot, now: int, max_age: int,
        context: dict[str, Any] | None = None,
    ) -> dict[str, Any]:
        self._fresh(trust, now, max_age)
        _digest(binding, "METHOD_PROFILE_BINDING_IDENTITY")
        require(context is None or type(context) is dict, "LIFECYCLE_CONTEXT_FIELDS")
        if kind == "ACTIVATION":
            effective = UnifiedAdmissionRegistry.require_active(
                self.admission, binding, trust, now=now, max_age=max_age,
            ).lifecycle
        else:
            effective = UnifiedAdmissionRegistry.effective_lifecycle(
                self.admission, binding, trust, now=now, max_age=max_age,
            )
        identities = self._identities(binding)
        require(effective["binding"] == identities["method_profile"] and
                effective["method"] == identities["method"] and
                effective["profile"] == identities["profile"] and
                effective["trust_snapshot"] == trust.identity(),
                "LIFECYCLE_IDENTITY_MISMATCH")
        declaration = {
            "format": "scicert-authenticated-method-profile-lifecycle/0.1",
            "store": self.store,
            "sequence": sequence,
            "previous": previous,
            "kind": kind,
            "activation": method_profile_activation_identity(identities),
            **identities,
            "trust_snapshot": trust.identity(),
            "trust": _trust_data(trust),
            "recorded_at": now,
            "max_age": max_age,
            "lifecycle": deepcopy(effective),
        }
        if context is not None:
            declaration[_CONTEXT_FIELD] = deepcopy(context)
        return declaration

    def _validate_event(self, declaration: dict[str, Any]) -> TrustSnapshot:
        lifecycle_event_identity(declaration)
        require(declaration["format"] ==
                "scicert-authenticated-method-profile-lifecycle/0.1",
                "LIFECYCLE_EVENT_FORMAT")
        require(declaration["store"] == self.store, "LIFECYCLE_STORE_MISMATCH")
        require(declaration["kind"] in {"ACTIVATION", "OBSERVATION"},
                "LIFECYCLE_EVENT_KIND")
        require(type(declaration["sequence"]) is int and declaration["sequence"] >= 1,
                "LIFECYCLE_EVENT_SEQUENCE")
        if declaration["previous"] is not None:
            _digest(declaration["previous"], "LIFECYCLE_EVENT_PREVIOUS")
        for key in _IDENTITY_FIELDS | {"activation", "trust_snapshot"}:
            _digest(declaration[key], "LIFECYCLE_EVENT_IDENTITY")
        require(declaration["activation"] == method_profile_activation_identity(declaration),
                "LIFECYCLE_ACTIVATION_IDENTITY")
        require(type(declaration["recorded_at"]) is int and declaration["recorded_at"] >= 0 and
                type(declaration["max_age"]) is int and declaration["max_age"] >= 0,
                "LIFECYCLE_EVENT_TIME")
        trust = _restore_trust(declaration["trust"])
        require(trust.identity() == declaration["trust_snapshot"] and
                trust.fresh(declaration["recorded_at"], declaration["max_age"]),
                "LIFECYCLE_EVENT_TRUST")
        lifecycle = declaration["lifecycle"]
        require(type(lifecycle) is dict and set(lifecycle) == _LIFECYCLE_FIELDS,
                "LIFECYCLE_STATE_FIELDS")
        require(lifecycle["format"] == "scicert-effective-admission/0.1" and
                lifecycle["binding"] == declaration["method_profile"] and
                lifecycle["method"] == declaration["method"] and
                lifecycle["profile"] == declaration["profile"] and
                lifecycle["trust_snapshot"] == declaration["trust_snapshot"],
                "LIFECYCLE_STATE_IDENTITY")
        require(lifecycle["status"] in {"ACTIVE", "INACTIVE"} and
                lifecycle["admission_decision"] == (
                    "ADMIT" if lifecycle["status"] == "ACTIVE" else "REJECT"
                ) and lifecycle["scope"] == "method-profile-admission-only" and
                lifecycle["qualification_status"] == "NOT_QUALIFIED",
                "LIFECYCLE_STATE_DECISION")
        reasons = lifecycle["withdrawal_deprecation_reasons"]
        require(type(reasons) is list and all(type(item) is str for item in reasons) and
                (lifecycle["status"] == "INACTIVE") == bool(reasons),
                "LIFECYCLE_STATE_REASONS")
        if declaration["kind"] == "ACTIVATION":
            require(lifecycle["status"] == "ACTIVE", "LIFECYCLE_ACTIVATION_INACTIVE")
        return trust

    def _decode_record(self, row) -> dict[str, Any]:
        sequence, previous, event, activation, raw_body, raw_attestation, payload, signature = row
        body = decode(raw_body)
        attestation = decode(raw_attestation)
        trust = self._validate_event(body)
        require(lifecycle_event_identity(body) == event and
                body["sequence"] == sequence and body["previous"] == previous and
                body["activation"] == activation, "LIFECYCLE_EVENT_IDENTITY")
        attachments = {
            attestation["payload"]["sha256"]: payload,
            attestation["signature"]["sha256"]: signature,
        }
        reviewed = verify_attestation(
            attestation, attachments, trust.issuers, subject=event, purpose="review",
            evaluation_time=body["recorded_at"], max_age=body["max_age"],
            withdrawn=trust.withdrawn,
        )
        require(reviewed == lifecycle_review_body(body), "LIFECYCLE_REVIEW_MISMATCH")
        identities = self._identities(body["method_profile"])
        require(all(body[key] == identities[key] for key in _IDENTITY_FIELDS),
                "LIFECYCLE_REGISTRY_MISMATCH")
        if body["kind"] == "ACTIVATION":
            method = self.admission.methods._retained(body["method"])
            profile = self.admission.profiles._retained(body["profile"])
            require(attestation["signer_id"] != method.charter["producer"] and
                    attestation["signer_id"] != profile.manifest["producer"],
                    "LIFECYCLE_SELF_ACTIVATION")
        return {
            "event": event, "body": body, "attestation": attestation,
            "_review_payload": payload, "_review_signature": signature,
        }

    def _verify_chain(self, con) -> list[dict[str, Any]]:
        metadata = con.execute(
            "SELECT format,store FROM lifecycle_metadata WHERE singleton=1"
        ).fetchone()
        require(metadata == ("scicert-authenticated-lifecycle-store/0.1", self.store),
                "LIFECYCLE_STORE_MISMATCH")
        rows = con.execute(
            "SELECT sequence,previous,event,activation,body,attestation,"
            "review_payload,review_signature FROM lifecycle_events ORDER BY sequence"
        ).fetchall()
        records = []
        activated = set()
        previous = None
        for expected, row in enumerate(rows, 1):
            try:
                record = self._decode_record(row)
                body = record["body"]
                require(body["sequence"] == expected and body["previous"] == previous,
                        "LIFECYCLE_CHAIN_CORRUPTION")
                if body["kind"] == "ACTIVATION":
                    require(body["activation"] not in activated,
                            "LIFECYCLE_ACTIVATION_CONFLICT")
                    activated.add(body["activation"])
                else:
                    require(body["activation"] in activated, "LIFECYCLE_NOT_ACTIVATED")
            except (VerificationError, KeyError, TypeError, ValueError) as error:
                raise VerificationError("LIFECYCLE_HISTORY_CORRUPTION") from error
            records.append(record)
            previous = record["event"]
        return records

    def _current_records(self, con) -> list[dict[str, Any]]:
        records = self._verify_chain(con)
        actual = records[-1]["event"] if records else None
        require(actual == self._head, "LIFECYCLE_HEAD_MISMATCH")
        return records

    @staticmethod
    def _same_record(record, declaration, attestation, attachments) -> bool:
        body, retained = record["body"], record["attestation"]
        return (
            type(attachments) is dict and
            canonical(body) == canonical(declaration) and
            canonical(retained) == canonical(attestation) and
            record["_review_payload"] == attachments.get(retained["payload"]["sha256"]) and
            record["_review_signature"] == attachments.get(retained["signature"]["sha256"])
        )

    def _receipt(self, record: dict[str, Any]) -> dict[str, Any]:
        body, attestation = record["body"], record["attestation"]
        receipt = {
            "format": "scicert-persistent-method-profile-lifecycle-receipt/0.1",
            "event": record["event"],
            "sequence": body["sequence"],
            "previous": body["previous"],
            "kind": body["kind"],
            **{key: body[key] for key in sorted(_IDENTITY_FIELDS)},
            "activation": body["activation"],
            "trust_snapshot": body["trust_snapshot"],
            "lifecycle_status": body["lifecycle"]["status"],
            "withdrawal_deprecation_reasons": deepcopy(
                body["lifecycle"]["withdrawal_deprecation_reasons"]
            ),
            "reviewer": attestation["signer_id"],
            "review_payload": attestation["payload"]["sha256"],
            "review_signature": attestation["signature"]["sha256"],
            **_limits(),
        }
        if _CONTEXT_FIELD in body:
            receipt[_CONTEXT_FIELD] = deepcopy(body[_CONTEXT_FIELD])
        return receipt

    @staticmethod
    def _interruption(phase: str, event: str) -> None:
        """Test-only subclasses may simulate an interruption around commit."""

    def _append_in_transaction(
        self, con, declaration: dict[str, Any], attestation: dict[str, Any],
        attachments: dict[str, bytes], trust: TrustSnapshot, *,
        now: int, max_age: int, kind: str,
    ) -> tuple[dict[str, Any], str]:
        """Append through a caller-owned transaction without committing or acknowledging."""
        records = self._current_records(con)
        previous = records[-1]["event"] if records else None
        expected = self._expected_event(
            declaration.get("method_profile") if type(declaration) is dict else None,
            kind, len(records) + 1, previous, trust, now, max_age,
            declaration.get(_CONTEXT_FIELD) if type(declaration) is dict else None,
        )
        activation = expected["activation"]
        old_activation = next((record for record in records if
                               record["body"]["kind"] == "ACTIVATION" and
                               record["body"]["activation"] == activation), None)
        if kind == "ACTIVATION" and old_activation is not None:
            require(self._same_record(
                old_activation, declaration, attestation, attachments,
            ), "LIFECYCLE_ACTIVATION_CONFLICT")
            return {"status": "EXISTING", "receipt": self._receipt(old_activation)}, previous
        if records and self._same_record(records[-1], declaration, attestation, attachments):
            return {"status": "EXISTING", "receipt": self._receipt(records[-1])}, previous
        if kind == "OBSERVATION":
            require(any(record["body"]["kind"] == "ACTIVATION" and
                        record["body"]["activation"] == activation for record in records),
                    "LIFECYCLE_NOT_ACTIVATED")
        if type(declaration) is dict:
            require(declaration.get("sequence") == expected["sequence"] and
                    declaration.get("previous") == expected["previous"],
                    "STALE_LIFECYCLE_EVENT")
        require(declaration == expected, "LIFECYCLE_EVENT_CONFLICT")
        event = lifecycle_event_identity(declaration)
        reviewed = verify_attestation(
            attestation, attachments, trust.issuers, subject=event, purpose="review",
            evaluation_time=now, max_age=max_age, withdrawn=trust.withdrawn,
        )
        require(reviewed == lifecycle_review_body(declaration),
                "LIFECYCLE_REVIEW_MISMATCH")
        if kind == "ACTIVATION":
            method = self.admission.methods._retained(expected["method"])
            profile = self.admission.profiles._retained(expected["profile"])
            require(attestation["signer_id"] != method.charter["producer"] and
                    attestation["signer_id"] != profile.manifest["producer"],
                    "LIFECYCLE_SELF_ACTIVATION")
        con.execute(
            "INSERT INTO lifecycle_events VALUES (?,?,?,?,?,?,?,?)",
            (declaration["sequence"], declaration["previous"], event, activation,
             canonical(declaration), canonical(attestation),
             attachments[attestation["payload"]["sha256"]],
             attachments[attestation["signature"]["sha256"]]),
        )
        record = {"event": event, "body": deepcopy(declaration),
                  "attestation": deepcopy(attestation)}
        return {"status": "RECORDED", "receipt": self._receipt(record)}, event

    def acknowledge(self, head: str) -> None:
        """Acknowledge an externally committed append only after its transaction commits."""
        _digest(head, "EXPECTED_LIFECYCLE_HEAD")
        with self.connect() as con:
            records = self._verify_chain(con)
            actual = records[-1]["event"] if records else None
            require(actual == head, "LIFECYCLE_HEAD_MISMATCH")
        self._head = head

    def _append(
        self, declaration: dict[str, Any], attestation: dict[str, Any],
        attachments: dict[str, bytes], trust: TrustSnapshot, *,
        now: int, max_age: int, kind: str,
    ) -> dict[str, Any]:
        with self.transaction() as con:
            result, new_head = self._append_in_transaction(
                con, declaration, attestation, attachments, trust,
                now=now, max_age=max_age, kind=kind,
            )
            if result["status"] == "RECORDED":
                self._interruption("before-commit", new_head)
        self._head = new_head
        if result["status"] == "RECORDED":
            self._interruption("after-commit", new_head)
        return result

    def _prepare(
        self, con, binding: str, kind: str, trust: TrustSnapshot, *,
        now: int, max_age: int, context: dict[str, Any] | None,
    ) -> dict[str, Any]:
        records = self._current_records(con)
        previous = records[-1]["event"] if records else None
        return self._expected_event(
            binding, kind, len(records) + 1, previous, trust, now, max_age, context,
        )

    def prepare_activation(
        self, binding: str, trust: TrustSnapshot, *, now: int, max_age: int,
        context: dict[str, Any] | None = None,
    ) -> dict[str, Any]:
        with self.connect() as con:
            return self._prepare(
                con, binding, "ACTIVATION", trust, now=now, max_age=max_age, context=context,
            )

    def prepare_activation_in_transaction(
        self, con, binding: str, trust: TrustSnapshot, *, now: int, max_age: int,
        context: dict[str, Any] | None = None,
    ) -> dict[str, Any]:
        return self._prepare(
            con, binding, "ACTIVATION", trust, now=now, max_age=max_age, context=context,
        )

    def activate(
        self, declaration: dict[str, Any], attestation: dict[str, Any],
        attachments: dict[str, bytes], trust: TrustSnapshot, *, now: int, max_age: int,
    ) -> dict[str, Any]:
        return self._append(
            declaration, attestation, attachments, trust,
            now=now, max_age=max_age, kind="ACTIVATION",
        )

    def activate_in_transaction(
        self, con, declaration: dict[str, Any], attestation: dict[str, Any],
        attachments: dict[str, bytes], trust: TrustSnapshot, *, now: int, max_age: int,
    ) -> tuple[dict[str, Any], str]:
        return self._append_in_transaction(
            con, declaration, attestation, attachments, trust,
            now=now, max_age=max_age, kind="ACTIVATION",
        )

    def prepare_observation(
        self, binding: str, trust: TrustSnapshot, *, now: int, max_age: int,
        context: dict[str, Any] | None = None,
    ) -> dict[str, Any]:
        with self.connect() as con:
            return self._prepare(
                con, binding, "OBSERVATION", trust, now=now, max_age=max_age, context=context,
            )

    def prepare_observation_in_transaction(
        self, con, binding: str, trust: TrustSnapshot, *, now: int, max_age: int,
        context: dict[str, Any] | None = None,
    ) -> dict[str, Any]:
        return self._prepare(
            con, binding, "OBSERVATION", trust, now=now, max_age=max_age, context=context,
        )

    def record_observation(
        self, declaration: dict[str, Any], attestation: dict[str, Any],
        attachments: dict[str, bytes], trust: TrustSnapshot, *, now: int, max_age: int,
    ) -> dict[str, Any]:
        return self._append(
            declaration, attestation, attachments, trust,
            now=now, max_age=max_age, kind="OBSERVATION",
        )

    def record_observation_in_transaction(
        self, con, declaration: dict[str, Any], attestation: dict[str, Any],
        attachments: dict[str, bytes], trust: TrustSnapshot, *, now: int, max_age: int,
    ) -> tuple[dict[str, Any], str]:
        return self._append_in_transaction(
            con, declaration, attestation, attachments, trust,
            now=now, max_age=max_age, kind="OBSERVATION",
        )

    def history(self, activation: str | None = None) -> list[dict[str, Any]]:
        if activation is not None:
            _digest(activation, "LIFECYCLE_ACTIVATION_IDENTITY")
        with self.connect() as con:
            records = self._current_records(con)
            return [self._receipt(record) for record in records
                    if activation is None or record["body"]["activation"] == activation]

    def current(
        self, binding: str, trust: TrustSnapshot, *, now: int, max_age: int,
    ) -> dict[str, Any]:
        with self.connect() as con:
            records = self._current_records(con)
        identities = self._identities(binding)
        activation = method_profile_activation_identity(identities)
        selected = [record for record in records
                    if record["body"]["activation"] == activation]
        require(any(record["body"]["kind"] == "ACTIVATION" for record in selected),
                "LIFECYCLE_NOT_ACTIVATED")
        lifecycle = UnifiedAdmissionRegistry.effective_lifecycle(
            self.admission, binding, trust, now=now, max_age=max_age,
        )
        return {
            "activation": activation,
            "history_head": self._head,
            "authenticated_events": len(selected),
            "lifecycle": lifecycle,
            **_limits(),
        }
