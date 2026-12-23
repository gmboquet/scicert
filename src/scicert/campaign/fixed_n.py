"""Authenticated fixed-N sample registration and protected campaign outcomes.

The campaign layer binds a frozen sample membership to the durable generation,
source-exposure and feedback transitions in :mod:`scicert.campaign.lineage`.
It establishes local commit order for the declared fixed-N scope only; declared
times are not an external chronology and no training or admission claim follows.
"""
from __future__ import annotations

from copy import deepcopy
import re
from typing import Any

from .database import append_event, audit_chain
from .lineage import TrainingLineage, _attachments, _identity, _result, _stored_attestation
from ..core.codec import canonical, decode
from ..core.errors import require
from ..evidence.attestations import verify_attestation
from ..policy.trust_snapshot import TrustSnapshot


_PARTITIONS = {"fit", "calibration", "confirmation"}
_PROTOCOL_FIELDS = {
    "format", "campaign", "protocol", "generation", "model", "source",
    "fit", "calibration", "confirmation", "stopping", "samples",
}
_RUN_FIELDS = {
    "format", "run_id", "protocol", "generation", "sample_index", "specimen",
    "agent", "registered_at",
}
_SAMPLE_FIELDS = {"index", "specimen", "observation", "partition"}
_OUTCOME_FIELDS = {"status", "reward_id", "diagnostic"}


def _text(value: Any, code: str) -> str:
    require(type(value) is str and bool(value), code)
    return value


def _digest(value: Any, code: str) -> str:
    require(type(value) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", value) is not None,
            code)
    return value


def _protocol_declaration(value: Any) -> dict[str, Any]:
    require(type(value) is dict and set(value) == _PROTOCOL_FIELDS,
            "FIXED_N_PROTOCOL_FIELDS")
    require(value["format"] == "scicert-controlled-fixed-n-protocol/0.1",
            "FIXED_N_PROTOCOL_FORMAT")
    _text(value["campaign"], "FIXED_N_CAMPAIGN")
    for key in ("protocol", "generation", "model", "source", *sorted(_PARTITIONS)):
        _digest(value[key], "FIXED_N_AUTHORITY_IDENTITY")
    stopping = value["stopping"]
    require(type(stopping) is dict and set(stopping) == {"rule", "sample_size"} and
            stopping["rule"] == "fixed-n" and type(stopping["sample_size"]) is int and
            stopping["sample_size"] >= 1, "FIXED_N_STOPPING")
    samples = value["samples"]
    require(type(samples) is list and len(samples) == stopping["sample_size"],
            "FIXED_N_SAMPLE_SIZE")
    indices, specimens, observations, partitions = [], [], [], set()
    for sample in samples:
        require(type(sample) is dict and set(sample) == _SAMPLE_FIELDS,
                "FIXED_N_SAMPLE_FIELDS")
        require(type(sample["index"]) is int and sample["index"] >= 0,
                "FIXED_N_SAMPLE_INDEX")
        _text(sample["specimen"], "FIXED_N_SPECIMEN")
        _digest(sample["observation"], "FIXED_N_OBSERVATION")
        require(sample["partition"] in _PARTITIONS, "FIXED_N_PARTITION")
        indices.append(sample["index"])
        specimens.append(sample["specimen"])
        observations.append(sample["observation"])
        partitions.add(sample["partition"])
    require(sorted(indices) == list(range(stopping["sample_size"])),
            "FIXED_N_SAMPLE_MEMBERSHIP")
    require(len(set(specimens)) == len(specimens), "DUPLICATE_SPECIMEN_MEMBERSHIP")
    require(len(set(observations)) == len(observations), "OBSERVATION_REUSE")
    require(partitions == _PARTITIONS, "FIXED_N_PARTITION_MEMBERSHIP")
    return value


def _run_declaration(value: Any) -> dict[str, Any]:
    require(type(value) is dict and set(value) == _RUN_FIELDS, "FIXED_N_RUN_FIELDS")
    require(value["format"] == "scicert-controlled-fixed-n-run/0.1", "FIXED_N_RUN_FORMAT")
    for key in ("run_id", "specimen", "agent"):
        _text(value[key], "FIXED_N_RUN_IDENTITY")
    for key in ("protocol", "generation"):
        _digest(value[key], "FIXED_N_RUN_AUTHORITY")
    require(type(value["sample_index"]) is int and value["sample_index"] >= 0,
            "FIXED_N_SAMPLE_INDEX")
    require(type(value["registered_at"]) is int and value["registered_at"] >= 0,
            "REGISTRATION_TIME")
    return value


def _outcome(value: Any) -> dict[str, Any]:
    require(type(value) is dict and set(value) == _OUTCOME_FIELDS,
            "FIXED_N_OUTCOME_FIELDS")
    require(value["status"] in {"COMPLETED", "FAILED", "ABORTED"},
            "FIXED_N_OUTCOME_STATUS")
    _text(value["reward_id"], "REWARD_IDENTITY")
    require(value["diagnostic"] is None or type(value["diagnostic"]) is str,
            "FAILURE_DIAGNOSTIC")
    if value["status"] == "FAILED":
        _text(value["diagnostic"], "FAILURE_DIAGNOSTIC")
    return value


class ControlledFixedNCampaign(TrainingLineage):
    """Fixed-N campaign metadata sharing the lineage store and audit chain."""

    def __init__(self, path, *, read_only=False, evaluator_registry=None) -> None:
        super().__init__(path, read_only=read_only, evaluator_registry=evaluator_registry)
        if read_only:
            return
        with self.transaction() as con:
            con.execute(
                "CREATE TABLE IF NOT EXISTS fixed_n_protocol ("
                "singleton INTEGER PRIMARY KEY CHECK(singleton=1), protocol TEXT UNIQUE NOT NULL, "
                "declaration BLOB NOT NULL, attestation BLOB NOT NULL, "
                "review_payload BLOB NOT NULL, review_signature BLOB NOT NULL, "
                "sealed INTEGER NOT NULL DEFAULT 0)"
            )
            con.execute(
                "CREATE TABLE IF NOT EXISTS fixed_n_runs ("
                "run_id TEXT PRIMARY KEY, run TEXT UNIQUE NOT NULL, protocol TEXT NOT NULL, "
                "generation TEXT NOT NULL, sample_index INTEGER NOT NULL, specimen TEXT NOT NULL, "
                "status TEXT NOT NULL, declaration BLOB NOT NULL, attestation BLOB NOT NULL, "
                "origin_payload BLOB NOT NULL, origin_signature BLOB NOT NULL, "
                "FOREIGN KEY(protocol) REFERENCES fixed_n_protocol(protocol), "
                "FOREIGN KEY(generation) REFERENCES lineage_generations(generation))"
            )
            con.execute(
                "CREATE TABLE IF NOT EXISTS fixed_n_exposures ("
                "exposure TEXT PRIMARY KEY, run TEXT UNIQUE NOT NULL, specimen TEXT UNIQUE NOT NULL, "
                "protocol TEXT NOT NULL, sample_index INTEGER NOT NULL, "
                "FOREIGN KEY(exposure) REFERENCES lineage_exposures(exposure), "
                "FOREIGN KEY(run) REFERENCES fixed_n_runs(run), "
                "FOREIGN KEY(protocol) REFERENCES fixed_n_protocol(protocol))"
            )
            con.execute(
                "CREATE TABLE IF NOT EXISTS fixed_n_outcomes ("
                "feedback TEXT PRIMARY KEY, run TEXT UNIQUE NOT NULL, reward_id TEXT UNIQUE NOT NULL, "
                "status TEXT NOT NULL, outcome_digest TEXT NOT NULL, "
                "FOREIGN KEY(feedback) REFERENCES lineage_feedback(feedback), "
                "FOREIGN KEY(run) REFERENCES fixed_n_runs(run))"
            )

    @staticmethod
    def _limits() -> dict[str, Any]:
        return {
            "scope": "authenticated-declared-fixed-n-local-ledger-only",
            "external_chronology_established": False,
            "global_completeness_established": False,
            "training_readiness_established": False,
            "production_admission_established": False,
            "qualification_status": "NOT_QUALIFIED",
        }

    @staticmethod
    def _verify_protocol(declaration, attestation, attachments, trust, *,
                         evaluation_time: int, max_age: int | None, withdrawn) -> None:
        _protocol_declaration(declaration)
        identity = _identity(declaration)
        body = verify_attestation(
            attestation, attachments, trust.issuers, subject=identity,
            purpose="protocol-commitment", evaluation_time=evaluation_time,
            max_age=max_age, withdrawn=withdrawn,
        )
        expected = {
            "format": "scicert-controlled-fixed-n-protocol-commitment/0.1",
            "declaration": identity, "decision": "FREEZE",
            **{key: declaration[key] for key in _PROTOCOL_FIELDS - {"format"}},
        }
        require(body == expected, "FIXED_N_PROTOCOL_COMMITMENT_MISMATCH")

    def _protocol(self, con, trust: TrustSnapshot):
        row = con.execute(
            "SELECT protocol,declaration,attestation,review_payload,review_signature "
            "FROM fixed_n_protocol WHERE singleton=1"
        ).fetchone()
        require(row is not None, "FIXED_N_PROTOCOL_REQUIRED")
        protocol, raw_declaration, raw_attestation, payload, signature = row
        declaration = decode(raw_declaration)
        require(_identity(declaration) == protocol, "FIXED_N_PROTOCOL_HISTORY_CORRUPTION")
        attestation, attachments = _stored_attestation(raw_attestation, payload, signature)
        self._verify_protocol(
            declaration, attestation, attachments, trust,
            evaluation_time=attestation["issued_at"], max_age=None, withdrawn=(),
        )
        generation, _ = self._generation(con, declaration["generation"], trust)
        self._evaluator_authority(generation, trust)
        require(attestation["signer_id"] != generation["evaluator"],
                "FIXED_N_PROTOCOL_HISTORY_CORRUPTION")
        require(declaration["generation"] not in trust.withdrawn and
                generation["evaluator"] not in trust.withdrawn and
                all(generation[key] not in trust.withdrawn
                    for key in ("proposal", "task_policy", "reward_policy")),
                "WITHDRAWN_GENERATION")
        return declaration, attestation

    @staticmethod
    def _require_current_protocol(declaration: dict[str, Any], trust: TrustSnapshot) -> None:
        identity = _identity(declaration)
        require(identity not in trust.withdrawn and declaration["protocol"] not in trust.withdrawn,
                "WITHDRAWN_PROTOCOL")
        require(declaration["model"] not in trust.withdrawn, "WITHDRAWN_MODEL")
        require(declaration["source"] not in trust.withdrawn, "WITHDRAWN_SOURCE")
        require(all(declaration[key] not in trust.withdrawn for key in _PARTITIONS),
                "WITHDRAWN_PARTITION")

    def _protocol_receipt(self, declaration, attestation) -> dict[str, Any]:
        return {
            "format": "scicert-controlled-fixed-n-protocol-receipt/0.1",
            "protocol_record": _identity(declaration), "campaign": declaration["campaign"],
            "protocol": declaration["protocol"], "generation": declaration["generation"],
            "model": declaration["model"], "source": declaration["source"],
            "fit": declaration["fit"], "calibration": declaration["calibration"],
            "confirmation": declaration["confirmation"],
            "stopping": deepcopy(declaration["stopping"]),
            "samples": deepcopy(declaration["samples"]), "reviewer": attestation["signer_id"],
            **self._limits(),
        }

    def freeze_protocol(
        self, declaration: dict[str, Any], attestation: dict[str, Any],
        attachments: dict[str, bytes], trust: TrustSnapshot, *, now: int, max_age: int,
    ) -> dict[str, Any]:
        """Freeze exact fixed-N membership before any run outcome is admitted."""
        self._fresh(trust, now, max_age)
        self._verify_protocol(
            declaration, attestation, attachments, trust,
            evaluation_time=now, max_age=max_age, withdrawn=trust.withdrawn,
        )
        identity = _identity(declaration)
        retained = _attachments(attestation, attachments)
        raw_declaration, raw_attestation = canonical(declaration), canonical(attestation)
        with self.transaction() as con:
            audit_chain(con)
            generation, _ = self._generation(con, declaration["generation"], trust)
            self._evaluator_authority(generation, trust)
            require(attestation["signer_id"] != generation["evaluator"],
                    "EVALUATOR_PROTOCOL_SELF_COMMITMENT")
            require(declaration["generation"] not in trust.withdrawn and
                    generation["evaluator"] not in trust.withdrawn and
                    all(generation[key] not in trust.withdrawn
                        for key in ("proposal", "task_policy", "reward_policy")),
                    "WITHDRAWN_GENERATION")
            self._require_current_protocol(declaration, trust)
            old = con.execute(
                "SELECT declaration,attestation,review_payload,review_signature "
                "FROM fixed_n_protocol WHERE singleton=1"
            ).fetchone()
            if old is not None:
                require(old == (raw_declaration, raw_attestation,
                                retained[attestation["payload"]["sha256"]],
                                retained[attestation["signature"]["sha256"]]),
                        "FROZEN_PROTOCOL_CONFLICT")
                return _result("EXISTING", self._protocol_receipt(declaration, attestation))
            con.execute(
                "INSERT INTO fixed_n_protocol VALUES (1,?,?,?,?,?,0)",
                (identity, raw_declaration, raw_attestation,
                 retained[attestation["payload"]["sha256"]],
                 retained[attestation["signature"]["sha256"]]),
            )
            append_event(con, "fixed-n-protocol-frozen", {
                "protocol_record": identity, "campaign": declaration["campaign"],
                "protocol": declaration["protocol"], "generation": declaration["generation"],
                "sample_size": declaration["stopping"]["sample_size"],
            })
            return _result("RECORDED", self._protocol_receipt(declaration, attestation))

    @staticmethod
    def _verify_run(declaration, attestation, attachments, trust, *,
                    evaluation_time: int, max_age: int | None, withdrawn) -> None:
        _run_declaration(declaration)
        identity = _identity(declaration)
        body = verify_attestation(
            attestation, attachments, trust.issuers, subject=identity, purpose="origin",
            evaluation_time=evaluation_time, max_age=max_age, withdrawn=withdrawn,
        )
        expected = {
            "format": "scicert-controlled-fixed-n-run-registration/0.1",
            "declaration": identity, "decision": "REGISTER",
            **{key: declaration[key] for key in _RUN_FIELDS - {"format"}},
        }
        require(body == expected and attestation["signer_id"] == declaration["agent"],
                "FIXED_N_RUN_ORIGIN_MISMATCH")

    def _run(self, con, run_id: str, trust: TrustSnapshot):
        row = con.execute(
            "SELECT run,declaration,attestation,origin_payload,origin_signature,status "
            "FROM fixed_n_runs WHERE run_id=?", (run_id,),
        ).fetchone()
        require(row is not None, "UNREGISTERED_RUN")
        identity, raw_declaration, raw_attestation, payload, signature, status = row
        declaration = decode(raw_declaration)
        require(_identity(declaration) == identity and declaration["run_id"] == run_id,
                "FIXED_N_RUN_HISTORY_CORRUPTION")
        attestation, attachments = _stored_attestation(raw_attestation, payload, signature)
        self._verify_run(
            declaration, attestation, attachments, trust,
            evaluation_time=attestation["issued_at"], max_age=None, withdrawn=(),
        )
        return declaration, attestation, identity, status

    @staticmethod
    def _sample(protocol: dict[str, Any], run: dict[str, Any]) -> dict[str, Any]:
        require(run["protocol"] == _identity(protocol), "FIXED_N_PROTOCOL_MISMATCH")
        require(run["generation"] == protocol["generation"], "STALE_GENERATION")
        index = run["sample_index"]
        require(index < len(protocol["samples"]), "FIXED_N_SAMPLE_MEMBERSHIP")
        samples = protocol["samples"]
        sample = samples[index]
        if sample["index"] != index:
            sample = next((item for item in samples if item["index"] == index), None)
        require(sample is not None and sample["specimen"] == run["specimen"],
                "FIXED_N_SAMPLE_MEMBERSHIP")
        return sample

    def _run_receipt(self, run, protocol, sample, run_identity) -> dict[str, Any]:
        return {
            "format": "scicert-controlled-fixed-n-run-receipt/0.1",
            "run": run_identity, "run_id": run["run_id"], "protocol": run["protocol"],
            "generation": run["generation"], "model": protocol["model"],
            "source": protocol["source"], "sample_index": run["sample_index"],
            "specimen": run["specimen"], "observation": sample["observation"],
            "partition": sample["partition"], "partition_identity": protocol[sample["partition"]],
            "agent": run["agent"], "registered_at": run["registered_at"],
            **self._limits(),
        }

    def register_run(
        self, declaration: dict[str, Any], attestation: dict[str, Any],
        attachments: dict[str, bytes], trust: TrustSnapshot, *, now: int, max_age: int,
    ) -> dict[str, Any]:
        """Register every attempted run before the first campaign outcome."""
        self._fresh(trust, now, max_age)
        self._verify_run(
            declaration, attestation, attachments, trust,
            evaluation_time=now, max_age=max_age, withdrawn=trust.withdrawn,
        )
        identity = _identity(declaration)
        retained = _attachments(attestation, attachments)
        raw_declaration, raw_attestation = canonical(declaration), canonical(attestation)
        with self.transaction() as con:
            audit_chain(con)
            protocol, _ = self._protocol(con, trust)
            self._require_current_protocol(protocol, trust)
            sample = self._sample(protocol, declaration)
            old = con.execute(
                "SELECT run,declaration,attestation,origin_payload,origin_signature "
                "FROM fixed_n_runs WHERE run_id=?", (declaration["run_id"],),
            ).fetchone()
            if old is not None:
                require(old == (identity, raw_declaration, raw_attestation,
                                retained[attestation["payload"]["sha256"]],
                                retained[attestation["signature"]["sha256"]]),
                        "IDEMPOTENCY_CONFLICT")
                return _result("EXISTING", self._run_receipt(declaration, protocol, sample, identity))
            require(con.execute("SELECT sealed FROM fixed_n_protocol").fetchone()[0] == 0,
                    "CAMPAIGN_SEALED")
            require(con.execute("SELECT count(*) FROM fixed_n_outcomes").fetchone()[0] == 0,
                    "POST_OUTCOME_REGISTRATION")
            con.execute(
                "INSERT INTO fixed_n_runs VALUES (?,?,?,?,?,?,'REGISTERED',?,?,?,?)",
                (declaration["run_id"], identity, declaration["protocol"],
                 declaration["generation"], declaration["sample_index"],
                 declaration["specimen"], raw_declaration, raw_attestation,
                 retained[attestation["payload"]["sha256"]],
                 retained[attestation["signature"]["sha256"]]),
            )
            append_event(con, "fixed-n-run-registered", {
                "run": identity, "run_id": declaration["run_id"],
                "protocol": declaration["protocol"], "generation": declaration["generation"],
                "sample_index": declaration["sample_index"], "specimen": declaration["specimen"],
            })
            return _result("RECORDED", self._run_receipt(declaration, protocol, sample, identity))

    def _exposure_receipt_for_run(self, lineage_receipt, run, protocol, sample, run_identity):
        return {
            "format": "scicert-controlled-fixed-n-exposure-receipt/0.1",
            "exposure": lineage_receipt["exposure"], "run": run_identity,
            "run_id": run["run_id"], "protocol": run["protocol"],
            "generation": run["generation"], "model": protocol["model"],
            "source": protocol["source"], "observation": sample["observation"],
            "sample_index": run["sample_index"], "specimen": run["specimen"],
            "partition": sample["partition"], "partition_identity": protocol[sample["partition"]],
            "exposed_at": lineage_receipt["exposed_at"], **self._limits(),
        }

    def expose_run(
        self, declaration: dict[str, Any], attestation: dict[str, Any],
        attachments: dict[str, bytes], trust: TrustSnapshot, *, now: int, max_age: int,
    ) -> dict[str, Any]:
        """Bind and durably expose one registered run before its confirmation."""
        self._fresh(trust, now, max_age)
        self._verify_exposure(
            declaration, attestation, attachments, trust,
            evaluation_time=now, max_age=max_age, withdrawn=trust.withdrawn,
        )
        exposure = _identity(declaration)
        with self.transaction() as con:
            audit_chain(con)
            run, _, run_identity, _ = self._run(con, declaration["event_id"], trust)
            protocol, _ = self._protocol(con, trust)
            self._require_current_protocol(protocol, trust)
            sample = self._sample(protocol, run)
            expected = {
                "format": "scicert-training-exposure/0.1", "event_id": run["run_id"],
                "generation": run["generation"], "source": sample["observation"],
                "parents": [], "agent": run["agent"], "exposed_at": declaration["exposed_at"],
            }
            require(declaration == expected, "RUN_EXPOSURE_MISMATCH")
            require(declaration["exposed_at"] >= run["registered_at"], "EXPOSURE_CHRONOLOGY")
            controlled_old = con.execute(
                "SELECT run,specimen,protocol,sample_index FROM fixed_n_exposures WHERE exposure=?",
                (exposure,),
            ).fetchone()
            if controlled_old is None:
                require(con.execute(
                    "SELECT 1 FROM fixed_n_exposures WHERE run=?", (run_identity,),
                ).fetchone() is None, "DUPLICATE_RUN_EXPOSURE")
                require(con.execute(
                    "SELECT 1 FROM fixed_n_exposures WHERE specimen=?", (run["specimen"],),
                ).fetchone() is None, "DUPLICATE_SPECIMEN_EXPOSURE")
            lineage = self._record_exposure(con, declaration, attestation, attachments, trust, now=now)
            receipt = self._exposure_receipt_for_run(
                lineage["receipt"], run, protocol, sample, run_identity,
            )
            if controlled_old is not None:
                require(controlled_old == (run_identity, run["specimen"], run["protocol"],
                                           run["sample_index"]),
                        "FIXED_N_EXPOSURE_HISTORY_CORRUPTION")
                return _result("EXISTING", receipt)
            con.execute(
                "INSERT INTO fixed_n_exposures VALUES (?,?,?,?,?)",
                (exposure, run_identity, run["specimen"], run["protocol"], run["sample_index"]),
            )
            con.execute("UPDATE fixed_n_runs SET status='EXPOSED' WHERE run=?", (run_identity,))
            append_event(con, "fixed-n-run-exposed", {
                "exposure": exposure, "run": run_identity, "run_id": run["run_id"],
                "specimen": run["specimen"], "partition": sample["partition"],
            })
            return _result("RECORDED", receipt)

    def _outcome_receipt(self, lineage_receipt, run, protocol, sample, run_identity):
        return {
            "format": "scicert-controlled-fixed-n-outcome-receipt/0.1",
            "feedback_record": lineage_receipt["feedback_record"],
            "exposure": lineage_receipt["exposure"], "run": run_identity,
            "run_id": run["run_id"], "protocol": run["protocol"],
            "generation": run["generation"], "model": protocol["model"],
            "source": protocol["source"], "observation": sample["observation"],
            "sample_index": run["sample_index"], "specimen": run["specimen"],
            "partition": sample["partition"], "partition_identity": protocol[sample["partition"]],
            "feedback": deepcopy(lineage_receipt["feedback"]),
            "feedback_at": lineage_receipt["feedback_at"], **self._limits(),
        }

    def record_run_feedback(
        self, declaration: dict[str, Any], attestation: dict[str, Any],
        attachments: dict[str, bytes], trust: TrustSnapshot, *, now: int, max_age: int,
    ) -> dict[str, Any]:
        """Reveal an outcome only after its exact durable campaign exposure."""
        self._fresh(trust, now, max_age)
        _outcome(declaration.get("feedback") if type(declaration) is dict else None)
        self._verify_feedback(
            declaration, attestation, attachments, trust,
            evaluation_time=now, max_age=max_age, withdrawn=trust.withdrawn,
        )
        with self.transaction() as con:
            audit_chain(con)
            return self._record_run_feedback(con, declaration, attestation, attachments, trust)

    def _record_run_feedback(self, con, declaration, attestation, attachments, trust):
        """Record one verified outcome inside a caller-owned atomic transaction."""
        feedback = _identity(declaration)
        row = con.execute(
            "SELECT run,sample_index FROM fixed_n_exposures WHERE exposure=?",
            (declaration["exposure"],),
        ).fetchone()
        require(row is not None, "EXPOSURE_REQUIRED")
        run_identity, sample_index = row
        stored = con.execute("SELECT run_id FROM fixed_n_runs WHERE run=?", (run_identity,)).fetchone()
        require(stored is not None, "FIXED_N_RUN_HISTORY_CORRUPTION")
        run, _, stored_identity, _ = self._run(con, stored[0], trust)
        require(stored_identity == run_identity and run["sample_index"] == sample_index,
                "FIXED_N_RUN_HISTORY_CORRUPTION")
        protocol, _ = self._protocol(con, trust)
        self._require_current_protocol(protocol, trust)
        sample = self._sample(protocol, run)
        require(declaration["event_id"] == run["run_id"] + ":feedback",
                "RUN_FEEDBACK_MISMATCH")
        controlled_old = con.execute(
            "SELECT run,reward_id,status,outcome_digest FROM fixed_n_outcomes WHERE feedback=?",
            (feedback,),
        ).fetchone()
        if controlled_old is None:
            require(con.execute(
                "SELECT 1 FROM fixed_n_outcomes WHERE run=?", (run_identity,),
            ).fetchone() is None, "DUPLICATE_RUN_FEEDBACK")
            require(con.execute(
                "SELECT 1 FROM fixed_n_outcomes WHERE reward_id=?",
                (declaration["feedback"]["reward_id"],),
            ).fetchone() is None, "DUPLICATE_REWARD_ID")
        lineage = self._record_feedback(con, declaration, attestation, attachments, trust)
        receipt = self._outcome_receipt(lineage["receipt"], run, protocol, sample, run_identity)
        outcome_digest = _identity(declaration["feedback"])
        if controlled_old is not None:
            require(controlled_old == (run_identity, declaration["feedback"]["reward_id"],
                                       declaration["feedback"]["status"], outcome_digest),
                    "FIXED_N_OUTCOME_HISTORY_CORRUPTION")
            return _result("EXISTING", receipt)
        con.execute(
            "INSERT INTO fixed_n_outcomes VALUES (?,?,?,?,?)",
            (feedback, run_identity, declaration["feedback"]["reward_id"],
             declaration["feedback"]["status"], outcome_digest),
        )
        con.execute("UPDATE fixed_n_runs SET status=? WHERE run=?",
                    (declaration["feedback"]["status"], run_identity))
        append_event(con, "fixed-n-outcome-recorded", {
            "feedback": feedback, "run": run_identity, "run_id": run["run_id"],
            "reward_id": declaration["feedback"]["reward_id"],
            "status": declaration["feedback"]["status"],
        })
        return _result("RECORDED", receipt)

    def record_run_feedback_batch(
        self, records: list[tuple[dict[str, Any], dict[str, Any], dict[str, bytes]]],
        trust: TrustSnapshot, *, now: int, max_age: int,
    ) -> list[dict[str, Any]]:
        """Atomically record ordered direct outcomes with per-record evidence.

        Every signature, exposure, duplicate, withdrawal and chronology check is
        retained. Batching removes only repeated transaction syncs and whole-chain
        scans; it never replaces per-record lineage or audit events with a summary.
        """
        self._fresh(trust, now, max_age)
        require(type(records) in {list, tuple}, "FIXED_N_BATCH_RECORDS")
        for record in records:
            require(type(record) in {list, tuple} and len(record) == 3,
                    "FIXED_N_BATCH_RECORD")
            declaration, attestation, attachments = record
            _outcome(declaration.get("feedback") if type(declaration) is dict else None)
            self._verify_feedback(
                declaration, attestation, attachments, trust,
                evaluation_time=now, max_age=max_age, withdrawn=trust.withdrawn,
            )
        if not records:
            return []
        with self.transaction() as con:
            audit_chain(con)
            return [
                self._record_run_feedback(con, declaration, attestation, attachments, trust)
                for declaration, attestation, attachments in records
            ]

    def summary(self) -> dict[str, Any]:
        """Return declared-scope counts without inferring global completeness."""
        with self.read_transaction() as con:
            base = self._snapshot(con)
            protocol_row = con.execute(
                "SELECT protocol,declaration,sealed FROM fixed_n_protocol WHERE singleton=1"
            ).fetchone()
            if protocol_row is None:
                fixed_n = None
            else:
                protocol = decode(protocol_row[1])
                size = protocol["stopping"]["sample_size"]
                registered = con.execute("SELECT count(*) FROM fixed_n_runs").fetchone()[0]
                exposed = con.execute("SELECT count(*) FROM fixed_n_exposures").fetchone()[0]
                outcomes = dict(con.execute(
                    "SELECT status,count(*) FROM fixed_n_outcomes GROUP BY status"
                ).fetchall())
                partitions = {partition: 0 for partition in sorted(_PARTITIONS)}
                sample_partitions = {sample["index"]: sample["partition"] for sample in protocol["samples"]}
                exposed_indices = con.execute(
                    "SELECT sample_index FROM fixed_n_exposures"
                ).fetchall()
                for (index,) in exposed_indices:
                    require(0 <= index < size and index in sample_partitions, "FIXED_N_EXPOSURE_HISTORY_CORRUPTION")
                    partitions[sample_partitions[index]] += 1
                complete = (
                    registered == size and exposed == size and sum(outcomes.values()) == size
                )
                fixed_n = {
                    "protocol_record": protocol_row[0], "campaign": protocol["campaign"],
                    "sample_size": size, "registered_runs": registered,
                    "exposed_specimens": exposed, "outcomes": outcomes,
                    "partition_exposures": partitions,
                    "declared_scope_complete": complete,
                    "sealed": bool(protocol_row[2]),
                }
            return {
                **base, "fixed_n": fixed_n,
                "training_readiness_established": False,
                "production_admission_established": False,
            }

    def seal(self, trust: TrustSnapshot, *, now: int, max_age: int) -> str:
        """Seal only a completely recorded declared sample, including failures."""
        self._fresh(trust, now, max_age)
        with self.transaction() as con:
            audit_chain(con)
            protocol, _ = self._protocol(con, trust)
            self._require_current_protocol(protocol, trust)
            if con.execute("SELECT sealed FROM fixed_n_protocol").fetchone()[0]:
                return "EXISTING"
            size = protocol["stopping"]["sample_size"]
            registered = con.execute("SELECT count(*) FROM fixed_n_runs").fetchone()[0]
            exposed = con.execute("SELECT count(*) FROM fixed_n_exposures").fetchone()[0]
            outcomes = con.execute("SELECT count(*) FROM fixed_n_outcomes").fetchone()[0]
            require(registered == size and exposed == size and outcomes == size,
                    "INCOMPLETE_FIXED_N_SCOPE")
            con.execute("UPDATE fixed_n_protocol SET sealed=1 WHERE singleton=1")
            append_event(con, "fixed-n-campaign-sealed", {
                "protocol_record": _identity(protocol), "sample_size": size,
                "declared_scope_complete": True, "global_completeness_established": False,
            })
            return "SEALED"
