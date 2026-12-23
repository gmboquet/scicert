"""Durable authenticated generation, source-exposure and feedback lineage.

This bounded store establishes local commit order only: an exposure is durable
before its feedback can be recorded or returned. Declared timestamps are not
externally anchored, and current trust withdrawal never rewrites stored history.
"""
from __future__ import annotations

from copy import deepcopy
from contextlib import nullcontext
from io import BytesIO
from pathlib import Path
import re
from time import time
from typing import Any

from .database import Database, append_event, audit_chain
from ..core.budget import Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.method_governance import UnifiedAdmissionRegistry
from ..evidence.attestations import verify_attestation
from ..policy.trust_snapshot import TrustSnapshot, read_trust_snapshot


GENERATION_FORMAT = "scicert-training-generation/0.1"
GOVERNED_GENERATION_FORMAT = "scicert-training-generation/0.2"
_GENERATION_FIELDS = {"format", "evaluator", "proposal", "task_policy", "reward_policy"}
_EVALUATOR_FIELDS = {"evaluator_admission", "evaluator_program"}
_EXPOSURE_FIELDS = {
    "format", "event_id", "generation", "source", "parents", "agent", "exposed_at",
}
_HOLDOUT_FORMAT = "scicert-training-holdout/0.1"
_JSON_HOLDOUT_FORMAT = "scicert-training-holdout/0.2"
_MIXED_HOLDOUT_FORMAT = "scicert-training-holdout/0.3"
_CONFIRMATION_FORMAT = "scicert-training-exposure/0.2"
ACCESS_FORMAT = "scicert-training-exposure/0.3"
ACCESS_REQUEST = "scicert-training-source-access-request/1"
_ACCESS_KINDS = ("tool-retrieval", "debugging", "expert-correction", "derived-label", "selection")
_ACCESS_ALIAS_SQL = (
    "CASE WHEN json_valid(CAST(declaration AS TEXT)) "
    "THEN json_extract(CAST(declaration AS TEXT),'$.access.canonical_source') END"
)
_HOLDOUT_FIELDS = {
    "format", "family", "members", "generation", "checkpoint", "agent", "prior_access",
    "suite_digest", "purpose",
}
_FEEDBACK_FIELDS = {"format", "event_id", "exposure", "feedback", "feedback_at"}
_EMPIRICAL_SETTLEMENT_EVENT = "training-empirical-reward-settled"


def _text(value: Any, code: str) -> str:
    require(type(value) is str and bool(value), code)
    return value


def _digest(value: Any, code: str) -> str:
    require(type(value) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", value) is not None,
            code)
    return value


def _identity(declaration: dict[str, Any]) -> str:
    return raw_digest(canonical(declaration))


def _generation_declaration(value: Any) -> dict[str, Any]:
    require(type(value) is dict, "GENERATION_DECLARATION_FIELDS")
    version = value.get("format")
    require(version in (GENERATION_FORMAT, GOVERNED_GENERATION_FORMAT),
            "GENERATION_DECLARATION_FORMAT")
    fields = _GENERATION_FIELDS | (_EVALUATOR_FIELDS if version == GOVERNED_GENERATION_FORMAT else set())
    require(set(value) == fields, "GENERATION_DECLARATION_FIELDS")
    _text(value["evaluator"], "GENERATION_EVALUATOR")
    for key in sorted(fields - {"format", "evaluator"}):
        _digest(value[key], "GENERATION_AUTHORITY_IDENTITY")
    return value


def _exposure_declaration(value: Any) -> dict[str, Any]:
    require(type(value) is dict, "EXPOSURE_DECLARATION_FIELDS")
    version = value.get("format")
    require(version in ("scicert-training-exposure/0.1", _CONFIRMATION_FORMAT, ACCESS_FORMAT),
            "EXPOSURE_DECLARATION_FORMAT")
    fields = _EXPOSURE_FIELDS
    if version == _CONFIRMATION_FORMAT or (version == ACCESS_FORMAT and "holdout" in value):
        fields = fields | {"holdout"}
        _digest(value.get("holdout"), "HOLDOUT_IDENTITY")
    if version == ACCESS_FORMAT:
        fields = fields | {"access"}
        access = value.get("access")
        require(type(access) is dict and set(access) == {"kind", "tool", "request", "canonical_source"} and
                access["kind"] in _ACCESS_KINDS, "SOURCE_ACCESS_FIELDS")
        for key in ("tool", "request"):
            _digest(access[key], "SOURCE_ACCESS_IDENTITY")
        if access["canonical_source"] is not None:
            _digest(access["canonical_source"], "SOURCE_ACCESS_IDENTITY")
    require(set(value) == fields, "EXPOSURE_DECLARATION_FIELDS")
    for key in ("event_id", "agent"):
        _text(value[key], "EXPOSURE_IDENTITY")
    for key in ("generation", "source"):
        _digest(value[key], "EXPOSURE_IDENTITY")
    require(type(value["parents"]) is list and
            all(type(parent) is str and
                re.fullmatch(r"sha256:[0-9a-f]{64}", parent) is not None
                for parent in value["parents"]) and
            len(set(value["parents"])) == len(value["parents"]), "EXPOSURE_PARENTS")
    if version == ACCESS_FORMAT and value["access"]["kind"] in ("expert-correction", "derived-label"):
        require(bool(value["parents"]), "SOURCE_ACCESS_PARENTS")
    require(type(value["exposed_at"]) is int and value["exposed_at"] >= 0,
            "EXPOSURE_TIME")
    return value


def _holdout_declaration(value):
    require(type(value) is dict and value.get("format") in (_HOLDOUT_FORMAT, _JSON_HOLDOUT_FORMAT, _MIXED_HOLDOUT_FORMAT),
            "HOLDOUT_DECLARATION")
    fields = _HOLDOUT_FIELDS | ({"canonical_json"} if value["format"] != _HOLDOUT_FORMAT else set())
    require(set(value) == fields, "HOLDOUT_DECLARATION")
    for key in ("family", "generation", "checkpoint", "suite_digest"):
        _digest(value[key], "HOLDOUT_IDENTITY")
    require(value["purpose"] in ("confirmation", "promotion-evaluation"), "HOLDOUT_PURPOSE")
    _text(value["agent"], "HOLDOUT_AGENT")
    require(value["prior_access"] == "custodian-attests-unexposed", "HOLDOUT_PRIOR_ACCESS_UNKNOWN")
    members = value["members"]
    require(type(members) is list and members, "HOLDOUT_MEMBERS")
    for member in members:
        _digest(member, "HOLDOUT_MEMBERS")
    require(members == sorted(set(members)), "HOLDOUT_MEMBERS")
    if value["format"] != _HOLDOUT_FORMAT:
        aliases = value["canonical_json"]
        require(type(aliases) is dict and aliases and set(aliases) <= set(members)
                and (value["format"] == _MIXED_HOLDOUT_FORMAT or set(aliases) == set(members)), "HOLDOUT_JSON_MEMBERS")
        for identity in aliases.values():
            _digest(identity, "HOLDOUT_JSON_MEMBERS")
        require(len({aliases.get(member, member) for member in members}) == len(members), "HOLDOUT_DUPLICATE_JSON_CONTENT")
    return value


def _feedback_declaration(value: Any) -> dict[str, Any]:
    require(type(value) is dict and set(value) == _FEEDBACK_FIELDS,
            "FEEDBACK_DECLARATION_FIELDS")
    require(value["format"] == "scicert-training-feedback/0.1", "FEEDBACK_DECLARATION_FORMAT")
    _text(value["event_id"], "FEEDBACK_IDENTITY")
    _digest(value["exposure"], "FEEDBACK_EXPOSURE")
    require(type(value["feedback"]) is dict, "FEEDBACK_PAYLOAD")
    require(type(value["feedback_at"]) is int and value["feedback_at"] >= 0,
            "FEEDBACK_TIME")
    return value


def _attachments(attestation: dict[str, Any], attachments: dict[str, bytes]) -> dict[str, bytes]:
    return {
        attestation["payload"]["sha256"]: attachments[attestation["payload"]["sha256"]],
        attestation["signature"]["sha256"]: attachments[attestation["signature"]["sha256"]],
    }


def _stored_attestation(raw_attestation: bytes, payload: bytes, signature: bytes):
    attestation = decode(raw_attestation)
    return attestation, {
        attestation["payload"]["sha256"]: payload,
        attestation["signature"]["sha256"]: signature,
    }


def _result(status: str, receipt: dict[str, Any]) -> dict[str, Any]:
    return {"status": status, "receipt": deepcopy(receipt)}


def _attestation_identities(attestation):
    return {_identity(attestation), attestation["signer_id"],
            attestation["signature"]["sha256"], attestation["payload"]["sha256"]}


def _generation_authority(generation, declaration, attestation):
    return {
        "WITHDRAWN_GENERATION": {generation},
        "WITHDRAWN_GENERATION_AUTHORITY": {
            declaration[key] for key in ("proposal", "task_policy", "reward_policy", *sorted(_EVALUATOR_FIELDS))
            if key in declaration
        },
        "WITHDRAWN_EVALUATOR": {declaration["evaluator"]},
        "WITHDRAWN_ATTESTATION": _attestation_identities(attestation),
    }


def _include_authority(authority, additions):
    for reason, identities in additions.items():
        authority.setdefault(reason, set()).update(identities)


class TrainingLineage(Database):
    """SQLite-backed, append-only exposure/feedback transitions under host trust."""

    def __init__(self, path, *, read_only=False, evaluator_registry=None) -> None:
        require(evaluator_registry is None or isinstance(evaluator_registry, UnifiedAdmissionRegistry),
                "GENERATION_EVALUATOR_REGISTRY")
        super().__init__(path, read_only=read_only)
        self._evaluator_registry = evaluator_registry
        if read_only:
            return
        with self.transaction() as con:
            con.execute(
                "CREATE TABLE IF NOT EXISTS audit ("
                "seq INTEGER PRIMARY KEY, previous TEXT, kind TEXT NOT NULL, "
                "payload BLOB NOT NULL, digest TEXT NOT NULL UNIQUE)"
            )
            con.execute(
                "CREATE TABLE IF NOT EXISTS lineage_generations ("
                "generation TEXT PRIMARY KEY, declaration BLOB NOT NULL, "
                "attestation BLOB NOT NULL, review_payload BLOB NOT NULL, "
                "review_signature BLOB NOT NULL)"
            )
            con.execute(
                "CREATE TABLE IF NOT EXISTS lineage_empirical_rewards ("
                "reward_event_id TEXT PRIMARY KEY NOT NULL, "
                "generation TEXT NOT NULL REFERENCES lineage_generations(generation), "
                "receipt BLOB NOT NULL, audit_digest TEXT NOT NULL UNIQUE REFERENCES audit(digest))"
            )
            con.execute(
                "CREATE TABLE IF NOT EXISTS lineage_sources ("
                "source TEXT PRIMARY KEY, parents BLOB NOT NULL)"
            )
            con.execute(
                "CREATE TABLE IF NOT EXISTS lineage_exposures ("
                "exposure TEXT PRIMARY KEY, event_id TEXT UNIQUE NOT NULL, "
                "generation TEXT NOT NULL, source TEXT NOT NULL, declaration BLOB NOT NULL, "
                "attestation BLOB NOT NULL, origin_payload BLOB NOT NULL, "
                "origin_signature BLOB NOT NULL, "
                "FOREIGN KEY(generation) REFERENCES lineage_generations(generation), "
                "FOREIGN KEY(source) REFERENCES lineage_sources(source))"
            )
            con.execute("CREATE INDEX IF NOT EXISTS lineage_exposure_sources "
                        "ON lineage_exposures(source)")
            con.execute(
                f"CREATE INDEX IF NOT EXISTS lineage_exposure_access_alias ON lineage_exposures({_ACCESS_ALIAS_SQL})"
            )
            con.execute("CREATE TABLE IF NOT EXISTS lineage_fit_inputs ("
                        "exposure TEXT NOT NULL REFERENCES lineage_exposures(exposure), "
                        "source TEXT NOT NULL, PRIMARY KEY(exposure,source))")
            con.execute("CREATE INDEX IF NOT EXISTS lineage_fit_sources ON lineage_fit_inputs(source)")
            con.execute(
                "CREATE TABLE IF NOT EXISTS lineage_feedback ("
                "feedback TEXT PRIMARY KEY, event_id TEXT UNIQUE NOT NULL, "
                "exposure TEXT NOT NULL, declaration BLOB NOT NULL, attestation BLOB NOT NULL, "
                "review_payload BLOB NOT NULL, review_signature BLOB NOT NULL, "
                "FOREIGN KEY(exposure) REFERENCES lineage_exposures(exposure))"
            )

            con.execute(
                "CREATE TABLE IF NOT EXISTS lineage_holdouts ("
                "holdout TEXT PRIMARY KEY, family TEXT NOT NULL UNIQUE, declaration BLOB NOT NULL, "
                "attestation BLOB NOT NULL, payload BLOB NOT NULL, signature BLOB NOT NULL)"
            )
            con.execute(
                "CREATE TABLE IF NOT EXISTS lineage_holdout_members ("
                "source TEXT PRIMARY KEY, holdout TEXT NOT NULL REFERENCES lineage_holdouts(holdout))"
            )
            con.execute(
                "CREATE TABLE IF NOT EXISTS lineage_holdout_access ("
                "holdout TEXT NOT NULL REFERENCES lineage_holdouts(holdout), "
                "exposure TEXT NOT NULL REFERENCES lineage_exposures(exposure), "
                "PRIMARY KEY (holdout, exposure))"
            )

    @staticmethod
    def _fresh(trust: TrustSnapshot, now: int, max_age: int) -> None:
        require(type(trust) is TrustSnapshot, "HOST_TRUST_SNAPSHOT")
        require(trust.fresh(now, max_age), "STALE_TRUST_SNAPSHOT")

    def _evaluator_authority(self, declaration, trust):
        """Resolve the exact evaluator binding under the caller's chosen snapshot.

        Operations with a clock check the host snapshot's age at their boundary.
        Registry admission below checks authority within that same snapshot version.
        """
        binding = declaration.get("evaluator_admission")
        if binding is None:
            require(self._evaluator_registry is None, "GENERATION_EVALUATOR_ADMISSION_REQUIRED")
            return set()
        require(self._evaluator_registry is not None, "GENERATION_EVALUATOR_REGISTRY_REQUIRED")
        admitted = UnifiedAdmissionRegistry.require_active(
            self._evaluator_registry, binding, trust, now=trust.as_of, max_age=0,
        )
        profile = admitted.profile.manifest
        require(profile["producer"] == declaration["evaluator"]
                and profile["source"] == declaration["evaluator_program"],
                "GENERATION_EVALUATOR_ADMISSION_MISMATCH")
        return {
            binding, admitted.binding.receipt_identity,
            admitted.method.identity, admitted.method.receipt_identity,
            admitted.profile.identity, admitted.profile.receipt_identity,
            profile["source"], profile["build"], *admitted.lifecycle["dependencies"],
        }

    @staticmethod
    def _verify_generation(
        declaration: dict[str, Any], attestation: dict[str, Any], attachments: dict[str, bytes],
        trust: TrustSnapshot, *, evaluation_time: int, max_age: int | None, withdrawn,
    ) -> None:
        _generation_declaration(declaration)
        identity = _identity(declaration)
        body = verify_attestation(
            attestation, attachments, trust.issuers, subject=identity, purpose="review",
            evaluation_time=evaluation_time, max_age=max_age, withdrawn=withdrawn,
        )
        expected = {
            "format": ("scicert-training-generation-review/0.2"
                       if declaration["format"] == GOVERNED_GENERATION_FORMAT
                       else "scicert-training-generation-review/0.1"),
            "declaration": identity, "decision": "ADMIT",
            **{key: value for key, value in declaration.items() if key != "format"},
        }
        require(body == expected, "GENERATION_REVIEW_MISMATCH")
        issuers = trust.issuers
        require(declaration["evaluator"] in issuers, "UNTRUSTED_EVALUATOR")
        require(issuers[attestation["signer_id"]]["public_key"] != issuers[declaration["evaluator"]]["public_key"],
                "EVALUATOR_SELF_ACTIVATION")

    @staticmethod
    def _generation_receipt(declaration, attestation) -> dict[str, Any]:
        return {
            "format": "scicert-training-generation-receipt/0.1",
            "generation": _identity(declaration),
            "evaluator": declaration["evaluator"],
            "reviewer": attestation["signer_id"],
            "scope": "independently-reviewed-generation-activation-only",
            "qualification_status": "NOT_QUALIFIED",
        }

    def activate_generation(
        self, declaration: dict[str, Any], attestation: dict[str, Any],
        attachments: dict[str, bytes], trust: TrustSnapshot, *, now: int, max_age: int,
    ) -> dict[str, Any]:
        """Activate only through a review independent of the named evaluator."""
        self._fresh(trust, now, max_age)
        declaration, attestation, attachments = deepcopy(declaration), deepcopy(attestation), dict(attachments)
        _generation_declaration(declaration)
        identity = _identity(declaration)
        require(identity not in trust.withdrawn and
                declaration["evaluator"] not in trust.withdrawn and
                all(declaration[key] not in trust.withdrawn
                    for key in ("proposal", "task_policy", "reward_policy")),
                "WITHDRAWN_GENERATION")
        self._verify_generation(
            declaration, attestation, attachments, trust,
            evaluation_time=now, max_age=max_age, withdrawn=trust.withdrawn,
        )
        retained = _attachments(attestation, attachments)
        raw_declaration, raw_attestation = canonical(declaration), canonical(attestation)
        with self.transaction() as con:
            audit_chain(con)
            self._evaluator_authority(declaration, trust)
            old = con.execute(
                "SELECT declaration,attestation,review_payload,review_signature "
                "FROM lineage_generations WHERE generation=?", (identity,),
            ).fetchone()
            if old is not None:
                require(old == (raw_declaration, raw_attestation,
                                retained[attestation["payload"]["sha256"]],
                                retained[attestation["signature"]["sha256"]]),
                        "IDEMPOTENCY_CONFLICT")
                return _result("EXISTING", self._generation_receipt(declaration, attestation))
            con.execute(
                "INSERT INTO lineage_generations VALUES (?,?,?,?,?)",
                (identity, raw_declaration, raw_attestation,
                 retained[attestation["payload"]["sha256"]],
                 retained[attestation["signature"]["sha256"]]),
            )
            append_event(con, "training-generation-activated", {
                "generation": identity, "evaluator": declaration["evaluator"],
                "reviewer": attestation["signer_id"],
            })
            return _result("RECORDED", self._generation_receipt(declaration, attestation))

    def _generation(self, con, generation: str, trust: TrustSnapshot):
        row = con.execute(
            "SELECT declaration,attestation,review_payload,review_signature "
            "FROM lineage_generations WHERE generation=?", (generation,),
        ).fetchone()
        require(row is not None, "UNKNOWN_GENERATION")
        declaration = decode(row[0])
        require(_identity(declaration) == generation, "GENERATION_HISTORY_CORRUPTION")
        attestation, attachments = _stored_attestation(row[1], row[2], row[3])
        self._verify_generation(
            declaration, attestation, attachments, trust,
            evaluation_time=attestation["issued_at"], max_age=None, withdrawn=(),
        )
        return declaration, attestation

    def settle_empirical_reward(
        self, selection, *, adopted_selection_sha256, adjudication, adopted_adjudication_sha256,
        originals, protected_originals, publication_path, trust_raw, trust_sha256, max_age, local_verifier,
        empirical_proof_return_sha256=None, empirical_proof_replay=None, empirical_resource_selection_sha256=None,
        empirical_decision_selection_sha256=None,
    ):
        """Settle only after the original held-out adjudication passes the verifier owned by this service."""
        from ..evidence.geolean_handoff_common import LIMITS, authenticate, original_reader
        from ..policy.empirical_generation_adjudication import full_scope_reward_reasons, statement
        from ..policy.empirical_generation_member import adjudicate_empirical_generation_member
        from ..policy.empirical_generation_resources import full_scope_type_result

        code = "EMPIRICAL_REWARD_SETTLEMENT"
        require(type(trust_raw) is bytes and 0 < len(trust_raw) <= LIMITS.bytes
                and raw_digest(trust_raw) == trust_sha256, code + "_TRUST")
        trust = read_trust_snapshot(BytesIO(trust_raw), error_code=code + "_TRUST")
        started = int(time())
        self._fresh(trust, started, max_age)
        result = adjudicate_empirical_generation_member(
            selection, adopted_selection_sha256=adopted_selection_sha256, adjudication=adjudication,
            adopted_adjudication_sha256=adopted_adjudication_sha256, originals=originals,
            protected_originals=protected_originals, ledger=self, publication_path=publication_path,
            trust_raw=trust_raw, trust_sha256=trust_sha256, now=started, max_age=max_age, local_verifier=local_verifier,
            empirical_proof_return_sha256=empirical_proof_return_sha256, empirical_proof_replay=empirical_proof_replay,
            empirical_resource_selection_sha256=empirical_resource_selection_sha256,
            empirical_decision_selection_sha256=empirical_decision_selection_sha256,
        )
        if result["eligibility"] == "REFUSED":
            refusal = {"status": "REFUSED", "reasons": result["reasons"],
                       "reward_event_consumed": False, "training_credit_granted": False}
            if "empirical_proof_companion" in result:
                companion = result["empirical_proof_companion"]
                refusal["empirical_proof_companion"] = {key: companion[key] for key in (
                    "status", "selection_sha256", "request_sha256", "return_sha256", "local_kernel_replay_established",
                )}
            if "empirical_full_scope_replay" in result:
                replay = result["empirical_full_scope_replay"]
                refusal["empirical_full_scope_replay"] = {key: replay[key] for key in (
                    "status", "capture_sha256", "proposition_approval_sha256", "type_binding_source_sha256",
                    "local_kernel_replay_established",
                )}
            if "empirical_full_scope_resources" in result:
                resources = result["empirical_full_scope_resources"]
                refusal["empirical_full_scope_resources"] = {key: resources[key] for key in (
                    "status", "selection_sha256", "observation_sha256", "attestation_sha256", "recorded_full_scope",
                    "current_type_result_matched", "resource_budget_established", "limits_exceeded", "cleanup_complete",
                )}
            if "empirical_full_scope_decision" in result:
                full_decision = result["empirical_full_scope_decision"]
                refusal["empirical_full_scope_decision"] = {key: full_decision[key] for key in (
                    "status", "selection_sha256", "decision_sha256", "calculation_sha256",
                    "received_scientific_disposition", "scoped_empirical_support", "reasons",
                )}
            return refusal
        require(result["eligibility"] == "ELIGIBLE" and result["received_native_outcome"] == "PROVED"
                and result["scoped_empirical_support"] is True and not result["reasons"], code + "_ELIGIBILITY")
        binding, authority = result["settlement_binding"], result["settlement_authority"]
        full_decision = result.get("empirical_full_scope_decision")
        full_resources = result.get("empirical_full_scope_resources")
        full_replay = result.get("empirical_full_scope_replay")
        require(all(type(value) is dict for value in (full_decision, full_resources, full_replay, binding.get("full_scope")))
                and not full_scope_reward_reasons(full_replay, full_resources, full_decision), code + "_FULL_SCOPE")
        scope = binding["full_scope"]
        decision = full_decision["decision_authority"]
        decision_pin, attestation_pin = binding["decision_sha256"], decision["attestation_sha256"]
        restricted = trust.withdrawn | trust.advisories
        require(binding["member_selection_sha256"] == adopted_selection_sha256
                and binding["adjudication_selection_sha256"] == adopted_adjudication_sha256
                and (scope["proof_selection_sha256"], scope["resource_selection_sha256"], scope["decision_selection_sha256"])
                == (empirical_proof_return_sha256, empirical_resource_selection_sha256, empirical_decision_selection_sha256)
                and decision_pin == full_decision["decision_sha256"]
                and attestation_pin == scope["decision_attestation_sha256"]
                and scope["calculation_sha256"] == full_decision["calculation_sha256"]
                and scope.get("type_result_sha256") == raw_digest(full_scope_type_result(full_replay))
                and all(scope.get(role) == pin for role, pin in full_resources["recorded_full_scope"].items())
                and set(scope.values()).isdisjoint(restricted), code + "_BINDING")
        read = original_reader(originals.__getitem__, restricted | protected_originals, prefix=code)
        # Stage only the bounded signature materials. The writer never opens a measurement.
        signature_materials = {pin: read(pin, limit) for pin, limit in (
            (attestation_pin, LIMITS.bytes), (decision["payload_sha256"], LIMITS.bytes),
            (decision["signature_sha256"], 64),
        )}
        signature_read = original_reader(signature_materials.__getitem__, restricted, prefix=code)
        member_verification = result["member_receipt_sha256"]

        with self.transaction() as con:
            now = int(time())
            require(now >= started, code + "_CLOCK")
            self._fresh(trust, now, max_age)
            audit_chain(con)
            generation = binding["generation"]
            declaration, review = self._generation(con, generation, trust)
            active = set().union(*_generation_authority(generation, declaration, review).values())
            require(active == set(authority["activation_authority"])
                    and declaration["proposal"] == binding["proposal_sha256"], code + "_ACTIVATION")
            dependencies = active | self._evaluator_authority(declaration, trust) | set(authority["generation_dependencies"])
            issuers = trust.issuers
            for name in authority["issuers"]:
                issuer = issuers[name]
                require(issuer["valid_from"] <= now <= issuer["valid_until"], code + "_ISSUER")
                key = issuer["public_key"]
                dependencies.update((name, "issuer:" + name, key, "issuer-key:" + key, raw_digest(bytes.fromhex(key))))
            require(dependencies.isdisjoint(restricted), code + "_RESTRICTED")
            require(all(0 <= now - issued <= max_age for issued in authority["fresh_signatures"]), code + "_STALE")
            issued, refs = authenticate(
                attestation_pin, statement("full-scope-decision", decision_pin), signer=decision["signer"], purpose="review",
                subject=decision_pin, trust=trust, now=now, max_age=max_age, read=signature_read,
                occupied={decision_pin, attestation_pin}, prefix=code,
            )
            require({"signer": decision["signer"], "issued_at": issued, **refs} == decision, code + "_DECISION")
            return self._store_empirical_settlement(
                con, binding, member_verification=member_verification, trust_sha256=trust_sha256, settled_at=now,
            )

    @staticmethod
    def _store_empirical_settlement(con, binding, *, member_verification, trust_sha256, settled_at):
        event, generation = binding["reward_event_id"], binding["generation"]
        stored = con.execute(
            "SELECT generation,receipt,audit_digest FROM lineage_empirical_rewards WHERE reward_event_id=?", (event,),
        ).fetchone()
        audit = con.execute(
            "SELECT payload,digest FROM audit WHERE kind=? "
            "AND json_extract(CAST(payload AS TEXT),'$.reward_event_id')=?",
            (_EMPIRICAL_SETTLEMENT_EVENT, event),
        ).fetchall()
        if stored is not None:
            stored_generation, raw, audit_digest = stored
            receipt = decode(raw)
            require(audit == [(raw, audit_digest)] and type(receipt) is dict
                    and type(receipt.get("binding")) is dict
                    and receipt["binding"].get("generation") == stored_generation,
                    "EMPIRICAL_REWARD_SETTLEMENT_AUDIT")
            require(canonical(receipt["binding"]) == canonical(binding), "IDEMPOTENCY_CONFLICT")
            return {**_result("EXISTING", receipt), "reward_event_consumed": True, "training_credit_granted": False}

        require(not audit, "EMPIRICAL_REWARD_SETTLEMENT_AUDIT")
        receipt = {"format": "scicert-empirical-reward-settlement/1", "reward_event_id": event, "binding": binding,
                   "member_verification_sha256": member_verification, "trust_sha256": trust_sha256,
                   "settled_at": settled_at}
        audit_digest = append_event(con, _EMPIRICAL_SETTLEMENT_EVENT, receipt)
        con.execute("INSERT INTO lineage_empirical_rewards VALUES (?,?,?,?)",
                    (event, generation, canonical(receipt), audit_digest))
        return {**_result("RECORDED", receipt), "reward_event_consumed": True, "training_credit_granted": True}

    @staticmethod
    def _verify_holdout(declaration, attestation, attachments, trust, evaluation_time, max_age):
        _holdout_declaration(declaration)
        identity = _identity(declaration)
        body = verify_attestation(
            attestation, attachments, trust.issuers, subject=identity,
            purpose="protocol-commitment", evaluation_time=evaluation_time,
            max_age=max_age, withdrawn=trust.withdrawn,
        )
        require(body == {"format": "scicert-training-holdout-commitment/0.1",
                         "declaration": identity, "decision": "RESERVE"},
                "HOLDOUT_COMMITMENT_MISMATCH")
        require(_identity(attestation) not in trust.withdrawn, "WITHDRAWN_ATTESTATION")
        aliases = declaration.get("canonical_json", {})
        require(not trust.withdrawn.intersection(
            [declaration[key] for key in ("family", "generation", "checkpoint", "agent", "suite_digest")]
            + declaration["members"] + list(aliases.values())), "WITHDRAWN_HOLDOUT")

    def register_holdout(self, declaration, attestation, attachments, trust, *, now, max_age):
        """Commit the custodian's inventory and check any signed JSON identities from the originals."""
        self._fresh(trust, now, max_age)
        self._verify_holdout(declaration, attestation, attachments, trust, now, max_age)
        aliases = declaration.get("canonical_json", {})
        for member, expected in aliases.items():
            require(member in attachments, "HOLDOUT_JSON_ORIGINAL")
            raw = attachments[member]
            require(type(raw) is bytes and raw_digest(raw) == member, "HOLDOUT_JSON_ORIGINAL")
            require(raw_digest(canonical(decode(raw))) == expected, "HOLDOUT_JSON_IDENTITY")
        identity = _identity(declaration)
        retained = _attachments(attestation, attachments)
        reserved = sorted(set(declaration["members"]) | set(aliases.values()))
        evidence = (canonical(declaration), canonical(attestation),
                    retained[attestation["payload"]["sha256"]],
                    retained[attestation["signature"]["sha256"]])
        receipt = {"format": "scicert-training-holdout-receipt/0.1", "holdout": identity,
                   "family": declaration["family"], "checkpoint": declaration["checkpoint"],
                   "scope": "custodian-attested-inventory-and-local-recorded-access"}
        with self.transaction() as con:
            audit_chain(con)
            generation, review = self._generation(con, declaration["generation"], trust)
            self._evaluator_authority(generation, trust)
            authority = _generation_authority(declaration["generation"], generation, review)
            for reason, dependencies in authority.items():
                require(not dependencies & trust.withdrawn, reason)
            issuers = trust.issuers
            roles = (declaration["agent"], generation["evaluator"], attestation["signer_id"])
            require(all(name in issuers for name in roles) and
                    issuers[roles[2]]["public_key"] not in
                    {issuers[name]["public_key"] for name in roles[:2]},
                    "HOLDOUT_CUSTODY_INDEPENDENCE")
            if con.execute("SELECT 1 FROM sqlite_master WHERE name='science_future_members' AND type='table'").fetchone():
                future = con.execute("SELECT p.original FROM science_future_families f JOIN science_protocols p "
                                     "ON f.protocol=p.id WHERE f.family=?", (declaration["family"],)).fetchone()
                if future:
                    plan = decode(future[0])
                    matches = [r for r in plan["promotion_roster"] if r["family"] == declaration["family"]]
                    require(len(matches) == 1 and matches[0]["members"] == declaration["members"] and
                            declaration["purpose"] == "promotion-evaluation" and
                            declaration["generation"] == plan["generation"] and
                            declaration["suite_digest"] == plan["validation_protocol"],
                            "HOLDOUT_FUTURE_FAMILY_MISMATCH")
                    if "evaluation_custody" in plan:
                        source = matches[0]["source"]
                        require(aliases.get(source) == plan["evaluation_custody"]["observations"][source],
                                "HOLDOUT_FUTURE_OBSERVATION_BINDING")
                for member in [declaration["family"], *reserved]:
                    groups = con.execute("SELECT family FROM science_future_members WHERE source=? UNION "
                                         "SELECT family FROM science_future_families WHERE family=?", (member, member))
                    require(all(group[0] == declaration["family"] for group in groups),
                            "HOLDOUT_FUTURE_FAMILY_MISMATCH")
            existing = con.execute(
                "SELECT declaration,attestation,payload,signature FROM lineage_holdouts "
                "WHERE holdout=?", (identity,),
            ).fetchone()
            if existing is not None:
                require(existing == evidence, "IDEMPOTENCY_CONFLICT")
                return _result("EXISTING", receipt)
            require(con.execute("SELECT 1 FROM lineage_holdouts WHERE family=?",
                                (declaration["family"],)).fetchone() is None,
                    "HOLDOUT_FAMILY_ALREADY_COMMITTED")
            from .sealed_observations import reserve_private_simulation_material
            reserve_private_simulation_material(con, [declaration["family"], *reserved])
            for member in [declaration["family"], *reserved]:
                require(con.execute("SELECT 1 FROM lineage_holdouts WHERE family=?", (member,)).fetchone()
                        is None, "HOLDOUT_MEMBER_REBOUND")
                require(con.execute("SELECT 1 FROM lineage_sources WHERE source=?",
                                    (member,)).fetchone() is None, "HOLDOUT_PREVIOUSLY_EXPOSED")
                require(con.execute("SELECT 1 FROM lineage_fit_inputs WHERE source=?",
                                    (member,)).fetchone() is None, "HOLDOUT_PREVIOUSLY_EXPOSED")
                require(con.execute(
                    "SELECT 1 FROM lineage_exposures "
                    f"WHERE {_ACCESS_ALIAS_SQL}=? LIMIT 1",
                    (member,),
                ).fetchone() is None, "HOLDOUT_PREVIOUSLY_EXPOSED")
                require(con.execute("SELECT 1 FROM lineage_holdout_members WHERE source=?",
                                    (member,)).fetchone() is None, "HOLDOUT_MEMBER_REBOUND")
            con.execute("INSERT INTO lineage_holdouts VALUES (?,?,?,?,?,?)",
                        (identity, declaration["family"], *evidence))
            con.executemany("INSERT INTO lineage_holdout_members VALUES (?,?)",
                            ((member, identity) for member in reserved))
            append_event(con, "training-holdout-registered", receipt)
            return _result("RECORDED", receipt)

    def _holdout(self, con, holdout, trust, *, cutoff=None):
        row = con.execute("SELECT declaration,attestation,payload,signature FROM lineage_holdouts "
                          "WHERE holdout=?", (holdout,)).fetchone()
        require(row is not None, "HOLDOUT_COMMITMENT_REQUIRED")
        declaration = decode(row[0])
        require(_identity(declaration) == holdout, "HOLDOUT_HISTORY_CORRUPTION")
        attestation, attachments = _stored_attestation(*row[1:])
        if "canonical_json" in declaration:
            indexed = {r[0] for r in con.execute("SELECT source FROM lineage_holdout_members WHERE holdout=?",
                                                 (holdout,))}
            require(indexed == set(declaration["members"]) | set(declaration["canonical_json"].values()),
                    "HOLDOUT_HISTORY_CORRUPTION")
        self._verify_holdout(declaration, attestation, attachments, trust,
                             attestation["issued_at"], None)
        generation, review = self._generation(con, declaration["generation"], trust)
        if cutoff is not None:
            require(max(attestation["issued_at"], review["issued_at"]) <= cutoff, "HOLDOUT_COMMITMENT_ORDER")
        authority = _generation_authority(declaration["generation"], generation, review)
        evaluator_authority = self._evaluator_authority(generation, trust)
        self._require_eligible({"reasons": [reason for reason, identities in authority.items()
                                            if identities & trust.withdrawn]})
        custody = {key: declaration[key] for key in
                   ("family", "checkpoint", "generation", "suite_digest", "purpose", "agent")}
        custody.update(holdout=holdout, evaluator=generation["evaluator"],
                       family_sources=declaration["members"])
        dependencies = (set().union(*authority.values()) | evaluator_authority | _attestation_identities(attestation) |
                        set(declaration["members"]) | set(declaration.get("canonical_json", {}).values()) |
                        {holdout, declaration["agent"],
                        declaration["family"], declaration["checkpoint"], declaration["suite_digest"]})
        return declaration, custody, dependencies

    def _confirmation(self, con, exposure, trust, *, recorded):
        """Check a requested one-use exposure against current custody and transaction state."""
        holdout = exposure["holdout"]
        declaration, custody, dependencies = self._holdout(con, holdout, trust)
        require(exposure["source"] in declaration["members"] and
                not exposure["parents"] and
                all(exposure[key] == declaration[key] for key in ("generation", "agent")),
                "HOLDOUT_EXPOSURE_MISMATCH")
        identity = _identity(exposure)
        if recorded:
            require(con.execute("SELECT 1 FROM lineage_holdout_access "
                                "WHERE holdout=? AND exposure=?", (holdout, identity)).fetchone(),
                    "HOLDOUT_HISTORY_CORRUPTION")
        require(con.execute("SELECT 1 FROM lineage_holdout_access WHERE holdout=? AND exposure<>?",
                            (holdout, identity)).fetchone() is None, "HOLDOUT_RETIRED")
        return custody, dependencies

    def _promotion_transaction(self, con, trust):
        require(type(trust) is TrustSnapshot, "HOST_TRUST_SNAPSHOT")
        require(con.in_transaction, "HOLDOUT_TRANSACTION_REQUIRED")
        database = next((filename for _, name, filename in con.execute("PRAGMA database_list")
                         if name == "main"), None)
        require(database and Path(database).samefile(self.path), "HOLDOUT_DATABASE_MISMATCH")
        audit_chain(con)

    def holdout_for_promotion(self, con, holdout, trust, *, checkpoint, generation,
                              suite_digest, source, evaluator, agent):
        """Inspect a still-sealed commitment inside the adopting store's transaction."""
        proof = self._promotion_commitment(con, holdout, trust, checkpoint=checkpoint, generation=generation,
                                           suite_digest=suite_digest, source=source, evaluator=evaluator, agent=agent)
        require(con.execute("SELECT 1 FROM lineage_holdout_access WHERE holdout=?",
                            (holdout,)).fetchone() is None, "HOLDOUT_RETIRED")
        return proof

    def _promotion_commitment(self, con, holdout, trust, *, checkpoint, generation,
                              suite_digest, source, evaluator, agent, cutoff=None):
        """Replay the signed original and its dependencies, independently of subsequent access."""
        self._promotion_transaction(con, trust)
        declaration, custody, dependencies = self._holdout(con, holdout, trust, cutoff=cutoff)
        expected = {"checkpoint": checkpoint, "generation": generation, "suite_digest": suite_digest,
                    "purpose": "promotion-evaluation", "evaluator": evaluator, "agent": agent}
        require(source in declaration["members"] and
                all(custody[key] == value for key, value in expected.items()),
                "HOLDOUT_PROMOTION_MISMATCH")
        from .adaptive_risk import promotion_risk_evidence
        adaptive = promotion_risk_evidence(self, con, holdout, trust, final=False)
        dependencies.update(adaptive.get("authority_dependencies", ()))
        return {**custody, "source": source, "authority_dependencies": sorted(dependencies),
                "adaptive_risk": adaptive}

    def access_for_promotion(self, con, exposure, trust, *, checkpoint, generation, suite_digest, source, evaluator, agent):
        """Authenticate the opened case before its evaluator constructs a report."""
        self._promotion_transaction(con, trust)
        decision = self._eligibility(con, exposure, trust)
        self._require_eligible(decision)
        custody = decision["confirmation"]
        expected = {"checkpoint": checkpoint, "generation": generation, "suite_digest": suite_digest,
                    "purpose": "promotion-evaluation", "evaluator": evaluator, "agent": agent}
        require(custody is not None and decision["source"] == source and
                all(custody[key] == value for key, value in expected.items()), "HOLDOUT_PROMOTION_MISMATCH")
        return decision

    def confirmation_for_promotion(self, con, exposure, trust, *, checkpoint, generation,
                                   suite_digest, source, evaluator, agent, report_digest):
        """Authenticate the evaluator's exact report in the promotion store's transaction."""
        _digest(report_digest, "HOLDOUT_REPORT_DIGEST")
        decision = self.access_for_promotion(con, exposure, trust, checkpoint=checkpoint, generation=generation,
            suite_digest=suite_digest, source=source, evaluator=evaluator, agent=agent)
        custody = decision["confirmation"]
        rows = con.execute("SELECT feedback,declaration,attestation,review_payload,review_signature "
                           "FROM lineage_feedback WHERE exposure=? LIMIT 2", (exposure,)).fetchall()
        require(len(rows) == 1, "HOLDOUT_REPORT_REQUIRED")
        feedback, raw, *evidence = rows[0]
        declaration = decode(raw)
        require(_identity(declaration) == feedback and declaration["exposure"] == exposure and
                declaration["feedback"].get("report_digest") == report_digest, "HOLDOUT_REPORT_MISMATCH")
        attestation, attachments = _stored_attestation(*evidence)
        self._verify_feedback(declaration, attestation, attachments, trust,
                              evaluation_time=attestation["issued_at"], max_age=None,
                              withdrawn=trust.withdrawn)
        require(attestation["signer_id"] == evaluator, "FEEDBACK_EVALUATOR_MISMATCH")
        dependencies = ({feedback, report_digest} | _attestation_identities(attestation) |
                        set(decision["authority_dependencies"]))
        require(not dependencies & trust.withdrawn, "WITHDRAWN_ATTESTATION")
        from .adaptive_risk import promotion_risk_evidence
        adaptive = promotion_risk_evidence(self, con, custody["holdout"], trust, final=True)
        dependencies.update(adaptive.get("authority_dependencies", ()))
        return {**custody, "source": source, "exposure": exposure, "feedback": feedback,
                "adaptive_risk": adaptive,
                "report_digest": report_digest, "authority_dependencies": sorted(dependencies)}

    @staticmethod
    def _verify_exposure(declaration, attestation, attachments, trust, *,
                         evaluation_time: int, max_age: int | None, withdrawn) -> None:
        _exposure_declaration(declaration)
        identity = _identity(declaration)
        body = verify_attestation(
            attestation, attachments, trust.issuers, subject=identity, purpose="origin",
            evaluation_time=evaluation_time, max_age=max_age, withdrawn=withdrawn,
        )
        suffix = declaration["format"].rsplit("/", 1)[1]
        expected = {
            "format": "scicert-training-exposure-record/" + suffix,
            "declaration": identity, "decision": "RECORD",
            **{key: declaration[key] for key in declaration.keys() - {"format"}},
        }
        require(body == expected and attestation["signer_id"] == declaration["agent"],
                "EXPOSURE_ORIGIN_MISMATCH")

    @staticmethod
    def _exposure_receipt(declaration) -> dict[str, Any]:
        return {
            "format": ("scicert-training-exposure-receipt/0.3" if "access" in declaration
                       else "scicert-training-exposure-receipt/0.1"),
            "exposure": _identity(declaration), "event_id": declaration["event_id"],
            "generation": declaration["generation"], "source": declaration["source"],
            "parents": deepcopy(declaration["parents"]), "agent": declaration["agent"],
            "exposed_at": declaration["exposed_at"],
            **({"holdout": declaration["holdout"]} if "holdout" in declaration else {}),
            **({"access": deepcopy(declaration["access"])} if "access" in declaration else {}),
            "scope": "authenticated-local-exposure-only",
            "external_chronology_established": False,
            "qualification_status": "NOT_QUALIFIED",
        }

    def _exposure(self, con, exposure: str, trust: TrustSnapshot):
        row = con.execute(
            "SELECT declaration,attestation,origin_payload,origin_signature,generation,source "
            "FROM lineage_exposures WHERE exposure=?", (exposure,),
        ).fetchone()
        require(row is not None, "EXPOSURE_REQUIRED")
        declaration = decode(row[0])
        require(_identity(declaration) == exposure and
                (declaration["generation"], declaration["source"]) == (row[4], row[5]),
                "EXPOSURE_HISTORY_CORRUPTION")
        attestation, attachments = _stored_attestation(row[1], row[2], row[3])
        self._verify_exposure(
            declaration, attestation, attachments, trust,
            evaluation_time=attestation["issued_at"], max_age=None, withdrawn=(),
        )
        return declaration, attestation

    def _source_authority(self, con, sources, trust):
        """Authenticate the first durable declaration that fixed each source's parents."""
        pending, seen, generations, aliases = list(sources), set(), set(), set()
        authority = {"WITHDRAWN_SOURCE": seen, "WITHDRAWN_SOURCE_ACCESS": set()}
        while pending:
            source = pending.pop()
            if source in seen:
                continue
            seen.add(source)
            row = con.execute(
                "SELECT s.parents,e.exposure FROM lineage_sources s JOIN lineage_exposures e "
                "ON e.source=s.source WHERE s.source=? ORDER BY e.rowid LIMIT 1", (source,),
            ).fetchone()
            require(row is not None, "UNKNOWN_PARENT_EXPOSURE")
            declaration, attestation = self._exposure(con, row[1], trust)
            require(declaration["source"] == source and declaration["parents"] == decode(row[0]),
                    "SOURCE_LINEAGE_CORRUPTION")
            _include_authority(authority, {"WITHDRAWN_EXPOSURE": {row[1]},
                                          "WITHDRAWN_ATTESTATION": _attestation_identities(attestation)})
            access = declaration.get("access")
            if access is None:
                managed = con.execute(
                    "SELECT exposure FROM lineage_exposures WHERE source=? "
                    f"AND {_ACCESS_ALIAS_SQL} IS NOT NULL "
                    "ORDER BY rowid LIMIT 1", (source,),
                ).fetchone()
                if managed is not None:
                    managed_declaration, managed_attestation = self._exposure(con, managed[0], trust)
                    access = managed_declaration["access"]
                    authority["WITHDRAWN_SOURCE_ACCESS"].update(_attestation_identities(managed_attestation))
            if access is not None:
                authority["WITHDRAWN_SOURCE_ACCESS"].update((access["tool"], access["request"]))
                if access["canonical_source"] is not None:
                    aliases.add(access["canonical_source"])
                    authority["WITHDRAWN_SOURCE_ACCESS"].add(access["canonical_source"])
            generation = declaration["generation"]
            if generation not in generations:
                record, review = self._generation(con, generation, trust)
                generations.add(generation)
                _include_authority(authority, _generation_authority(generation, record, review))
            pending.extend(declaration["parents"])
        seen.update(aliases)
        return authority

    def _eligibility(self, con, exposure: str, trust: TrustSnapshot) -> dict[str, Any]:
        declaration, attestation = self._exposure(con, exposure, trust)
        generation, review = self._generation(con, declaration["generation"], trust)
        authority = _generation_authority(declaration["generation"], generation, review)
        authority["WITHDRAWN_EXPOSURE"] = {exposure}
        authority["WITHDRAWN_ATTESTATION"].update(_attestation_identities(attestation))
        access = declaration.get("access")
        _include_authority(authority, self._source_authority(con, [declaration["source"]], trust))
        if access is not None:
            authority["WITHDRAWN_SOURCE_ACCESS"].update(
                (access["tool"], access["request"], declaration["source"]),
            )
        closure = authority["WITHDRAWN_SOURCE"]
        withdrawn_sources = sorted(closure & trust.withdrawn)
        reasons = [reason for reason, identities in authority.items() if identities & trust.withdrawn]
        if trust.advisories & authority["WITHDRAWN_SOURCE_ACCESS"] and "WITHDRAWN_SOURCE_ACCESS" not in reasons:
            reasons.append("WITHDRAWN_SOURCE_ACCESS")
        dependencies = set().union(*authority.values())
        try:
            dependencies.update(self._evaluator_authority(generation, trust))
        except VerificationError as error:
            if error.code not in {"UNIFIED_ADMISSION_INACTIVE", "TRUST_SNAPSHOT_REBINDING"}:
                raise
            reasons.append("EVALUATOR_ADMISSION_INACTIVE")
        confirmation = None
        if "holdout" in declaration and "EVALUATOR_ADMISSION_INACTIVE" not in reasons:
            try:
                confirmation, custody = self._confirmation(con, declaration, trust, recorded=True)
                dependencies.update(custody)
            except VerificationError as exc:
                if exc.code not in {"HOLDOUT_RETIRED", "WITHDRAWN_HOLDOUT", "WITHDRAWN_ATTESTATION",
                                    "WITHDRAWN_GENERATION", "WITHDRAWN_EVALUATOR"}:
                    raise
                if exc.code not in reasons:
                    reasons.append(exc.code)
        protected_families = sorted({row[0] for member in closure for row in con.execute(
            "SELECT h.family FROM lineage_holdout_members m JOIN lineage_holdouts h "
            "ON m.holdout=h.holdout WHERE m.source=? UNION SELECT family FROM lineage_holdouts WHERE family=?",
            (member, member))})
        if con.execute("SELECT 1 FROM sqlite_master WHERE name='science_future_members' AND type='table'").fetchone():
            future = {r[0] for member in closure for r in con.execute(
                "SELECT family FROM science_future_members WHERE source=? UNION "
                "SELECT family FROM science_future_families WHERE family=?", (member, member))}
            protected_families = sorted(set(protected_families) | future)
        return {
            "training_fit_eligible": not reasons and not protected_families and "holdout" not in declaration,
            "protected_source_families": protected_families,
            "authority_dependencies": sorted(dependencies),
            "confirmation_eligible": confirmation is not None and not reasons,
            "confirmation": confirmation,
            "format": "scicert-training-eligibility/0.1",
            "exposure": exposure, "generation": declaration["generation"],
            "source": declaration["source"], "source_closure": sorted(closure),
            "eligible": not reasons,
            "reasons": reasons or ["ELIGIBLE_UNDER_CURRENT_TRUST"],
            "withdrawn_sources": withdrawn_sources,
            "history_rewritten": False,
            "qualification_status": "NOT_QUALIFIED",
        }

    @staticmethod
    def _require_eligible(decision: dict[str, Any]) -> None:
        reasons = set(decision["reasons"])
        require("WITHDRAWN_GENERATION" not in reasons and
                "WITHDRAWN_GENERATION_AUTHORITY" not in reasons, "WITHDRAWN_GENERATION")
        require("WITHDRAWN_SOURCE" not in reasons, "WITHDRAWN_SOURCE")
        require("WITHDRAWN_EVALUATOR" not in reasons, "WITHDRAWN_EVALUATOR")
        for code in ("HOLDOUT_RETIRED", "WITHDRAWN_HOLDOUT", "WITHDRAWN_ATTESTATION",
                     "WITHDRAWN_EXPOSURE", "WITHDRAWN_SOURCE_ACCESS", "EVALUATOR_ADMISSION_INACTIVE"):
            require(code not in reasons, code)

    def eligibility(
        self, exposure: str, trust: TrustSnapshot, *, now: int, max_age: int,
    ) -> dict[str, Any]:
        """Evaluate current future-use eligibility without altering prior records."""
        _digest(exposure, "EXPOSURE_IDENTITY")
        self._fresh(trust, now, max_age)
        with self.connect() as con:
            con.execute("BEGIN")
            audit_chain(con)
            return self._eligibility(con, exposure, trust)

    def register_fit_inputs(self, exposure, identities, trust, *, now, max_age, return_authority=False,
                            reserved_connection=None, record_in_transaction=False):
        """Reserve seen inputs atomically with holdout registration.

        A caller-owned transaction normally verifies an existing reservation. Initial dataset
        admission can opt in to recording new inputs in the same transaction as the release.
        """
        self._fresh(trust, now, max_age)
        keys = set(identities)
        require(keys and all(type(k) is str for k in keys), "FIT_SOURCE_IDENTITIES")
        with (self.transaction() if reserved_connection is None else nullcontext(reserved_connection)) as con:
            if reserved_connection is None:
                audit_chain(con)
            else:
                self._promotion_transaction(con, trust)
            decision = self._eligibility(con, exposure, trust)
            require(decision["training_fit_eligible"] and decision["source"] in keys, "TRAINING_ADMISSION_CUSTODY")
            # One recursive query also covers a dependency whose own exposure
            # registered its parents before this record's root was introduced.
            rows = con.execute("""
                WITH RECURSIVE inputs(source) AS (
                  SELECT value FROM json_each(?)
                  UNION
                  SELECT p.value FROM inputs i JOIN lineage_sources s ON s.source=i.source
                       JOIN json_each(s.parents) p
                )
                SELECT i.source, EXISTS (SELECT 1 FROM lineage_holdout_members m WHERE m.source=i.source)
                              OR EXISTS (SELECT 1 FROM lineage_holdouts h WHERE h.family=i.source)
                FROM inputs i
            """, (canonical(sorted(keys)).decode("ascii"),)).fetchall()
            require(not any(holdout for _, holdout in rows), "TRAINING_FIT_PROTECTED_INPUT")
            closure = sorted(source for source, _ in rows)
            if con.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='science_future_members'").fetchone():
                reserved = con.execute(
                    "WITH inputs(source) AS (SELECT value FROM json_each(?)) "
                    "SELECT 1 FROM inputs i WHERE EXISTS (SELECT 1 FROM science_future_members m WHERE m.source=i.source) "
                    "OR EXISTS (SELECT 1 FROM science_future_families f WHERE f.family=i.source) LIMIT 1",
                    (canonical(closure).decode("ascii"),),
                ).fetchone()
                require(reserved is None, "TRAINING_FIT_PROTECTED_INPUT")
            require(not trust.withdrawn.intersection(closure), "TRAINING_ADMISSION_INPUT_WITHDRAWN")
            if return_authority:
                # Reopen the signed declarations for independently supplied inputs
                # that already have recorded parents, in the same reservation.
                known = [row[0] for row in con.execute(
                    "SELECT source FROM lineage_sources WHERE source IN (SELECT value FROM json_each(?))",
                    (canonical(closure).decode("ascii"),))]
                claims = self._source_authority(con, known, trust)
                authorities = set().union(*claims.values(), decision["authority_dependencies"])
                require(not (authorities | set(closure)).intersection(trust.withdrawn | trust.advisories),
                        "TRAINING_ADMISSION_INPUT_WITHDRAWN")
            previous = {row[0] for row in con.execute("SELECT source FROM lineage_fit_inputs WHERE exposure=?", (exposure,))}
            additions = sorted(set(closure) - previous)
            require(reserved_connection is None or record_in_transaction or not additions, "TRAINING_FIT_INPUTS_NOT_RESERVED")
            if additions:
                con.executemany("INSERT INTO lineage_fit_inputs VALUES (?,?)", ((exposure, key) for key in additions))
                append_event(con, "training-fit-inputs-recorded", {"exposure": exposure, "sources": additions})
        return (closure, sorted(authorities)) if return_authority else closure

    def record_exposure(
        self, declaration: dict[str, Any], attestation: dict[str, Any],
        attachments: dict[str, bytes], trust: TrustSnapshot, *, now: int, max_age: int,
    ) -> dict[str, Any]:
        """Atomically authenticate and persist source access and its parent lineage."""
        self._fresh(trust, now, max_age)
        self._verify_exposure(
            declaration, attestation, attachments, trust,
            evaluation_time=now, max_age=max_age, withdrawn=trust.withdrawn,
        )
        with self.transaction() as con:
            audit_chain(con)
            return self._record_exposure(con, declaration, attestation, attachments, trust, now=now)

    def record_source_access(
        self, declaration, attestation, attachments, trust, *,
        request_original, expected_request_sha256, source_original, now, max_age,
    ):
        """Release measured source bytes only after their signed managed access is durable."""
        self._fresh(trust, now, max_age)
        declaration = _exposure_declaration(decode(canonical(declaration)))
        require(declaration["format"] == ACCESS_FORMAT, "SOURCE_ACCESS_FIELDS")
        access = declaration["access"]
        limit = Limits().bytes
        require(type(request_original) is bytes and type(source_original) is bytes and
                len(request_original) + len(source_original) <= limit, "SOURCE_ACCESS_ORIGINALS")
        require(raw_digest(request_original) == expected_request_sha256 == access["request"] and
                raw_digest(source_original) == declaration["source"], "SOURCE_ACCESS_ORIGINALS")
        try:
            normalized = _identity(decode(source_original))
        except VerificationError:
            normalized = None
        require(access["canonical_source"] == normalized, "SOURCE_ACCESS_CANONICAL_IDENTITY")
        expected = {
            "format": ACCESS_REQUEST,
            **{key: declaration[key] for key in ("event_id", "generation", "source", "parents", "agent", "exposed_at")},
            **{key: access[key] for key in ("kind", "tool", "canonical_source")},
        }
        if "holdout" in declaration:
            expected["holdout"] = declaration["holdout"]
        require(decode(request_original) == expected, "SOURCE_ACCESS_REQUEST_BINDING")
        unavailable = trust.withdrawn | trust.advisories
        self._verify_exposure(
            declaration, attestation, attachments, trust,
            evaluation_time=now, max_age=max_age, withdrawn=unavailable,
        )
        with self.transaction() as con:
            audit_chain(con)
            result = self._record_exposure(
                con, declaration, attestation, attachments, trust, now=now, access_verified=True,
            )
            decision = self._eligibility(con, result["receipt"]["exposure"], trust)
            self._require_eligible(decision)
            require(not unavailable.intersection(decision["authority_dependencies"]), "WITHDRAWN_SOURCE_ACCESS")
            confirmation = decision["confirmation"]
            allowed_families = {confirmation["family"]} if confirmation is not None else set()
            require(set(decision["protected_source_families"]) <= allowed_families,
                    "PROTECTED_SOURCE_ACCESS_REQUIRED")
        return {**result, "content": source_original}

    @staticmethod
    def _decision_study_access(con, declaration, attestation, closure, trust, *, now):
        """Release a reserved family only for its frozen comparison and signed case opening."""
        if not con.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='decision_study_holdouts'").fetchone():
            return
        rows = con.execute("""
            WITH reached(source) AS (SELECT value FROM json_each(?)),
            held(holdout) AS (SELECT m.holdout FROM reached JOIN lineage_holdout_members m USING(source)
                              UNION SELECT h.holdout FROM reached JOIN lineage_holdouts h ON h.family=reached.source)
            SELECT s.holdout, s.study, d.declaration, f.protocol, f.receipt, f.adoption
            FROM held JOIN decision_study_holdouts s USING(holdout) LEFT JOIN decision_studies d ON d.id=s.study
            LEFT JOIN promotion_confirmation_reservations r USING(holdout)
            LEFT JOIN promotion_freezes f ON f.id=r.protocol
        """, (canonical(sorted(closure)).decode("ascii"),))
        for holdout, study, raw_study, raw_protocol, raw_freeze, raw_adoption in rows:
            require(holdout == declaration.get("holdout") and raw_freeze is not None and raw_study is not None,
                    "DECISION_STUDY_EARLY_EXPOSURE")
            from . import decision_study, draw_witness, promotion_panel, source_decision_study
            from .promotion import _restore, _roles, _signed
            protocol, freeze = decode(raw_protocol), decode(raw_freeze)
            doc = decision_study._declaration(raw_study)
            require(raw_digest(raw_study) == study and
                    canonical(doc["evaluation"]) == canonical({**protocol, "candidate": None}) and
                    _identity(protocol) == freeze["protocol"] and
                    freeze.get("decision_training_update", {}).get("prospective_study") == study and
                    any(case["holdout"] == holdout and case["source"] == declaration["source"]
                        for case in protocol["confirmation"]["cases"]), "DECISION_STUDY_EARLY_EXPOSURE")
            if promotion_panel.enabled(protocol):
                draw = promotion_panel.frozen(con, protocol, freeze["protocol"], freeze)
                selected = promotion_panel.project(protocol, freeze["protocol"], draw)
                require(any(case["holdout"] == holdout for case in selected["confirmation"]["cases"]),
                        "DECISION_STUDY_UNSAMPLED_HOLDOUT")
            if draw_witness.config(protocol):
                capture = draw_witness.current(con, protocol, freeze, trust, now)
                require(capture["registered_at"] <= declaration["exposed_at"], "DRAW_WITNESS_ORDER")
            require(freeze["adopted_at"] <= declaration["exposed_at"] <= attestation["issued_at"],
                    "DECISION_STUDY_EXPOSURE_ORDER")
            _roles(protocol, trust)
            authority = decision_study.training_authorities(con, study)
            require((decision_study.role_authorities(protocol, trust) | source_decision_study.current_pins(con, doc)) <= authority,
                    "DECISION_STUDY_AUTHORITY")
            custody = {pin for case in freeze["evidence_scope"]["case_custody"] for pin in case["authority_dependencies"]}
            require(not (authority | custody | {study, freeze["protocol"], freeze["candidate"]}) &
                    (trust.withdrawn | trust.advisories), "DECISION_STUDY_WITHDRAWN")
            witness, attachments = _restore(decode(raw_adoption))
            _signed(freeze["protocol"], protocol["adopter"], "protocol-commitment", "ADOPT", witness,
                    attachments, trust, attestation["issued_at"], None)

    def _record_exposure(self, con, declaration, attestation, attachments, trust, *, now, access_verified=False):
        """Record a verified exposure inside a caller-owned atomic transaction."""
        access = declaration.get("access")
        require(access is None or access_verified, "SOURCE_ACCESS_ORIGINALS_REQUIRED")
        identity = _identity(declaration)
        retained = _attachments(attestation, attachments)
        raw_declaration, raw_attestation = canonical(declaration), canonical(attestation)
        generation, review = self._generation(con, declaration["generation"], trust)
        self._evaluator_authority(generation, trust)
        authority = _generation_authority(declaration["generation"], generation, review)
        authority["WITHDRAWN_ATTESTATION"].update(_attestation_identities(attestation))
        sources = set(declaration["parents"])
        old_source = con.execute(
            "SELECT parents FROM lineage_sources WHERE source=?", (declaration["source"],),
        ).fetchone()
        if old_source is not None:
            require(decode(old_source[0]) == declaration["parents"], "SOURCE_LINEAGE_CONFLICT")
            sources.add(declaration["source"])
        _include_authority(authority, self._source_authority(con, sources, trust))
        closure = authority["WITHDRAWN_SOURCE"] | {declaration["source"]}
        if access is not None and access["canonical_source"] is not None:
            closure.add(access["canonical_source"])
        authority["WITHDRAWN_SOURCE"] = closure
        self._decision_study_access(con, declaration, attestation, closure, trust, now=now)
        self._require_eligible({"reasons": [reason for reason, dependencies in authority.items()
                                            if dependencies & trust.withdrawn]})
        old = con.execute(
            "SELECT declaration,attestation,origin_payload,origin_signature "
            "FROM lineage_exposures WHERE exposure=?", (identity,),
        ).fetchone()
        if "holdout" in declaration:
            self._confirmation(con, declaration, trust, recorded=old is not None)
            from .adaptive_risk import check_adaptive_slot
            check_adaptive_slot(con, declaration, trust)
        if old is not None:
            require(old == (raw_declaration, raw_attestation,
                            retained[attestation["payload"]["sha256"]],
                            retained[attestation["signature"]["sha256"]]),
                    "IDEMPOTENCY_CONFLICT")
            return _result("EXISTING", self._exposure_receipt(declaration))
        require(con.execute(
            "SELECT 1 FROM lineage_exposures WHERE event_id=?", (declaration["event_id"],),
        ).fetchone() is None, "DUPLICATE_EXPOSURE_EVENT")
        if old_source is None:
            con.execute(
                "INSERT INTO lineage_sources VALUES (?,?)",
                (declaration["source"], canonical(declaration["parents"])),
            )
        con.execute(
            "INSERT INTO lineage_exposures VALUES (?,?,?,?,?,?,?,?)",
            (identity, declaration["event_id"], declaration["generation"],
             declaration["source"], raw_declaration, raw_attestation,
             retained[attestation["payload"]["sha256"]],
             retained[attestation["signature"]["sha256"]]),
        )
        # Commit accesses to all registered families reached through signed parent links.
        # This also runs for 0.1 callers and inside a controlled campaign transaction.
        for source in closure:
            con.execute(
                "INSERT OR IGNORE INTO lineage_holdout_access(holdout,exposure) "
                "SELECT holdout,? FROM lineage_holdout_members WHERE source=? "
                "UNION SELECT holdout,? FROM lineage_holdouts WHERE family=?", (identity, source, identity, source),
            )
        append_event(con, "training-exposure-recorded", {
            "exposure": identity, "event_id": declaration["event_id"],
            "generation": declaration["generation"], "source": declaration["source"],
            "parents": declaration["parents"],
            **({"access": access} if access is not None else {}),
        })
        return _result("RECORDED", self._exposure_receipt(declaration))

    @staticmethod
    def _verify_feedback(declaration, attestation, attachments, trust, *,
                         evaluation_time: int, max_age: int | None, withdrawn) -> None:
        _feedback_declaration(declaration)
        identity = _identity(declaration)
        body = verify_attestation(
            attestation, attachments, trust.issuers, subject=identity, purpose="review",
            evaluation_time=evaluation_time, max_age=max_age, withdrawn=withdrawn,
        )
        expected = {
            "format": "scicert-training-feedback-record/0.1",
            "declaration": identity, "decision": "RECORD",
            **{key: declaration[key] for key in _FEEDBACK_FIELDS - {"format"}},
        }
        require(body == expected, "FEEDBACK_REVIEW_MISMATCH")

    @staticmethod
    def _feedback_receipt(declaration, generation: str, evaluator: str) -> dict[str, Any]:
        return {
            "format": "scicert-training-feedback-receipt/0.1",
            "feedback_record": _identity(declaration), "event_id": declaration["event_id"],
            "exposure": declaration["exposure"], "generation": generation,
            "evaluator": evaluator, "feedback": deepcopy(declaration["feedback"]),
            "feedback_at": declaration["feedback_at"],
            "scope": "durable-exposure-before-feedback-only",
            "external_chronology_established": False,
            "qualification_status": "NOT_QUALIFIED",
        }

    def record_feedback(
        self, declaration: dict[str, Any], attestation: dict[str, Any],
        attachments: dict[str, bytes], trust: TrustSnapshot, *, now: int, max_age: int,
    ) -> dict[str, Any]:
        """Commit feedback only after its exact exposure, then return the feedback."""
        self._fresh(trust, now, max_age)
        self._verify_feedback(
            declaration, attestation, attachments, trust,
            evaluation_time=now, max_age=max_age, withdrawn=trust.withdrawn,
        )
        with self.transaction() as con:
            audit_chain(con)
            return self._record_feedback(con, declaration, attestation, attachments, trust)

    def _record_feedback(self, con, declaration, attestation, attachments, trust):
        """Record verified feedback inside a caller-owned atomic transaction."""
        identity = _identity(declaration)
        retained = _attachments(attestation, attachments)
        raw_declaration, raw_attestation = canonical(declaration), canonical(attestation)
        exposure, _ = self._exposure(con, declaration["exposure"], trust)
        generation, _ = self._generation(con, exposure["generation"], trust)
        require(attestation["signer_id"] == generation["evaluator"],
                "FEEDBACK_EVALUATOR_MISMATCH")
        require(declaration["feedback_at"] >= exposure["exposed_at"],
                "FEEDBACK_CHRONOLOGY")
        eligibility = self._eligibility(con, declaration["exposure"], trust)
        self._require_eligible(eligibility)
        receipt = self._feedback_receipt(
            declaration, exposure["generation"], generation["evaluator"],
        )
        if eligibility["confirmation"] is not None:
            from .adaptive_risk import check_adaptive_slot
            check_adaptive_slot(con, exposure, trust, feedback=declaration)
            receipt["confirmation"] = eligibility["confirmation"]
            require(con.execute("SELECT 1 FROM lineage_feedback WHERE exposure=? AND feedback<>?",
                                (declaration["exposure"], identity)).fetchone() is None,
                    "HOLDOUT_FEEDBACK_ALREADY_RELEASED")
        old = con.execute(
            "SELECT declaration,attestation,review_payload,review_signature "
            "FROM lineage_feedback WHERE feedback=?", (identity,),
        ).fetchone()
        if old is not None:
            require(old == (raw_declaration, raw_attestation,
                            retained[attestation["payload"]["sha256"]],
                            retained[attestation["signature"]["sha256"]]),
                    "IDEMPOTENCY_CONFLICT")
            return _result("EXISTING", receipt)
        require(con.execute(
            "SELECT 1 FROM lineage_feedback WHERE event_id=?", (declaration["event_id"],),
        ).fetchone() is None, "DUPLICATE_FEEDBACK_EVENT")
        con.execute(
            "INSERT INTO lineage_feedback VALUES (?,?,?,?,?,?,?)",
            (identity, declaration["event_id"], declaration["exposure"], raw_declaration,
             raw_attestation, retained[attestation["payload"]["sha256"]],
             retained[attestation["signature"]["sha256"]]),
        )
        append_event(con, "training-feedback-recorded", {
            "feedback": identity, "event_id": declaration["event_id"],
            "exposure": declaration["exposure"], "generation": exposure["generation"],
        })
        return _result("RECORDED", receipt)

    def snapshot(self) -> dict[str, Any]:
        """Return durable counts and an audit head, not a completeness claim."""
        with self.read_transaction() as con:
            return self._snapshot(con)

    @staticmethod
    def _snapshot(con) -> dict[str, Any]:
        counts = {}
        for name, table in (
            ("generations", "lineage_generations"),
            ("sources", "lineage_sources"),
            ("exposures", "lineage_exposures"),
            ("feedback", "lineage_feedback"),
        ):
            counts[name] = con.execute(f"SELECT count(*) FROM {table}").fetchone()[0]
        return {
            **counts, "audit": audit_chain(con),
            "external_chronology_established": False,
            "global_completeness_established": False,
            "qualification_status": "NOT_QUALIFIED",
        }
