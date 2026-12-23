"""Bounded host-local campaign and provenance execution records.

The ledger records attempts and their scientific effects; it does not execute
producers, authenticate external authorities, or decide scientific validity.
Exactly-once accounting applies only to records held by this ledger.  A host
must durably store each checkpoint before an external side effect and retain
its latest acknowledged head to detect rollback when resuming.

All timestamps are caller-declared logical values, not an external chronology.
Decision verdicts are attributed records only.  Revalidation checks current
execution identities and recorded dependency corrections/retractions; a
``CURRENT`` result is not qualification, reward eligibility, measured
improvement, training eligibility, or checkpoint-promotion authority.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass
import re
from threading import RLock
from types import MappingProxyType
from typing import Any, Mapping

from ...campaign.database import Database
from ...core.budget import Limits
from ...core.codec import canonical, decode, ingress, raw_digest
from ...core.errors import VerificationError, require
from ...campaign.resources import ZERO
from .scientific_record_contract import (
    attempt_plan, budget_annotation, observation_plan, scientific_contact, scientific_policy,
    scientific_request, scientific_terminal,
)


CHECKPOINT_FORMAT = "scicert-language-v1-campaign-checkpoint/1"
SINGLE_USE_CONFIRMATION = "scicert-language-v1-single-use-confirmation/1"
AUTHORIZED_CONFIRMATION = "scicert-language-v1-single-use-confirmation/2"
_WORKFLOW_ACCESS = "scicert-language-v1-governed-workflow-access/1"
_WORKFLOW_RESULT = "scicert-language-v1-governed-workflow-terminal/1"
_WORKFLOW_REALIZATION = "scicert-language-v1-governed-recorded-realization/1"
_WORKFLOW_PRODUCER_EFFECT = "scicert-language-v1-governed-producer-effect/1"
_WORKFLOW_SOURCE_SAMPLING = "scicert-language-v1-governed-finite-sampling/1"
SCOPE = "host-ledger-recorded-attempts-only"
MAX_IDENTITIES = 64
MAX_EVIDENCE = 256
MAX_EVENTS = 4096 + 16384 + 4096 + 8192
MAX_CHECKPOINT_BYTES = 16_000_000

RECORD_LIMITS = Limits(
    bytes=1_000_000, depth=64, nodes=100_000, string_chars=8192,
    objects=10_000, graph_depth=4096, input_integer_bits=4096,
    arithmetic_bits=262_144, steps=1_000_000, seconds=60,
)
CHECKPOINT_LIMITS = Limits(
    bytes=MAX_CHECKPOINT_BYTES, depth=128, nodes=2_000_000,
    string_chars=8192, objects=100_000, graph_depth=4096,
    input_integer_bits=4096, arithmetic_bits=262_144,
    steps=10_000_000, seconds=60,
)
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}\Z")
_TERMINAL_OUTCOMES = frozenset({
    "SUCCESS", "FAILED", "UNSUPPORTED", "RESOURCE_LIMIT", "CANCELLED", "UNRESOLVED",
})
_RETRYABLE_OUTCOMES = frozenset({"FAILED", "UNSUPPORTED", "RESOURCE_LIMIT", "CANCELLED"})
_VERDICTS = {
    "SELECTION": frozenset({"SELECTED", "NOT_SELECTED", "UNRESOLVED"}),
    "QUALIFICATION": frozenset({"ELIGIBLE", "INELIGIBLE", "UNRESOLVED"}),
    "TRAINING_ELIGIBILITY": frozenset({"ELIGIBLE", "INELIGIBLE", "UNRESOLVED"}),
    "REWARD_ELIGIBILITY": frozenset({"ELIGIBLE", "INELIGIBLE", "UNRESOLVED"}),
    "MEASURED_IMPROVEMENT": frozenset({"ESTABLISHED", "NOT_ESTABLISHED", "UNRESOLVED"}),
    "CHECKPOINT_PROMOTION": frozenset({"PROMOTE", "REJECT", "UNRESOLVED"}),
}


def _text(value: Any, code: str) -> str:
    require(
        type(value) is str and 1 <= len(value) <= 256
        and all(32 <= ord(character) <= 126 for character in value),
        code,
    )
    return value


def _time(value: Any, code: str) -> int:
    require(type(value) is int and 0 <= value < 2**63, code)
    return value


def _json(value: Any) -> Any:
    return _freeze(ingress(value, RECORD_LIMITS))


def _freeze(value: Any) -> Any:
    if type(value) is dict:
        return MappingProxyType({key: _freeze(child) for key, child in value.items()})
    if type(value) is list:
        return tuple(_freeze(child) for child in value)
    return value


def _plain(value: Any) -> Any:
    if isinstance(value, Mapping):
        return {key: _plain(child) for key, child in value.items()}
    if type(value) is tuple:
        return [_plain(child) for child in value]
    return value


def _fields(value: Any, expected: set[str], code: str) -> dict[str, Any]:
    require(type(value) is dict and set(value) == expected, code)
    return value


def _references(value: Any, code: str) -> tuple[str, ...]:
    require(type(value) in {list, tuple} and len(value) <= MAX_EVIDENCE, code)
    result = tuple(_text(item, code) for item in value)
    require(len(set(result)) == len(result), code)
    return result


def _record_identity(record: Any) -> str:
    return raw_digest(canonical(record.to_dict(), RECORD_LIMITS))


def _optional_head(value: Any) -> str | None:
    require(
        value is None or type(value) is str and _DIGEST.fullmatch(value) is not None,
        "CHECKPOINT_HEAD_IDENTITY",
    )
    return value


@dataclass(frozen=True)
class ExecutionIdentity:
    """Exact source, linked module, runtime, and named data identities."""

    source: str
    module: str
    runtime: str
    data: tuple[tuple[str, str], ...] = ()

    def __init__(self, source: str, module: str, runtime: str, data=()):
        object.__setattr__(self, "source", _text(source, "SOURCE_IDENTITY"))
        object.__setattr__(self, "module", _text(module, "MODULE_IDENTITY"))
        object.__setattr__(self, "runtime", _text(runtime, "RUNTIME_IDENTITY"))
        if type(data) is dict:
            items = tuple(data.items())
        else:
            require(type(data) in {list, tuple}, "DATA_IDENTITIES")
            items = tuple(data)
        require(len(items) <= MAX_IDENTITIES, "DATA_IDENTITY_LIMIT")
        normalized = []
        for item in items:
            require(type(item) in {list, tuple} and len(item) == 2, "DATA_IDENTITIES")
            normalized.append((
                _text(item[0], "DATA_IDENTITY"), _text(item[1], "DATA_IDENTITY"),
            ))
        names = [name for name, _ in normalized]
        require(len(set(names)) == len(names), "DUPLICATE_DATA_IDENTITY")
        object.__setattr__(self, "data", tuple(sorted(normalized)))

    def to_dict(self) -> dict[str, Any]:
        return {
            "source": self.source, "module": self.module, "runtime": self.runtime,
            "data": {name: identity for name, identity in self.data},
        }

    @classmethod
    def from_dict(cls, value: Any) -> ExecutionIdentity:
        _fields(value, {"source", "module", "runtime", "data"}, "EXECUTION_IDENTITY_FIELDS")
        require(type(value["data"]) is dict, "DATA_IDENTITIES")
        return cls(value["source"], value["module"], value["runtime"], value["data"])


@dataclass(frozen=True)
class Campaign:
    """Frozen protocol, selection policy, execution identity, and cutoffs."""

    campaign_id: str
    execution: ExecutionIdentity
    protocol_identity: str
    selection_policy_identity: str
    confirmation_cutoff: int
    selection_cutoff: int
    retry_limit: int
    protocol: Any
    selection_policy: Any

    def __init__(
        self, campaign_id: str, execution: ExecutionIdentity, *,
        protocol_identity: str, selection_policy_identity: str,
        confirmation_cutoff: int, selection_cutoff: int, retry_limit: int = 0,
        protocol: Any = None, selection_policy: Any = None,
    ) -> None:
        object.__setattr__(self, "campaign_id", _text(campaign_id, "CAMPAIGN_IDENTITY"))
        require(type(execution) is ExecutionIdentity, "EXECUTION_IDENTITY")
        object.__setattr__(self, "execution", execution)
        object.__setattr__(self, "protocol_identity", _text(protocol_identity, "PROTOCOL_IDENTITY"))
        object.__setattr__(
            self, "selection_policy_identity",
            _text(selection_policy_identity, "SELECTION_POLICY_IDENTITY"),
        )
        confirmation = _time(confirmation_cutoff, "CONFIRMATION_CUTOFF")
        selection = _time(selection_cutoff, "SELECTION_CUTOFF")
        require(confirmation <= selection, "CUTOFF_ORDER")
        object.__setattr__(self, "confirmation_cutoff", confirmation)
        object.__setattr__(self, "selection_cutoff", selection)
        require(type(retry_limit) is int and 0 <= retry_limit <= 64, "RETRY_LIMIT")
        object.__setattr__(self, "retry_limit", retry_limit)
        object.__setattr__(self, "protocol", _json({} if protocol is None else protocol))
        object.__setattr__(self, "selection_policy", _json({} if selection_policy is None else selection_policy))

    @property
    def identity(self) -> str:
        return _record_identity(self)

    def to_dict(self) -> dict[str, Any]:
        return {
            "format": "scicert-language-v1-campaign/1",
            "campaign_id": self.campaign_id, "execution": self.execution.to_dict(),
            "protocol_identity": self.protocol_identity,
            "selection_policy_identity": self.selection_policy_identity,
            "confirmation_cutoff": self.confirmation_cutoff,
            "selection_cutoff": self.selection_cutoff, "retry_limit": self.retry_limit,
            "protocol": _plain(self.protocol), "selection_policy": _plain(self.selection_policy),
        }

    @classmethod
    def from_dict(cls, value: Any) -> Campaign:
        _fields(value, {
            "format", "campaign_id", "execution", "protocol_identity",
            "selection_policy_identity", "confirmation_cutoff", "selection_cutoff",
            "retry_limit", "protocol", "selection_policy",
        }, "CAMPAIGN_FIELDS")
        require(value["format"] == "scicert-language-v1-campaign/1", "CAMPAIGN_FORMAT")
        return cls(
            value["campaign_id"], ExecutionIdentity.from_dict(value["execution"]),
            protocol_identity=value["protocol_identity"],
            selection_policy_identity=value["selection_policy_identity"],
            confirmation_cutoff=value["confirmation_cutoff"],
            selection_cutoff=value["selection_cutoff"], retry_limit=value["retry_limit"],
            protocol=value["protocol"], selection_policy=value["selection_policy"],
        )


@dataclass(frozen=True)
class Attempt:
    """An immutable pre-call request and its single-parent retry lineage."""

    attempt_id: str
    request_id: str
    operation_id: str
    campaign_id: str
    execution: ExecutionIdentity
    registered_at: int
    request: Any
    retry_of: str | None = None
    retry_index: int = 0

    def __init__(
        self, attempt_id: str, request_id: str, operation_id: str, campaign_id: str,
        execution: ExecutionIdentity, registered_at: int, request: Any, *,
        retry_of: str | None = None, retry_index: int = 0,
    ) -> None:
        for name, value in (
            ("ATTEMPT_IDENTITY", attempt_id), ("REQUEST_IDENTITY", request_id),
            ("OPERATION_IDENTITY", operation_id), ("CAMPAIGN_IDENTITY", campaign_id),
        ):
            _text(value, name)
        object.__setattr__(self, "attempt_id", attempt_id)
        object.__setattr__(self, "request_id", request_id)
        object.__setattr__(self, "operation_id", operation_id)
        object.__setattr__(self, "campaign_id", campaign_id)
        require(type(execution) is ExecutionIdentity, "EXECUTION_IDENTITY")
        object.__setattr__(self, "execution", execution)
        object.__setattr__(self, "registered_at", _time(registered_at, "REGISTRATION_TIME"))
        object.__setattr__(self, "request", _json(request))
        require(retry_of is None or type(retry_of) is str, "RETRY_LINEAGE")
        if retry_of is not None:
            _text(retry_of, "RETRY_LINEAGE")
        require(type(retry_index) is int and 0 <= retry_index <= 64, "RETRY_INDEX")
        require((retry_of is None) == (retry_index == 0), "RETRY_LINEAGE")
        object.__setattr__(self, "retry_of", retry_of)
        object.__setattr__(self, "retry_index", retry_index)

    @property
    def identity(self) -> str:
        return _record_identity(self)

    def to_dict(self) -> dict[str, Any]:
        return {
            "format": "scicert-language-v1-attempt/1", "attempt_id": self.attempt_id,
            "request_id": self.request_id, "operation_id": self.operation_id,
            "campaign_id": self.campaign_id, "execution": self.execution.to_dict(),
            "registered_at": self.registered_at, "request": _plain(self.request),
            "retry_of": self.retry_of, "retry_index": self.retry_index,
        }

    @classmethod
    def from_dict(cls, value: Any) -> Attempt:
        _fields(value, {
            "format", "attempt_id", "request_id", "operation_id", "campaign_id",
            "execution", "registered_at", "request", "retry_of", "retry_index",
        }, "ATTEMPT_FIELDS")
        require(value["format"] == "scicert-language-v1-attempt/1", "ATTEMPT_FORMAT")
        return cls(
            value["attempt_id"], value["request_id"], value["operation_id"],
            value["campaign_id"], ExecutionIdentity.from_dict(value["execution"]),
            value["registered_at"], value["request"], retry_of=value["retry_of"],
            retry_index=value["retry_index"],
        )


@dataclass(frozen=True)
class Observation:
    """An access, transformation, output, random draw, or terminal outcome."""

    observation_id: str
    attempt_id: str
    kind: str
    role: str
    subject_identity: str
    observed_at: int
    payload: Any
    inputs: tuple[str, ...] = ()
    output_identity: str | None = None
    outcome: str | None = None

    def __init__(
        self, observation_id: str, attempt_id: str, *, kind: str, role: str,
        subject_identity: str, observed_at: int, payload: Any = None,
        inputs=(), output_identity: str | None = None, outcome: str | None = None,
    ) -> None:
        object.__setattr__(self, "observation_id", _text(observation_id, "OBSERVATION_IDENTITY"))
        object.__setattr__(self, "attempt_id", _text(attempt_id, "ATTEMPT_IDENTITY"))
        require(kind in {"ACCESS", "TRANSFORMATION", "OUTPUT", "RANDOM_DRAW", "PRODUCER_CALL", "INPUT_CONTACT", "TERMINAL"}, "OBSERVATION_KIND")
        require(role in {"EXPLORATORY", "FIT", "CALIBRATION", "VALIDATION", "CONFIRMATION"}, "OBSERVATION_ROLE")
        object.__setattr__(self, "kind", kind)
        object.__setattr__(self, "role", role)
        object.__setattr__(self, "subject_identity", _text(subject_identity, "SUBJECT_IDENTITY"))
        object.__setattr__(self, "observed_at", _time(observed_at, "OBSERVATION_TIME"))
        object.__setattr__(self, "payload", _json(payload))
        object.__setattr__(self, "inputs", _references(inputs, "OBSERVATION_INPUTS"))
        require(output_identity is None or type(output_identity) is str, "OUTPUT_IDENTITY")
        if output_identity is not None:
            _text(output_identity, "OUTPUT_IDENTITY")
        object.__setattr__(self, "output_identity", output_identity)
        require(outcome in _TERMINAL_OUTCOMES or outcome is None, "ATTEMPT_OUTCOME")
        require((kind == "TERMINAL") == (outcome is not None), "TERMINAL_OUTCOME")
        if kind == "TRANSFORMATION":
            require(bool(inputs) and output_identity is not None, "TRANSFORMATION_LINEAGE")
        if kind == "OUTPUT":
            require(output_identity is not None, "OUTPUT_IDENTITY")
        object.__setattr__(self, "outcome", outcome)

    @property
    def identity(self) -> str:
        return _record_identity(self)

    def to_dict(self) -> dict[str, Any]:
        return {
            "format": "scicert-language-v1-observation/1",
            "observation_id": self.observation_id, "attempt_id": self.attempt_id,
            "kind": self.kind, "role": self.role, "subject_identity": self.subject_identity,
            "observed_at": self.observed_at, "payload": _plain(self.payload),
            "inputs": list(self.inputs), "output_identity": self.output_identity,
            "outcome": self.outcome,
        }

    @classmethod
    def from_dict(cls, value: Any) -> Observation:
        _fields(value, {
            "format", "observation_id", "attempt_id", "kind", "role",
            "subject_identity", "observed_at", "payload", "inputs",
            "output_identity", "outcome",
        }, "OBSERVATION_FIELDS")
        require(value["format"] == "scicert-language-v1-observation/1", "OBSERVATION_FORMAT")
        return cls(
            value["observation_id"], value["attempt_id"], kind=value["kind"], role=value["role"],
            subject_identity=value["subject_identity"], observed_at=value["observed_at"],
            payload=value["payload"], inputs=value["inputs"],
            output_identity=value["output_identity"], outcome=value["outcome"],
        )


def _check_governed_producer_effect(observation, access, previous):
    code = "CAMPAIGN_WORKFLOW_PRODUCER_EFFECT"
    fields = {
        "format", "access_observation_id", "access_observation_sha256", "workflow_identity", "binding",
        "contract_identity", "effects", "call_event", "disposition_event", "arguments_sha256", "disposition",
        "failure_code", "witness_sha256", "returned_value_sha256", "input_original_sha256", "output_original_sha256",
    }
    payload = observation.payload
    require(set(payload) == fields and observation.kind == "PRODUCER_CALL" and observation.role == "CONFIRMATION"
            and access is not None and access.payload.get("capture_producer_effects") is True
            and observation.observed_at >= access.observed_at
            and payload["access_observation_id"] == access.observation_id
            and payload["access_observation_sha256"] == access.identity, code)
    for key in ("workflow_identity", "arguments_sha256"):
        require(type(payload[key]) is str and _DIGEST.fullmatch(payload[key]), code)
    _text(payload["contract_identity"], code)
    require(type(payload["binding"]) is str and bool(payload["binding"])
            and type(payload["effects"]) is tuple and all(type(item) is str and item for item in payload["effects"]), code)
    call, end = (payload[key] for key in ("call_event", "disposition_event"))
    disposition = payload["disposition"]
    require(type(call) is int and call >= 0 and disposition in ("RETURNED", "FAILED", "UNRESOLVED")
            and (end is None if disposition == "UNRESOLVED" else type(end) is int and call < end)
            and (previous is None or (type(previous.payload["disposition_event"]) is int
                                      and previous.payload["disposition_event"] < call)), code)
    failure = payload["failure_code"]
    require(type(failure) is str and bool(failure) if disposition == "FAILED" else failure is None, code)
    witness, value, original_input, original_output = (
        payload[key] for key in ("witness_sha256", "returned_value_sha256", "input_original_sha256", "output_original_sha256")
    )
    if disposition == "RETURNED":
        require(all(type(pin) is str and _DIGEST.fullmatch(pin) for pin in (witness, value))
                and ((original_input is None and original_output is None)
                     or all(type(pin) is str and _DIGEST.fullmatch(pin) for pin in (original_input, original_output))), code)
    else:
        require(all(pin is None for pin in (witness, value, original_input, original_output)), code)
    arguments = payload["arguments_sha256"]
    expected_inputs = (arguments,) if original_input is None else tuple(dict.fromkeys((arguments, original_input)))
    require(observation.subject_identity == arguments and observation.inputs == expected_inputs
            and observation.output_identity == (original_output or value), code)


def _check_source_sampling(observation, access, earlier):
    from .campaign_source_sampling import MAX_TOTAL_ATTEMPTS

    code = "CAMPAIGN_SOURCE_SAMPLING"
    payload = observation.payload
    adopted = {} if access is None else access.payload.get("sampling_request_pins", {})
    name = payload.get("binding")
    require(observation.kind == "RANDOM_DRAW" and observation.role == "CONFIRMATION"
            and isinstance(adopted, Mapping) and type(name) is str and name in adopted
            and payload.get("request_sha256") == adopted[name]
            and name not in {item.payload["binding"] for item in earlier}
            and payload.get("access_observation_id") == access.observation_id
            and payload.get("access_observation_sha256") == access.identity
            and observation.observed_at >= access.observed_at, code)
    require(all(type(payload.get(key)) is str and _DIGEST.fullmatch(payload[key])
                for key in ("workflow_identity", "request_sha256", "result_sha256", "law_sha256", "stream_sha256"))
            and payload.get("physical_randomness_established") is False
            and payload.get("statistical_independence_established") is False, code)
    status, stop, attempts = (payload.get(key) for key in ("status", "stop_reason", "attempts"))
    require((status, stop) in (("COMPLETE", "requested_samples"), ("STOPPED", "match_count"),
                               ("PARTIAL", "attempt_limit"), ("PARTIAL", "trace_limit"))
            and type(attempts) is tuple
            and len(attempts) + sum(len(item.payload["attempts"]) for item in earlier) <= MAX_TOTAL_ATTEMPTS, code)
    for counter, row in enumerate(attempts):
        require(isinstance(row, Mapping) and set(row) == {"counter", "accepted", "sha256"}
                and type(row["counter"]) is int and row["counter"] == counter and type(row["accepted"]) is bool
                and type(row["sha256"]) is str and _DIGEST.fullmatch(row["sha256"]), code)
    require(type(payload.get("sample_count")) is int and payload["sample_count"] == sum(item["accepted"] for item in attempts)
            and observation.subject_identity == payload["request_sha256"]
            and observation.output_identity == payload["result_sha256"]
            and observation.inputs == tuple(dict.fromkeys((
                payload["request_sha256"], payload["law_sha256"], payload["stream_sha256"],
            ))), code)


@dataclass(frozen=True)
class Decision:
    """An attributed verdict over an exact ledger prefix, not new authority."""

    decision_id: str
    campaign_id: str
    kind: str
    verdict: str
    policy_identity: str
    authority_identity: str
    decided_at: int
    evidence_cutoff: int
    observations: tuple[str, ...]
    decisions: tuple[str, ...]
    feedback: tuple[str, ...]
    payload: Any

    def __init__(
        self, decision_id: str, campaign_id: str, *, kind: str, verdict: str,
        policy_identity: str, authority_identity: str, decided_at: int,
        evidence_cutoff: int, observations=(), decisions=(), feedback=(), payload: Any = None,
    ) -> None:
        object.__setattr__(self, "decision_id", _text(decision_id, "DECISION_IDENTITY"))
        object.__setattr__(self, "campaign_id", _text(campaign_id, "CAMPAIGN_IDENTITY"))
        require(kind in _VERDICTS and verdict in _VERDICTS[kind], "DECISION_VERDICT")
        object.__setattr__(self, "kind", kind)
        object.__setattr__(self, "verdict", verdict)
        object.__setattr__(self, "policy_identity", _text(policy_identity, "POLICY_IDENTITY"))
        object.__setattr__(self, "authority_identity", _text(authority_identity, "AUTHORITY_IDENTITY"))
        object.__setattr__(self, "decided_at", _time(decided_at, "DECISION_TIME"))
        object.__setattr__(self, "evidence_cutoff", _time(evidence_cutoff, "EVIDENCE_CUTOFF"))
        object.__setattr__(self, "observations", _references(observations, "DECISION_OBSERVATIONS"))
        object.__setattr__(self, "decisions", _references(decisions, "DECISION_DEPENDENCIES"))
        object.__setattr__(self, "feedback", _references(feedback, "DECISION_FEEDBACK"))
        require(
            len(self.observations) + len(self.decisions) + len(self.feedback) <= MAX_EVIDENCE,
            "DECISION_EVIDENCE_LIMIT",
        )
        object.__setattr__(self, "payload", _json(payload))

    @property
    def identity(self) -> str:
        return _record_identity(self)

    def to_dict(self) -> dict[str, Any]:
        return {
            "format": "scicert-language-v1-decision/1", "decision_id": self.decision_id,
            "campaign_id": self.campaign_id, "kind": self.kind, "verdict": self.verdict,
            "policy_identity": self.policy_identity, "authority_identity": self.authority_identity,
            "decided_at": self.decided_at, "evidence_cutoff": self.evidence_cutoff,
            "observations": list(self.observations), "decisions": list(self.decisions),
            "feedback": list(self.feedback), "payload": _plain(self.payload),
        }

    @classmethod
    def from_dict(cls, value: Any) -> Decision:
        _fields(value, {
            "format", "decision_id", "campaign_id", "kind", "verdict", "policy_identity",
            "authority_identity", "decided_at", "evidence_cutoff", "observations",
            "decisions", "feedback", "payload",
        }, "DECISION_FIELDS")
        require(value["format"] == "scicert-language-v1-decision/1", "DECISION_FORMAT")
        return cls(
            value["decision_id"], value["campaign_id"], kind=value["kind"], verdict=value["verdict"],
            policy_identity=value["policy_identity"], authority_identity=value["authority_identity"],
            decided_at=value["decided_at"], evidence_cutoff=value["evidence_cutoff"],
            observations=value["observations"], decisions=value["decisions"],
            feedback=value["feedback"], payload=value["payload"],
        )


@dataclass(frozen=True)
class Feedback:
    """An append-only annotation, substantive correction, or retraction."""

    feedback_id: str
    target_id: str
    kind: str
    recorded_at: int
    reason: str
    payload: Any

    def __init__(
        self, feedback_id: str, target_id: str, *, kind: str,
        recorded_at: int, reason: str, payload: Any = None,
    ) -> None:
        object.__setattr__(self, "feedback_id", _text(feedback_id, "FEEDBACK_IDENTITY"))
        object.__setattr__(self, "target_id", _text(target_id, "FEEDBACK_TARGET"))
        require(kind in {"ANNOTATION", "CORRECTION", "RETRACTION"}, "FEEDBACK_KIND")
        object.__setattr__(self, "kind", kind)
        object.__setattr__(self, "recorded_at", _time(recorded_at, "FEEDBACK_TIME"))
        object.__setattr__(self, "reason", _text(reason, "FEEDBACK_REASON"))
        object.__setattr__(self, "payload", _json(payload))

    @property
    def identity(self) -> str:
        return _record_identity(self)

    def to_dict(self) -> dict[str, Any]:
        return {
            "format": "scicert-language-v1-feedback/1", "feedback_id": self.feedback_id,
            "target_id": self.target_id, "kind": self.kind, "recorded_at": self.recorded_at,
            "reason": self.reason, "payload": _plain(self.payload),
        }

    @classmethod
    def from_dict(cls, value: Any) -> Feedback:
        _fields(value, {
            "format", "feedback_id", "target_id", "kind", "recorded_at", "reason", "payload",
        }, "FEEDBACK_FIELDS")
        require(value["format"] == "scicert-language-v1-feedback/1", "FEEDBACK_FORMAT")
        return cls(
            value["feedback_id"], value["target_id"], kind=value["kind"],
            recorded_at=value["recorded_at"], reason=value["reason"], payload=value["payload"],
        )


@dataclass(frozen=True)
class CampaignLimits:
    """Finite host storage/replay limits; values may only tighten hard caps."""

    max_attempts: int = 256
    max_observations: int = 2048
    max_decisions: int = 512
    max_feedback: int = 2048
    max_retries: int = 32
    max_checkpoint_bytes: int = 8_000_000

    def __post_init__(self) -> None:
        caps = {
            "max_attempts": 4096, "max_observations": 16384,
            "max_decisions": 4096, "max_feedback": 8192,
            "max_retries": 64, "max_checkpoint_bytes": MAX_CHECKPOINT_BYTES,
        }
        for name, cap in caps.items():
            value = getattr(self, name)
            require(type(value) is int and 1 <= value <= cap, "CAMPAIGN_LIMITS")

    @property
    def max_events(self) -> int:
        return self.max_attempts + self.max_observations + self.max_decisions + self.max_feedback

    def to_dict(self) -> dict[str, int]:
        return asdict(self)

    @classmethod
    def from_dict(cls, value: Any) -> CampaignLimits:
        _fields(value, {
            "max_attempts", "max_observations", "max_decisions", "max_feedback",
            "max_retries", "max_checkpoint_bytes",
        }, "CAMPAIGN_LIMIT_FIELDS")
        return cls(**value)


class CampaignLedger:
    """Thread-safe, append-only host ledger with deterministic checkpoints."""

    def __init__(self, campaign: Campaign, *, limits: CampaignLimits | None = None) -> None:
        require(type(campaign) is Campaign, "CAMPAIGN_REQUIRED")
        limits = CampaignLimits() if limits is None else limits
        require(type(limits) is CampaignLimits, "CAMPAIGN_LIMITS")
        require(campaign.retry_limit <= limits.max_retries, "RETRY_LIMIT")
        self.campaign = campaign
        self.limits = limits
        self._lock = RLock()
        self._events: list[dict[str, Any]] = []
        self._ids: dict[str, Any] = {}
        self._positions: dict[str, int] = {}
        self._attempts: dict[str, Attempt] = {}
        self._observations: dict[str, Observation] = {}
        self._decisions: dict[str, Decision] = {}
        self._feedback: dict[str, Feedback] = {}
        self._request_ids: dict[str, str] = {}
        self._operation_roots: dict[str, str] = {}
        self._lineage_tips: dict[str, str] = {}
        self._terminal: dict[str, Observation] = {}
        self._confirmation_subjects, self._confirmation_authorities = self._confirmation_policy(campaign.protocol)
        self._claimed_confirmation: set[str] = set()
        self._governed_accesses: dict[str, Observation] = {}
        self._governed_realizations: dict[str, list[Observation]] = {}
        self._governed_producer_effects: dict[str, list[Observation]] = {}
        self._governed_source_sampling: dict[str, list[Observation]] = {}
        self._scientific_cap = scientific_policy(campaign.protocol)
        self._scientific_spend = ZERO
        self._scientific_contacts: dict[str, list[Observation]] = {}

    @staticmethod
    def _confirmation_policy(protocol: Any):
        if not isinstance(protocol, Mapping) or "single_use_confirmation" not in protocol:
            return None, None
        policy = protocol["single_use_confirmation"]
        code = "CAMPAIGN_CONFIRMATION_POLICY"
        require(isinstance(policy, Mapping) and policy.get("format") in (SINGLE_USE_CONFIRMATION, AUTHORIZED_CONFIRMATION), code)
        authorities = None
        if policy["format"] == AUTHORIZED_CONFIRMATION:
            require(set(policy) == {"format", "subjects", "authorities"}, code)
            authorities = policy["authorities"]
            require(isinstance(authorities, Mapping) and set(authorities) == {"custodian", "reviewer"}, code)
            names = tuple(_text(issuer, code) for issuer in authorities.values())
            require(len(set(names)) == len(names), code)
        else:
            require(set(policy) == {"format", "subjects"}, code)
        subjects = policy["subjects"]
        require(type(subjects) is tuple and 0 < len(subjects) <= MAX_EVIDENCE
                and all(type(pin) is str and _DIGEST.fullmatch(pin) for pin in subjects)
                and len(set(subjects)) == len(subjects), code)
        return frozenset(subjects), authorities

    @property
    def head(self) -> str | None:
        with self._lock:
            return self._events[-1]["event_identity"] if self._events else None

    def _existing(self, record: Any, record_id: str) -> Any | None:
        old = self._ids.get(record_id)
        if old is None:
            return None
        require(type(old) is type(record) and old == record, "IDEMPOTENCY_CONFLICT")
        return old

    def _append(self, kind: str, record: Any, record_id: str) -> None:
        require(len(self._events) < self.limits.max_events, "CAMPAIGN_EVENT_LIMIT")
        previous = self._events[-1]["event_identity"] if self._events else None
        body = {
            "sequence": len(self._events) + 1, "previous": previous,
            "kind": kind, "record": record.to_dict(), "record_identity": record.identity,
        }
        event = {**body, "event_identity": raw_digest(canonical(body, RECORD_LIMITS))}
        self._events.append(event)
        self._ids[record_id] = record
        self._positions[record_id] = event["sequence"]

    def record_attempt(self, attempt: Attempt) -> Attempt:
        require(type(attempt) is Attempt, "ATTEMPT_REQUIRED")
        with self._lock:
            existing = self._existing(attempt, attempt.attempt_id)
            if existing is not None:
                return existing
            require(attempt.campaign_id == self.campaign.campaign_id, "CAMPAIGN_MISMATCH")
            require(attempt.execution == self.campaign.execution, "STALE_EXECUTION_IDENTITY")
            require(attempt.request_id not in self._request_ids, "DUPLICATE_REQUEST_IDENTITY")
            require(len(self._attempts) < self.limits.max_attempts, "ATTEMPT_LIMIT")
            if attempt.retry_of is None:
                require(attempt.operation_id not in self._operation_roots, "DUPLICATE_LOGICAL_OPERATION")
                root = attempt.attempt_id
            else:
                parent = self._attempts.get(attempt.retry_of)
                require(parent is not None, "RETRY_PARENT_REQUIRED")
                require(self._lineage_tips.get(attempt.operation_id) == parent.attempt_id, "RETRY_LINEAGE_FORK")
                require(attempt.operation_id == parent.operation_id, "RETRY_OPERATION_MISMATCH")
                require(attempt.execution == parent.execution and attempt.request == parent.request, "RETRY_REQUEST_CHANGED")
                require(attempt.retry_index == parent.retry_index + 1, "RETRY_INDEX")
                require(attempt.retry_index <= self.campaign.retry_limit, "RETRY_LIMIT")
                terminal = self._terminal.get(parent.attempt_id)
                require(terminal is not None, "UNRESOLVED_ATTEMPT")
                require(terminal.outcome in _RETRYABLE_OUTCOMES, "ATTEMPT_NOT_RETRYABLE")
                require(attempt.registered_at >= terminal.observed_at, "RETRY_CHRONOLOGY")
                root = self._operation_roots[parent.operation_id]
            reserved = attempt_plan(attempt, ledger=self) if scientific_request(attempt.request) else ZERO
            self._append("attempt", attempt, attempt.attempt_id)
            self._scientific_spend = self._scientific_spend.plus(reserved)
            self._attempts[attempt.attempt_id] = attempt
            self._request_ids[attempt.request_id] = attempt.attempt_id
            self._operation_roots[attempt.operation_id] = root
            self._lineage_tips[attempt.operation_id] = attempt.attempt_id
            return attempt

    def begin_edit(self, slot_identity: str, request: dict, *, at: int) -> Attempt:
        """Consume one declared editing slot before invoking the active producer."""
        require(type(slot_identity) is str and _DIGEST.fullmatch(slot_identity), "EDIT_SLOT")
        with self._lock:
            # record_attempt alone is idempotent. A second dispatch is not.
            require(slot_identity not in self._ids, "EDIT_SLOT_USED")
            require(len(self._observations) < self.limits.max_observations, "OBSERVATION_LIMIT")
            return self.record_attempt(Attempt(
                slot_identity, slot_identity, slot_identity, self.campaign.campaign_id,
                self.campaign.execution, at, request,
            ))

    def claim_confirmation_access(self, observation: Observation) -> bool:
        """Record one pre-read claim and return True only for the first issuance.

        The host persists the resulting checkpoint under the selected campaign
        before opening the original and pins the campaign identity on resume.
        Repeating the same claim is idempotent
        and grants no second read. A failed read still leaves the claim spent.
        """
        require(self._confirmation_subjects is not None, "CAMPAIGN_CONFIRMATION_POLICY")
        require(type(observation) is Observation and observation.kind == "ACCESS"
                and observation.role == "CONFIRMATION", "CAMPAIGN_CONFIRMATION_ACCESS")
        with self._lock:
            exists = observation.observation_id in self._ids
            self.record_observation(observation)
            return not exists

    def record_observation(self, observation: Observation) -> Observation:
        require(type(observation) is Observation, "OBSERVATION_REQUIRED")
        with self._lock:
            existing = self._existing(observation, observation.observation_id)
            if existing is not None:
                return existing
            attempt = self._attempts.get(observation.attempt_id)
            require(attempt is not None, "ATTEMPT_REQUIRED")
            require(observation.attempt_id not in self._terminal, "ATTEMPT_ALREADY_TERMINAL")
            require(observation.observed_at >= attempt.registered_at, "OBSERVATION_CHRONOLOGY")
            if observation.role == "CONFIRMATION":
                require(
                    observation.observed_at > self.campaign.confirmation_cutoff,
                    "PRE_PROTOCOL_CONFIRMATION_ACCESS",
                )
            confirmation_claim = (
                self._confirmation_subjects is not None
                and observation.role == "CONFIRMATION" and observation.kind == "ACCESS"
            )
            if confirmation_claim:
                require(observation.subject_identity in self._confirmation_subjects,
                        "CONFIRMATION_SUBJECT_NOT_ADOPTED")
                require(observation.subject_identity not in self._claimed_confirmation,
                        "CONFIRMATION_SUBJECT_ALREADY_CLAIMED")
            payload = observation.payload
            governed_access = isinstance(payload, Mapping) and payload.get("format") == _WORKFLOW_ACCESS
            if governed_access:
                require(confirmation_claim and attempt.attempt_id not in self._governed_accesses,
                        "CAMPAIGN_WORKFLOW_ACCESS")
            if confirmation_claim and self._confirmation_authorities is not None:
                require(governed_access and isinstance(payload.get("authorization"), Mapping),
                        "CAMPAIGN_CONFIRMATION_AUTHORITY_REQUIRED")
            uses = self._governed_realizations.get(attempt.attempt_id, ())
            producer_effects = self._governed_producer_effects.get(attempt.attempt_id, ())
            source_draws = self._governed_source_sampling.get(attempt.attempt_id, ())
            source_sampling = isinstance(payload, Mapping) and payload.get("format") == _WORKFLOW_SOURCE_SAMPLING
            if source_sampling:
                _check_source_sampling(observation, self._governed_accesses.get(attempt.attempt_id), source_draws)
            producer_effect = isinstance(payload, Mapping) and payload.get("format") == _WORKFLOW_PRODUCER_EFFECT
            if observation.kind == "PRODUCER_CALL" or producer_effect:
                require(producer_effect, "CAMPAIGN_WORKFLOW_PRODUCER_EFFECT")
                _check_governed_producer_effect(
                    observation, self._governed_accesses.get(attempt.attempt_id),
                    producer_effects[-1] if producer_effects else None,
                )
            realization = isinstance(payload, Mapping) and payload.get("format") == _WORKFLOW_REALIZATION
            if realization:
                access = self._governed_accesses.get(attempt.attempt_id)
                require(observation.kind == "RANDOM_DRAW" and observation.role == "CONFIRMATION"
                        and access is not None and access.payload.get("capture_recorded_realizations") is True
                        and observation.observed_at >= access.observed_at
                        and payload.get("access_observation_id") == access.observation_id
                        and payload.get("access_observation_sha256") == access.identity
                        and type(payload.get("call_event")) is int and type(payload.get("return_event")) is int
                        and (uses[-1].payload["return_event"] if uses else -1)
                        < payload["call_event"] < payload["return_event"]
                        and payload.get("fresh_draw_established") is False
                        and all(type(payload.get(key)) is str and _DIGEST.fullmatch(payload[key])
                                for key in ("workflow_identity", "contract_identity"))
                        and type(payload.get("binding")) is str and bool(payload["binding"])
                        and type(payload.get("input_original_sha256")) is str
                        and _DIGEST.fullmatch(payload["input_original_sha256"])
                        and _DIGEST.fullmatch(observation.subject_identity)
                        and observation.inputs == tuple(dict.fromkeys((
                            observation.subject_identity, payload["input_original_sha256"],
                        )))
                        and type(observation.output_identity) is str and _DIGEST.fullmatch(observation.output_identity),
                        "CAMPAIGN_WORKFLOW_REALIZATION")
            if isinstance(payload, Mapping) and payload.get("format") == _WORKFLOW_RESULT:
                access = self._governed_accesses.get(attempt.attempt_id)
                require(observation.kind == "TERMINAL" and observation.role == "CONFIRMATION"
                        and access is not None and observation.observed_at >= access.observed_at
                        and payload.get("access_observation_id") == access.observation_id
                        and payload.get("access_observation_sha256") == access.identity
                        and observation.inputs == (access.subject_identity,)
                        and payload.get("recorded_realization_ids", ()) == tuple(item.observation_id for item in uses)
                        and payload.get("producer_effect_ids", ()) == tuple(item.observation_id for item in producer_effects)
                        and payload.get("source_sampling_ids", ()) == tuple(item.observation_id for item in source_draws)
                        and all(item.payload["workflow_identity"] == payload.get("workflow_identity")
                                and item.observed_at == observation.observed_at
                                for item in (*uses, *producer_effects, *source_draws))
                        and observation.subject_identity == observation.output_identity
                        and _DIGEST.fullmatch(observation.subject_identity),
                        "CAMPAIGN_WORKFLOW_RESULT")
            require(len(self._observations) < self.limits.max_observations, "OBSERVATION_LIMIT")
            extra = observation_plan(observation, attempt, ledger=self)
            self._append("observation", observation, observation.observation_id)
            if extra is not None:
                self._scientific_spend = self._scientific_spend.plus(extra)
            if scientific_contact(payload):
                self._scientific_contacts.setdefault(attempt.attempt_id, []).append(observation)
            self._observations[observation.observation_id] = observation
            if confirmation_claim:
                self._claimed_confirmation.add(observation.subject_identity)
            if governed_access:
                self._governed_accesses[attempt.attempt_id] = observation
            if realization:
                self._governed_realizations.setdefault(attempt.attempt_id, []).append(observation)
            if producer_effect:
                self._governed_producer_effects.setdefault(attempt.attempt_id, []).append(observation)
            if source_sampling:
                self._governed_source_sampling.setdefault(attempt.attempt_id, []).append(observation)
            if observation.kind == "TERMINAL":
                self._terminal[observation.attempt_id] = observation
            return observation

    def _require_reference(self, record_id: str, expected_type: type, cutoff: int, code: str) -> Any:
        record = self._ids.get(record_id)
        require(type(record) is expected_type, code)
        require(self._positions[record_id] <= cutoff, "EVIDENCE_AFTER_CUTOFF")
        return record

    def record_decision(self, decision: Decision) -> Decision:
        require(type(decision) is Decision, "DECISION_REQUIRED")
        with self._lock:
            existing = self._existing(decision, decision.decision_id)
            if existing is not None:
                return existing
            require(decision.campaign_id == self.campaign.campaign_id, "CAMPAIGN_MISMATCH")
            require(decision.decided_at > self.campaign.selection_cutoff, "PRE_POLICY_DECISION")
            require(decision.evidence_cutoff <= len(self._events), "EVIDENCE_CUTOFF_UNKNOWN")
            require(
                bool(decision.observations or decision.decisions or decision.feedback),
                "DECISION_EVIDENCE_REQUIRED",
            )
            if decision.kind == "SELECTION":
                require(
                    decision.policy_identity == self.campaign.selection_policy_identity,
                    "SELECTION_POLICY_MISMATCH",
                )
            for observation_id in decision.observations:
                observation = self._require_reference(
                    observation_id, Observation, decision.evidence_cutoff, "DECISION_OBSERVATION_REQUIRED",
                )
                terminal = self._terminal.get(observation.attempt_id)
                require(
                    terminal is not None and terminal.outcome != "UNRESOLVED",
                    "UNRESOLVED_ATTEMPT_BLOCKS_DECISION",
                )
                require(
                    self._positions[terminal.observation_id] <= decision.evidence_cutoff,
                    "UNRESOLVED_ATTEMPT_AT_CUTOFF",
                )
            for dependency in decision.decisions:
                self._require_reference(dependency, Decision, decision.evidence_cutoff, "DECISION_DEPENDENCY_REQUIRED")
            for feedback_id in decision.feedback:
                self._require_reference(feedback_id, Feedback, decision.evidence_cutoff, "DECISION_FEEDBACK_REQUIRED")
            require(len(self._decisions) < self.limits.max_decisions, "DECISION_LIMIT")
            self._append("decision", decision, decision.decision_id)
            self._decisions[decision.decision_id] = decision
            return decision

    def record_feedback(self, feedback: Feedback) -> Feedback:
        require(type(feedback) is Feedback, "FEEDBACK_REQUIRED")
        with self._lock:
            existing = self._existing(feedback, feedback.feedback_id)
            if existing is not None:
                return existing
            target = self._ids.get(feedback.target_id)
            campaign_budget = budget_annotation(feedback, ledger=self)
            require(target is not None or campaign_budget, "FEEDBACK_TARGET_REQUIRED")
            if campaign_budget:
                target_time = 0
            elif type(target) is Attempt:
                target_time = target.registered_at
            elif type(target) is Observation:
                target_time = target.observed_at
            elif type(target) is Decision:
                target_time = target.decided_at
            else:
                target_time = target.recorded_at
            require(feedback.recorded_at >= target_time, "FEEDBACK_CHRONOLOGY")
            require(len(self._feedback) < self.limits.max_feedback, "FEEDBACK_LIMIT")
            self._append("feedback", feedback, feedback.feedback_id)
            self._feedback[feedback.feedback_id] = feedback
            return feedback

    def get(self, record_id: str) -> Any:
        _text(record_id, "RECORD_IDENTITY")
        with self._lock:
            record = self._ids.get(record_id)
            require(record is not None, "RECORD_NOT_FOUND")
            return record

    def _dependency_closure(self, decision: Decision) -> set[str]:
        return self._record_closure(decision.decision_id)

    def _record_closure(self, record_id) -> set[str]:
        pending = [record_id]
        seen: set[str] = set()
        while pending:
            record_id = pending.pop()
            if record_id in seen:
                continue
            seen.add(record_id)
            record = self._ids[record_id]
            if type(record) is Observation:
                pending.append(record.attempt_id)
                terminal = self._terminal.get(record.attempt_id)
                if (terminal is not None and isinstance(terminal.payload, Mapping)
                        and terminal.payload.get("format") == _WORKFLOW_RESULT):
                    pending.extend((terminal.observation_id, terminal.payload["access_observation_id"]))
                    pending.extend(terminal.payload.get("recorded_realization_ids", ()))
                    pending.extend(terminal.payload.get("producer_effect_ids", ()))
                    pending.extend(terminal.payload.get("source_sampling_ids", ()))
            elif type(record) is Attempt and scientific_request(record.request):
                pending.extend(record.request["evidence"])
                if record.request["parent"] is not None:
                    pending.append(record.request["parent"])
                terminal = self._terminal.get(record.attempt_id)
                if terminal is not None and scientific_terminal(terminal.payload):
                    pending.append(terminal.observation_id)
                    pending.extend(terminal.payload["contacts"])
            elif type(record) is Decision:
                pending.extend(record.observations)
                pending.extend(record.decisions)
                pending.extend(record.feedback)
            elif type(record) is Feedback and record.target_id in self._ids:
                pending.append(record.target_id)
        return seen

    def question_exposure(self) -> tuple[str, frozenset[str]]:
        """Snapshot prior contact, including failed attempts and since-retracted observations."""
        with self._lock:
            # The ledger cannot certify that no out-of-band access occurred.
            seen = set(self._claimed_confirmation)
            for item in self._observations.values():
                seen.add(item.subject_identity)
                if scientific_contact(item.payload):
                    seen.update((*item.inputs, *item.payload["ancestors"]))
                if item.output_identity is not None:
                    seen.add(item.output_identity)
            return raw_digest(self.checkpoint()), frozenset(seen)

    def reanalysis_pins(self, decision_id: str, current_execution: ExecutionIdentity) -> dict[str, str]:
        """Bind a released calculation to current support without reading a sealed record.

        This pins only host-recorded contact and dependency state. The caller
        still binds independent audience, authority, risk and isolation policy.
        """
        with self._lock:
            report = self.revalidate(decision_id, current_execution)
            require(report["status"] == "CURRENT", "REUSE_STALE_DECISION")
            decision = self._decisions[decision_id]
            closure = self._dependency_closure(decision)
            subjects = set(self._claimed_confirmation)
            for obs in self._observations.values():
                subjects.add(obs.subject_identity)
                if scientific_contact(obs.payload):
                    subjects.update((*obs.inputs, *obs.payload["ancestors"]))
                if obs.output_identity is not None:
                    subjects.add(obs.output_identity)
            return {
                "support": raw_digest(canonical({
                    "campaign": self.campaign.identity, "decision": decision_id,
                    "closure": {k: self._ids[k].identity for k in sorted(closure)}}, RECORD_LIMITS)),
                "exposure": raw_digest(canonical({
                    "campaign": self.campaign.identity, "contact": sorted(subjects),
                    "claimed": sorted(self._claimed_confirmation),
                    "attempts": sorted(item.identity for item in self._attempts.values()),
                    "observations": sorted(item.identity for item in self._observations.values())}, RECORD_LIMITS)),
            }

    def revalidate(self, decision_id: str, current_execution: ExecutionIdentity) -> dict[str, Any]:
        """Freshly assess applicability, preserving the attributed old verdict."""
        _text(decision_id, "DECISION_IDENTITY")
        require(type(current_execution) is ExecutionIdentity, "EXECUTION_IDENTITY")
        with self._lock:
            decision = self._decisions.get(decision_id)
            require(decision is not None, "DECISION_NOT_FOUND")
            reasons = []
            expected = self.campaign.execution
            for field, code in (
                ("source", "STALE_SOURCE"), ("module", "STALE_MODULE"),
                ("runtime", "STALE_RUNTIME"), ("data", "STALE_DATA"),
            ):
                if getattr(current_execution, field) != getattr(expected, field):
                    reasons.append(code)
            closure = self._dependency_closure(decision)
            incorporated = set(decision.feedback)
            for feedback in self._feedback.values():
                if feedback.kind == "ANNOTATION" or feedback.target_id not in closure:
                    continue
                position = self._positions[feedback.feedback_id]
                if position > decision.evidence_cutoff:
                    reasons.append("LATE_" + feedback.kind)
                elif feedback.feedback_id not in incorporated:
                    reasons.append("UNINCORPORATED_" + feedback.kind)
            reasons = sorted(set(reasons))
            return {
                "format": "scicert-language-v1-decision-revalidation/1",
                "decision_id": decision_id, "recorded_verdict": decision.verdict,
                "decision_kind": decision.kind, "evidence_cutoff": decision.evidence_cutoff,
                "status": "STALE" if reasons else "CURRENT", "reasons": reasons,
                "current_execution": current_execution.to_dict(),
                "scope": "host-ledger-dependency-applicability-only",
                "scientific_validity_established": False,
                "qualification_granted": False, "training_eligibility_granted": False,
                "reward_eligibility_granted": False, "measured_improvement_established": False,
                "promotion_authorized": False, "history_rewritten": False,
            }

    def summary(self) -> dict[str, Any]:
        with self._lock:
            outcomes: dict[str, int] = {}
            for terminal in self._terminal.values():
                outcomes[terminal.outcome] = outcomes.get(terminal.outcome, 0) + 1
            unresolved = sum(
                attempt.attempt_id not in self._terminal
                or self._terminal[attempt.attempt_id].outcome == "UNRESOLVED"
                for attempt in self._attempts.values()
            )
            return {
                "format": "scicert-language-v1-campaign-summary/1",
                "campaign_id": self.campaign.campaign_id,
                "recorded_attempts": len(self._attempts),
                "terminal_attempts": len(self._terminal),
                "pending_attempts": len(self._attempts) - len(self._terminal),
                "unresolved_attempts": unresolved,
                "retry_attempts": sum(item.retry_of is not None for item in self._attempts.values()),
                "observations": len(self._observations), "decisions": len(self._decisions),
                "feedback": len(self._feedback), "outcomes": outcomes,
                "events": len(self._events), "head": self.head,
                "exactly_once_scope": SCOPE, "global_completeness_established": False,
                "external_chronology_established": False, "scientific_validity_established": False,
                "qualification_status": "NOT_QUALIFIED", "training_eligibility_granted": False,
                "reward_eligibility_granted": False, "measured_improvement_established": False,
                "promotion_authorized": False,
            }

    def checkpoint(self) -> bytes:
        """Return a canonical full-log checkpoint; no wall-clock data is added."""
        with self._lock:
            body = {
                "format": CHECKPOINT_FORMAT, "campaign": self.campaign.to_dict(),
                "limits": self.limits.to_dict(), "events": self._events, "head": self.head,
            }
            raw = canonical(body, CHECKPOINT_LIMITS)
            require(len(raw) <= self.limits.max_checkpoint_bytes, "CHECKPOINT_BYTE_LIMIT")
            return raw

    @classmethod
    def resume(
        cls, checkpoint: bytes, *, expected_head: str | None,
        limits: CampaignLimits | None = None, expected_campaign: str | None = None,
    ) -> CampaignLedger:
        """Replay every record and check any separately pinned campaign policy."""
        require(type(checkpoint) is bytes, "BYTE_INPUT_REQUIRED")
        require(len(checkpoint) <= MAX_CHECKPOINT_BYTES, "CHECKPOINT_BYTE_LIMIT")
        expected_head = _optional_head(expected_head)
        document = decode(checkpoint, CHECKPOINT_LIMITS)
        _fields(document, {"format", "campaign", "limits", "events", "head"}, "CHECKPOINT_FIELDS")
        require(document["format"] == CHECKPOINT_FORMAT, "CHECKPOINT_FORMAT")
        _optional_head(document["head"])
        stored_limits = CampaignLimits.from_dict(document["limits"])
        require(limits is None or limits == stored_limits, "CHECKPOINT_LIMITS_MISMATCH")
        events = document["events"]
        require(type(events) is list and len(events) <= stored_limits.max_events, "CHECKPOINT_EVENT_LIMIT")
        if events:
            require(expected_head is not None, "EXPECTED_CHECKPOINT_HEAD_REQUIRED")
        require(document["head"] == expected_head, "CHECKPOINT_HEAD_MISMATCH")
        campaign = Campaign.from_dict(document["campaign"])
        if expected_campaign is not None:
            require(campaign.identity == expected_campaign, "CHECKPOINT_CAMPAIGN_MISMATCH")
        ledger = cls(campaign, limits=stored_limits)
        parsers = {
            "attempt": Attempt.from_dict, "observation": Observation.from_dict,
            "decision": Decision.from_dict, "feedback": Feedback.from_dict,
        }
        for expected_sequence, event in enumerate(events, 1):
            _fields(event, {
                "sequence", "previous", "kind", "record", "record_identity", "event_identity",
            }, "CHECKPOINT_EVENT_FIELDS")
            require(event["sequence"] == expected_sequence, "CHECKPOINT_SEQUENCE")
            require(event["previous"] == ledger.head, "CHECKPOINT_CHAIN_CORRUPTION")
            require(event["kind"] in parsers, "CHECKPOINT_RECORD_KIND")
            require(type(event["event_identity"]) is str and _DIGEST.fullmatch(event["event_identity"]) is not None,
                    "CHECKPOINT_EVENT_IDENTITY")
            record = parsers[event["kind"]](event["record"])
            require(event["record_identity"] == record.identity, "CHECKPOINT_RECORD_IDENTITY")
            body = {key: event[key] for key in ("sequence", "previous", "kind", "record", "record_identity")}
            require(event["event_identity"] == raw_digest(canonical(body, RECORD_LIMITS)),
                    "CHECKPOINT_EVENT_IDENTITY")
            if event["kind"] == "attempt":
                ledger.record_attempt(record)
            elif event["kind"] == "observation":
                ledger.record_observation(record)
            elif event["kind"] == "decision":
                ledger.record_decision(record)
            else:
                ledger.record_feedback(record)
            require(ledger._events[-1] == event, "CHECKPOINT_REPLAY_MISMATCH")
        require(ledger.head == expected_head, "CHECKPOINT_HEAD_MISMATCH")
        return ledger


class CampaignCheckpointStore(Database):
    """Host-owned durable backing for the ordinary append-only campaign ledger."""

    def __init__(self, path, *, campaign_identity: str) -> None:
        super().__init__(path)
        require(type(campaign_identity) is str and _DIGEST.fullmatch(campaign_identity),
                "CHECKPOINT_CAMPAIGN_MISMATCH")
        self.campaign_identity = campaign_identity

    def _registration(self, ledger, expected_head):
        require(not ledger._governed_accesses, "CAMPAIGN_WORKFLOW_ORIGINALS_REQUIRED")
        require(not any(scientific_request(item.request) for item in ledger._attempts.values()),
                "SCIENTIFIC_LINEAGE_ORIGINALS_REQUIRED")

    def register(self, checkpoint: bytes, *, expected_head: str | None) -> None:
        """Adopt the initial checkpoint, without replacing an advanced checkpoint."""
        ledger = CampaignLedger.resume(checkpoint, expected_head=expected_head,
                                       expected_campaign=self.campaign_identity)
        self._registration(ledger, expected_head)
        selection = (self.campaign_identity, expected_head, checkpoint)
        with self.transaction() as con:
            con.execute("CREATE TABLE IF NOT EXISTS language_confirmation_checkpoint ("
                        "singleton INTEGER PRIMARY KEY CHECK(singleton=1), "
                        "campaign TEXT NOT NULL, head TEXT, checkpoint BLOB NOT NULL)")
            con.execute("INSERT OR IGNORE INTO language_confirmation_checkpoint VALUES (1,?,?,?)", selection)
            require(self._selection(con) == (expected_head, checkpoint), "CHECKPOINT_HEAD_MISMATCH")

    def _selection(self, con) -> tuple[str | None, bytes]:
        require(con.execute("SELECT 1 FROM sqlite_master WHERE type='table' "
                            "AND name='language_confirmation_checkpoint'").fetchone() is not None,
                "CAMPAIGN_CONFIRMATION_CHECKPOINT_REQUIRED")
        row = con.execute("SELECT campaign,head,checkpoint FROM language_confirmation_checkpoint "
                          "WHERE singleton=1").fetchone()
        require(row is not None, "CAMPAIGN_CONFIRMATION_CHECKPOINT_REQUIRED")
        campaign, head, checkpoint = row
        require(campaign == self.campaign_identity, "CHECKPOINT_CAMPAIGN_MISMATCH")
        return head, checkpoint

    def snapshot(self, *, expected_head: str | None = None) -> tuple[str | None, bytes]:
        """Recover the committed head and checkpoint after a completed or failed read."""
        with self.read_transaction() as con:
            head, checkpoint = self._selection(con)
        require(expected_head is None or head == expected_head, "CHECKPOINT_HEAD_MISMATCH")
        CampaignLedger.resume(checkpoint, expected_head=head, expected_campaign=self.campaign_identity)
        return head, checkpoint

    def advance(self, checkpoint: bytes, *, expected_head: str | None, next_head: str, originals=()) -> None:
        """Append ordinary campaign effects to the selected committed prefix."""
        with self.transaction() as con:
            head, current = self._selection(con)
            require(head == expected_head, "CHECKPOINT_HEAD_MISMATCH")
            ledger = CampaignLedger.resume(current, expected_head=head, expected_campaign=self.campaign_identity)
            advanced = CampaignLedger.resume(checkpoint, expected_head=next_head, limits=ledger.limits,
                                             expected_campaign=self.campaign_identity)
            prefix = ledger.summary()["events"]
            events = decode(checkpoint, CHECKPOINT_LIMITS)["events"]
            require(len(events) > prefix and (prefix == 0 or events[prefix - 1]["event_identity"] == head),
                    "CAMPAIGN_CHECKPOINT_PREFIX")
            needed = set()
            for event in events[prefix:]:
                record = event["record"]
                if event["kind"] == "attempt" and scientific_request(record["request"]):
                    needed.update(record["request"]["retained_sha256"])
                if event["kind"] == "observation" and scientific_terminal(record["payload"]):
                    needed.update(record["payload"]["retained_sha256"])
                if event["kind"] != "observation":
                    continue
                require(record["kind"] != "ACCESS" or record["role"] != "CONFIRMATION",
                        "CAMPAIGN_CONFIRMATION_REQUIRES_READ_GUARD")
                require(record["kind"] != "TERMINAL" or record["attempt_id"] not in ledger._governed_accesses,
                        "CAMPAIGN_WORKFLOW_REQUIRES_ORIGINAL_RESULT")
                payload = record["payload"]
                require(type(payload) is not dict or payload.get("format") not in {
                    _WORKFLOW_REALIZATION, _WORKFLOW_PRODUCER_EFFECT, _WORKFLOW_SOURCE_SAMPLING,
                },
                        "CAMPAIGN_WORKFLOW_REQUIRES_ORIGINAL_RESULT")
            require(type(originals) is tuple and len(originals) <= MAX_EVIDENCE
                    and all(type(raw) is bytes and len(raw) <= Limits().bytes for raw in originals),
                    "SCIENTIFIC_LINEAGE_ORIGINALS")
            supplied = {raw_digest(raw): raw for raw in originals}
            require(supplied.keys() <= needed, "SCIENTIFIC_LINEAGE_ORIGINALS")
            if needed:
                con.execute("CREATE TABLE IF NOT EXISTS language_campaign_lineage_original ("
                            "pin TEXT PRIMARY KEY, original BLOB NOT NULL)")
                con.executemany("INSERT OR IGNORE INTO language_campaign_lineage_original VALUES (?,?)", supplied.items())
                for pin in needed:
                    found = con.execute("SELECT original FROM language_campaign_lineage_original WHERE pin=?",
                                        (pin,)).fetchone()
                    require(found is not None and raw_digest(found[0]) == pin, "SCIENTIFIC_LINEAGE_ORIGINALS")
            con.execute("UPDATE language_confirmation_checkpoint SET head=?,checkpoint=? WHERE singleton=1",
                        (next_head, advanced.checkpoint()))

    def lineage_original(self, pin, *, expected_head):
        """Resolve an exact retained science artifact, never a custody locator."""
        require(type(pin) is str and _DIGEST.fullmatch(pin) and expected_head is not None,
                "SCIENTIFIC_LINEAGE_ORIGINALS")
        with self.read_transaction() as con:
            head, checkpoint = self._selection(con)
            require(head == expected_head, "CHECKPOINT_HEAD_MISMATCH")
            CampaignLedger.resume(checkpoint, expected_head=head, expected_campaign=self.campaign_identity)
            require(con.execute("SELECT 1 FROM sqlite_master WHERE type='table' "
                                "AND name='language_campaign_lineage_original'").fetchone() is not None,
                    "SCIENTIFIC_LINEAGE_ORIGINALS")
            raw = con.execute("SELECT original FROM language_campaign_lineage_original WHERE pin=?", (pin,)).fetchone()
            require(raw is not None and raw_digest(raw[0]) == pin, "SCIENTIFIC_LINEAGE_ORIGINALS")
            return raw[0]


class CampaignConfirmationStore(CampaignCheckpointStore):
    """A campaign checkpoint with its previously adopted one-use confirmed reader."""

    def _registration(self, ledger, expected_head):
        require(expected_head is not None, "EXPECTED_CHECKPOINT_HEAD_REQUIRED")
        require(ledger._confirmation_subjects is not None, "CAMPAIGN_CONFIRMATION_POLICY")
        super()._registration(ledger, expected_head)

    def open_original(self, observation: Observation, *, expected_head: str, execution: ExecutionIdentity,
                      read_original, public_original_ids=(), observation_clock=None,
                      capture_workflow=False, authority=None, selection_sha256=None, source_original_ids=(),
                      capture_recorded_realizations=False, sampling_request_pins=None) -> tuple[bytes, dict]:
        """Commit the access claim before invoking the host's original reader."""
        from .campaign_source_sampling import IDENTITY_ROLE, MAX_BINDINGS, valid_binding
        from .confirmation_authority import ConfirmationAuthority

        require(expected_head is not None, "EXPECTED_CHECKPOINT_HEAD_REQUIRED")
        require(callable(read_original), "CAMPAIGN_CONFIRMATION_READER")
        require(type(capture_workflow) is bool and type(capture_recorded_realizations) is bool
                and (capture_workflow or not capture_recorded_realizations), "CAMPAIGN_WORKFLOW_ACCESS")
        with self.transaction() as con:
            head, checkpoint = self._selection(con)
            require(head == expected_head, "CHECKPOINT_HEAD_MISMATCH")
            ledger = CampaignLedger.resume(checkpoint, expected_head=head, expected_campaign=self.campaign_identity)
            require(type(execution) is ExecutionIdentity and ledger.campaign.execution == execution,
                    "STALE_EXECUTION_IDENTITY")
            require(ledger._confirmation_subjects is not None, "CAMPAIGN_CONFIRMATION_POLICY")
            require(ledger._confirmation_subjects.isdisjoint(public_original_ids),
                    "CAMPAIGN_CONFIRMATION_SUPPLIED_AS_PUBLIC")
            authorities = ledger._confirmation_authorities
            require((authority is None) == (authorities is None), "CAMPAIGN_CONFIRMATION_AUTHORITY_REQUIRED")
            selected_sampling = dict(execution.data).get(IDENTITY_ROLE)
            require((sampling_request_pins is None) == (selected_sampling is None), "CAMPAIGN_SOURCE_SAMPLING")
            sampling_originals = ()
            if sampling_request_pins is not None:
                require(authorities is not None and type(sampling_request_pins) is dict
                        and 0 < len(sampling_request_pins) <= MAX_BINDINGS
                        and all(valid_binding(name) and type(pin) is str and _DIGEST.fullmatch(pin)
                                and pin not in ledger._confirmation_subjects for name, pin in sampling_request_pins.items())
                        and raw_digest(canonical(sampling_request_pins)) == selected_sampling,
                        "CAMPAIGN_SOURCE_SAMPLING")
                sampling_originals = tuple(sampling_request_pins.values())
            authorization = {}
            if authorities is not None:
                require(type(authority) is ConfirmationAuthority and capture_workflow and callable(observation_clock),
                        "CAMPAIGN_CONFIRMATION_AUTHORITY_REQUIRED")
                attempt = ledger.get(observation.attempt_id)
                require(type(attempt) is Attempt and observation.kind == "ACCESS" and observation.role == "CONFIRMATION"
                        and observation.subject_identity in ledger._confirmation_subjects, "CAMPAIGN_WORKFLOW_ACCESS")
            if authorities is not None:
                observed_at, authorization["authorization"] = authority.authorize(
                    selection=selection_sha256, campaign=self.campaign_identity, head=head,
                    attempt=attempt.identity, observation=observation.identity, authorities=authorities,
                    clock=observation_clock, restricted={
                        execution.source, execution.module, execution.runtime, ledger.campaign.protocol_identity,
                        ledger.campaign.selection_policy_identity, *(identity for _, identity in execution.data),
                        *ledger._confirmation_subjects, *public_original_ids, *source_original_ids, *sampling_originals,
                    },
                )
                observation = Observation.from_dict({**observation.to_dict(), "observed_at": observed_at})
            elif observation_clock is not None:
                require(callable(observation_clock), "CAMPAIGN_CONFIRMATION_CLOCK")
                observation = Observation.from_dict({**observation.to_dict(), "observed_at": observation_clock()})
            if capture_workflow:
                if capture_recorded_realizations:
                    authorization["capture_recorded_realizations"] = True
                if authorities is not None:
                    authorization["capture_producer_effects"] = True
                if sampling_request_pins is not None:
                    authorization["sampling_request_pins"] = sampling_request_pins
                original_observation = observation.to_dict()
                observation = Observation.from_dict({
                    **original_observation, "payload": {
                        "format": _WORKFLOW_ACCESS, "host_payload": original_observation["payload"], **authorization,
                    },
                })
            else:
                require(not isinstance(observation.payload, Mapping)
                        or observation.payload.get("format") != _WORKFLOW_ACCESS, "CAMPAIGN_WORKFLOW_ACCESS")
            require(ledger.claim_confirmation_access(observation), "CONFIRMATION_SUBJECT_ALREADY_CLAIMED")
            checkpoint = ledger.checkpoint()
            con.execute("UPDATE language_confirmation_checkpoint SET head=?,checkpoint=? WHERE singleton=1",
                        (ledger.head, checkpoint))

        original = read_original(observation.subject_identity)
        require(type(original) is bytes and 0 < len(original) <= Limits().bytes
                and raw_digest(original) == observation.subject_identity, "CAMPAIGN_CONFIRMATION_ORIGINAL")
        return original, {
            "format": "scicert-language-confirmation-access/1",
            "campaign": self.campaign_identity,
            "previous_head": head,
            "checkpoint_head": ledger.head,
            "checkpoint_sha256": raw_digest(checkpoint),
            "attempt": ledger.get(observation.attempt_id).identity,
            "observation": observation.identity,
            "original_sha256": observation.subject_identity,
        }


    def capture_workflow_result(self, report, *, observation_id: str, clock, producer_host=None,
                                sampling_requests=None) -> dict:
        """Publish one source result and its terminal observation atomically."""
        from . import compiler
        from .api import inspect_workflow
        from .campaign_source_sampling import retained_draws
        from .producer_host import ProducerHost

        require(callable(clock), "CAMPAIGN_WORKFLOW_RESULT")
        inspect_workflow(report)
        raw = compiler.canonical(report)
        receipt_pin = raw_digest(raw)
        required = {"format", "campaign", "previous_head", "checkpoint_head", "checkpoint_sha256",
                    "attempt", "observation", "original_sha256"}
        access_evidence = _fields(report["request"]["producer_host"].get("confirmation_access"), required,
                                  "CAMPAIGN_WORKFLOW_ACCESS")
        require(access_evidence["format"] == "scicert-language-confirmation-access/1"
                and access_evidence["campaign"] == self.campaign_identity, "CAMPAIGN_WORKFLOW_ACCESS")
        with self.transaction() as con:
            head, checkpoint = self._selection(con)
            ledger = CampaignLedger.resume(checkpoint, expected_head=head, expected_campaign=self.campaign_identity)
            access = ledger.get(observation_id)
            require(type(access) is Observation and ledger._governed_accesses.get(access.attempt_id) is access
                    and access.identity == access_evidence["observation"]
                    and access.subject_identity == access_evidence["original_sha256"],
                    "CAMPAIGN_WORKFLOW_ACCESS")
            attempt = ledger.get(access.attempt_id)
            require(attempt.identity == access_evidence["attempt"]
                    and report["source"]["sha256"] == attempt.execution.source
                    and report["request"]["producer_host"]["manifest_sha256"]
                    == dict(attempt.execution.data).get("producer_registry"),
                    "CAMPAIGN_WORKFLOW_EXECUTION")
            compiled_lock = report["compiler"]["module_lock_sha256"]
            require(compiled_lock is None or compiled_lock == attempt.execution.module, "CAMPAIGN_WORKFLOW_EXECUTION")
            position = ledger._positions[observation_id]
            issued = ledger._events[position - 1]
            prefix = decode(checkpoint, CHECKPOINT_LIMITS)
            prefix["events"] = prefix["events"][:position]
            prefix["head"] = issued["event_identity"]
            require((issued["previous"], issued["event_identity"], raw_digest(canonical(prefix, CHECKPOINT_LIMITS)))
                    == (access_evidence["previous_head"], access_evidence["checkpoint_head"],
                        access_evidence["checkpoint_sha256"]), "CAMPAIGN_WORKFLOW_ACCESS")
            execution = report["evidence"]["execution"]
            calls = report["layers"]["execute"].get("producer_calls", ())
            recorded_at = clock()
            realization_ids, producer_effect_ids, source_sampling_ids = [], [], []
            track_realizations = access.payload.get("capture_recorded_realizations") is True
            track_producers = access.payload.get("capture_producer_effects") is True
            trace = () if execution is None else execution["trace"]
            if track_realizations or track_producers:
                require(type(producer_host) is ProducerHost and producer_host.evidence() == report["request"]["producer_host"],
                        "CAMPAIGN_WORKFLOW_PRODUCER_HOST")
            if track_producers:
                if execution is not None:
                    require(execution["source_sha256"] == attempt.execution.source
                            and execution["identity"] == compiler.digest({
                                key: value for key, value in execution.items() if key != "identity"
                            }), "CAMPAIGN_WORKFLOW_PRODUCER_EFFECT")
                effects = producer_host.governed_producer_effects(
                    trace, calls, outcome=None if execution is None else execution["outcome"],
                    maximum_trace_events=None if execution is None else execution["limits"]["max_trace_events"],
                )
                for effect in effects:
                    arguments = effect["arguments_sha256"]
                    original = effect["input_original_sha256"]
                    call_event = effect["call_event"]
                    observed_call = Observation(
                        f"workflow-producer:{access.identity}:{call_event}", attempt.attempt_id,
                        kind="PRODUCER_CALL", role="CONFIRMATION", subject_identity=arguments, observed_at=recorded_at,
                        inputs=(arguments,) if original is None else tuple(dict.fromkeys((arguments, original))),
                        output_identity=effect["output_original_sha256"] or effect["returned_value_sha256"],
                        payload={"format": _WORKFLOW_PRODUCER_EFFECT, "access_observation_id": observation_id,
                                 "access_observation_sha256": access.identity, "workflow_identity": report["identity"],
                                 **effect},
                    )
                    ledger.record_observation(observed_call)
                    producer_effect_ids.append(observed_call.observation_id)
            if track_realizations:
                for use in producer_host.recorded_realization_uses(trace, calls):
                    returned = use["return_event"]
                    evidence = use["witness"]
                    state = use["state_sha256"]
                    effect = Observation(
                        f"workflow-realization:{access.identity}:{returned}", attempt.attempt_id,
                        kind="RANDOM_DRAW", role="CONFIRMATION", subject_identity=state, observed_at=recorded_at,
                        inputs=tuple(dict.fromkeys((state, evidence["input_original"]))),
                        output_identity=evidence["output_original"],
                        payload={"format": _WORKFLOW_REALIZATION, "access_observation_id": observation_id,
                                 "access_observation_sha256": access.identity, "workflow_identity": report["identity"],
                                 "input_original_sha256": evidence["input_original"],
                                 "call_event": use["call_event"], "return_event": returned, "binding": use["binding"],
                                 "contract_identity": use["contract_identity"], "fresh_draw_established": False},
                    )
                    ledger.record_observation(effect)
                    realization_ids.append(effect.observation_id)
            sampling_pins = access.payload.get("sampling_request_pins")
            require(bool(sampling_requests) == (sampling_pins is not None), "CAMPAIGN_SOURCE_SAMPLING")
            sampled = ()
            if sampling_pins is not None:
                sampled = retained_draws(report, sampling_requests, attempt.execution, dict(sampling_pins))
                for item in sampled:
                    request = item["request_sha256"]
                    recorded = Observation(
                        f"workflow-sampling:{access.identity}:{item['binding']}", attempt.attempt_id,
                        kind="RANDOM_DRAW", role="CONFIRMATION", subject_identity=request, observed_at=recorded_at,
                        inputs=tuple(dict.fromkeys((request, item["law_sha256"], item["stream_sha256"]))),
                        output_identity=item["result_sha256"],
                        payload={"format": _WORKFLOW_SOURCE_SAMPLING, "access_observation_id": observation_id,
                                 "access_observation_sha256": access.identity, "workflow_identity": report["identity"],
                                 **item},
                    )
                    ledger.record_observation(recorded)
                    source_sampling_ids.append(recorded.observation_id)
            used = any(call["witness"].get("output_original") == access.subject_identity for call in calls)
            outcome = "FAILED"
            if (execution is not None and execution["outcome"] == "RESOURCE_LIMIT"
                    or any(item["status"] == "PARTIAL" for item in sampled)):
                outcome = "RESOURCE_LIMIT"
            elif report["status"] == "UNSUPPORTED":
                outcome = "UNSUPPORTED"
            elif (used and (sampling_pins is None or sampled) and report["status"] == "COMPLETED" and execution is not None
                  and execution["outcome"] == "SUCCESS" and report["layers"]["replay"]["status"] == "REPLAYED"):
                outcome = "SUCCESS"
            terminal = Observation(
                "workflow-terminal:" + access.identity, attempt.attempt_id, kind="TERMINAL", role="CONFIRMATION",
                subject_identity=receipt_pin, output_identity=receipt_pin, inputs=(access.subject_identity,),
                observed_at=recorded_at, outcome=outcome, payload={
                    "format": _WORKFLOW_RESULT,
                    "access_observation_id": observation_id, "access_observation_sha256": access.identity,
                    "workflow_identity": report["identity"], "execution_identity": execution and execution["identity"],
                    "original_used": used,
                    **({"recorded_realization_ids": realization_ids} if realization_ids else {}),
                    **({"producer_effect_ids": producer_effect_ids} if producer_effect_ids else {}),
                    **({"source_sampling_ids": source_sampling_ids} if source_sampling_ids else {}),
                },
            )
            ledger.record_observation(terminal)
            retained = ledger.checkpoint()
            con.execute("CREATE TABLE IF NOT EXISTS language_confirmation_workflow_receipt ("
                        "sha256 TEXT PRIMARY KEY, terminal_id TEXT NOT NULL UNIQUE, original BLOB NOT NULL)")
            con.execute("INSERT INTO language_confirmation_workflow_receipt VALUES (?,?,?)",
                        (receipt_pin, terminal.observation_id, raw))
            con.execute("UPDATE language_confirmation_checkpoint SET head=?,checkpoint=? WHERE singleton=1",
                        (ledger.head, retained))
        return {"workflow_receipt_sha256": receipt_pin, "terminal_observation_id": terminal.observation_id,
                "terminal_observation_sha256": terminal.identity, "terminal_outcome": outcome,
                "checkpoint_head": ledger.head, "checkpoint_sha256": raw_digest(retained),
                **({"recorded_realization_ids": realization_ids} if realization_ids else {}),
                **({"producer_effect_ids": producer_effect_ids} if producer_effect_ids else {}),
                **({"source_sampling_ids": source_sampling_ids} if source_sampling_ids else {}),
                "scope": SCOPE, "scientific_validity_established": False, "reward_eligibility_granted": False,
                "measured_improvement_established": False, "promotion_authorized": False}

    def original_workflow_receipt(self, pin: str, *, expected_head: str) -> bytes:
        """Reopen one exact retained workflow under the separately selected live checkpoint."""
        require(type(pin) is str and _DIGEST.fullmatch(pin)
                and expected_head is not None, "CAMPAIGN_WORKFLOW_ORIGINAL")
        with self.read_transaction() as con:
            head, checkpoint = self._selection(con)
            require(head == expected_head, "CHECKPOINT_HEAD_MISMATCH")
            ledger = CampaignLedger.resume(checkpoint, expected_head=head, expected_campaign=self.campaign_identity)
            require(con.execute("SELECT 1 FROM sqlite_master WHERE type='table' "
                                "AND name='language_confirmation_workflow_receipt'").fetchone() is not None,
                    "CAMPAIGN_WORKFLOW_ORIGINAL")
            row = con.execute("SELECT terminal_id,original FROM language_confirmation_workflow_receipt "
                              "WHERE sha256=?", (pin,)).fetchone()
            require(row is not None, "CAMPAIGN_WORKFLOW_ORIGINAL")
            terminal, raw = ledger.get(row[0]), row[1]
            require(type(terminal) is Observation and terminal.kind == "TERMINAL"
                    and terminal.subject_identity == pin and isinstance(terminal.payload, Mapping)
                    and terminal.payload.get("format") == _WORKFLOW_RESULT
                    and type(raw) is bytes and raw_digest(raw) == pin, "CAMPAIGN_WORKFLOW_ORIGINAL")
        return raw


__all__ = [
    "AUTHORIZED_CONFIRMATION", "Attempt", "Campaign", "CampaignCheckpointStore", "CampaignConfirmationStore", "CampaignLedger", "CampaignLimits", "CHECKPOINT_FORMAT",
    "Decision", "ExecutionIdentity", "Feedback", "Observation", "SCOPE", "SINGLE_USE_CONFIRMATION",
]
