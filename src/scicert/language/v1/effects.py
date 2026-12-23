"""Bounded, source-bound host effect journals for the experimental 1.0 runtime.

Capabilities are explicit permissions plus host implementations; an effect name on
its own authorizes nothing.  Every admitted invocation is represented by an
immutable attempt event, including denied and failed invocations.  Receipts bind
those events to source bytes, an exact module identity, a runtime identity and the
admitted capability identities.  Replay independently executes the supplied
program and compares the complete canonical receipt.

This is host execution evidence only.  It does not establish stochastic
independence or laws, native/verified semantics, scientific qualification, or a
sandbox around external side effects.  Replaying a program can repeat its host
side effects and must therefore be an explicit caller decision.
"""
from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping
from dataclasses import asdict, dataclass, replace
from hashlib import sha256
import re
from types import MappingProxyType
from typing import Any

from .ast import LanguageError, Span, export
from .compiler import MAX_WIRE_BYTES, canonical, decode_json, digest, implementation_identity


EFFECTS = ("read", "write", "random", "solver", "service", "interact")
RECEIPT_FORMAT = "scicert-effect-journal/1"
EVIDENCE_SCOPE = "host-execution-evidence/1"
MAX_SOURCE_BYTES = MAX_WIRE_BYTES
MAX_IDENTITY_BYTES = 4096
MAX_VALUE_DEPTH = 64
MAX_VALUE_NODES = 4096
CEILINGS = {
    "max_events": 100_000,
    "max_attempts": 100_000,
    "max_text_bytes": 1_000_000,
    "max_value_bytes": 1_000_000,
    "max_receipt_bytes": MAX_WIRE_BYTES,
}
_OPERATION = re.compile(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*")


def _text(value: Any, field: str, limit: int, *, empty: bool = False) -> str:
    if type(value) is not str or (not empty and not value):
        raise LanguageError("EFFECT_TEXT", f"{field} must be {'possibly empty ' if empty else 'nonempty '}text")
    try:
        size = len(value.encode("utf-8"))
    except UnicodeError as error:
        raise LanguageError("EFFECT_TEXT", f"{field} must contain Unicode scalars") from error
    if size > limit:
        raise LanguageError("EFFECT_TEXT_RESOURCE_LIMIT", f"{field} exceeds its UTF-8 byte budget")
    return value


def _identity(value: Any, field: str) -> str:
    return _text(value, field, MAX_IDENTITY_BYTES)


def _operation(value: Any, field: str = "operation") -> str:
    _text(value, field, 1024)
    if not _OPERATION.fullmatch(value):
        raise LanguageError("EFFECT_OPERATION", f"{field} must be a bounded qualified identifier")
    return value


def _effect(value: Any) -> str:
    if type(value) is not str or value not in EFFECTS:
        raise LanguageError("EFFECT_KIND", f"effect must be one of {', '.join(EFFECTS)}")
    return value


def _source_span(value: Any) -> Span:
    if not isinstance(value, Span):
        raise LanguageError("EFFECT_SOURCE", "effect source location must be a Span")
    if (any(type(getattr(value, name)) is not int for name in ("start", "end", "line", "column"))
            or value.start < 0 or value.end < value.start or value.line < 1 or value.column < 1):
        raise LanguageError("EFFECT_SOURCE", "effect source location is malformed")
    return value


def _json_copy(
    value: Any,
    byte_limit: int,
    *,
    text_limit: int | None,
    max_depth: int = MAX_VALUE_DEPTH,
    max_nodes: int = MAX_VALUE_NODES,
) -> Any:
    """Copy exact JSON-like data, also admitting immutable mappings and tuples."""
    visited = 0

    def copy(item: Any, depth: int) -> Any:
        nonlocal visited
        visited += 1
        if visited > max_nodes or depth > max_depth:
            raise LanguageError("EFFECT_VALUE_RESOURCE_LIMIT", "effect value exceeds its node or depth budget")
        if item is None or type(item) is bool:
            return item
        if type(item) is int:
            return item
        if type(item) is str:
            if text_limit is not None:
                _text(item, "effect value text", text_limit, empty=True)
            return item
        if isinstance(item, Mapping):
            result = {}
            for key, child in item.items():
                if type(key) is not str:
                    raise LanguageError("EFFECT_VALUE_INVALID", "effect value object keys must be strings")
                result[key] = copy(child, depth + 1)
            return result
        if type(item) in (list, tuple):
            return [copy(child, depth + 1) for child in item]
        raise LanguageError("EFFECT_VALUE_INVALID", "effect values must contain exact JSON data only")

    try:
        result = copy(value, 0)
        encoded = canonical(result)
    except LanguageError as error:
        if error.code in {"EFFECT_TEXT_RESOURCE_LIMIT", "EFFECT_VALUE_RESOURCE_LIMIT"}:
            raise
        if error.code == "ARTIFACT_RESOURCE_LIMIT":
            raise LanguageError("EFFECT_VALUE_RESOURCE_LIMIT", error.message) from error
        if error.code.startswith("EFFECT_"):
            raise
        raise LanguageError("EFFECT_VALUE_INVALID", error.message) from error
    if len(encoded) > byte_limit:
        raise LanguageError("EFFECT_VALUE_RESOURCE_LIMIT", "effect value exceeds its canonical byte budget")
    return result


def _freeze(value: Any) -> Any:
    if isinstance(value, Mapping):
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


@dataclass(frozen=True)
class EffectLimits:
    max_events: int = 4096
    max_attempts: int = 1024
    max_text_bytes: int = 4096
    max_value_bytes: int = 65_536
    max_receipt_bytes: int = 2_000_000

    def __post_init__(self) -> None:
        for name in self.__dataclass_fields__:
            value = getattr(self, name)
            if type(value) is not int or value < 0:
                raise ValueError(f"{name} must be a nonnegative integer")


@dataclass(frozen=True)
class ModuleIdentity:
    name: str
    version: str
    identity: str

    def __post_init__(self) -> None:
        _operation(self.name, "module name")
        _text(self.version, "module version", 1024)
        _identity(self.identity, "module identity")


@dataclass(frozen=True)
class EffectRequest:
    attempt: int
    effect: str
    operation: str
    capability_identity: str
    arguments: Mapping[str, Any]
    source: Span

    def __post_init__(self) -> None:
        object.__setattr__(self, "arguments", _freeze(self.arguments))


@dataclass(frozen=True)
class Capability:
    effect: str
    operation: str
    identity: str
    handler: Callable[[EffectRequest], Any]

    def __post_init__(self) -> None:
        _effect(self.effect)
        _operation(self.operation)
        _identity(self.identity, "capability identity")
        if not callable(self.handler):
            raise LanguageError("EFFECT_CAPABILITY", "capability handler must be callable")

    @property
    def admission(self) -> CapabilityAdmission:
        return CapabilityAdmission(self.effect, self.operation, self.identity)


@dataclass(frozen=True)
class CapabilityAdmission:
    effect: str
    operation: str
    identity: str


@dataclass(frozen=True)
class AttemptEvent:
    sequence: int
    attempt: int
    effect: str
    operation: str
    capability_identity: str | None
    arguments: Mapping[str, Any]
    source: Span
    outcome: str
    value: Any = None
    diagnostic: Mapping[str, Any] | None = None
    kind: str = "effect_attempt"

    def __post_init__(self) -> None:
        object.__setattr__(self, "arguments", _freeze(self.arguments))
        object.__setattr__(self, "value", _freeze(self.value))
        if self.diagnostic is not None:
            object.__setattr__(self, "diagnostic", _freeze(self.diagnostic))

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": self.kind,
            "sequence": self.sequence,
            "attempt": self.attempt,
            "effect": self.effect,
            "operation": self.operation,
            "capability_identity": self.capability_identity,
            "arguments": _plain(self.arguments),
            "source": export(self.source),
            "outcome": self.outcome,
            "value": _plain(self.value),
            "diagnostic": _plain(self.diagnostic),
        }


@dataclass(frozen=True)
class FallbackEvent:
    sequence: int
    attempt: int
    effect: str
    operation: str
    capability_identity: str
    reason: str
    source: Span
    kind: str = "fallback"

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": self.kind,
            "sequence": self.sequence,
            "attempt": self.attempt,
            "effect": self.effect,
            "operation": self.operation,
            "capability_identity": self.capability_identity,
            "reason": self.reason,
            "source": export(self.source),
        }


@dataclass(frozen=True)
class StoppingEvent:
    sequence: int
    reason: str
    detail: str
    source: Span
    kind: str = "stopping"

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": self.kind,
            "sequence": self.sequence,
            "reason": self.reason,
            "detail": self.detail,
            "source": export(self.source),
        }


EffectEvent = AttemptEvent | FallbackEvent | StoppingEvent


@dataclass(frozen=True)
class EffectReceipt:
    source_sha256: str
    module: ModuleIdentity
    runtime_identity: str
    capabilities: tuple[CapabilityAdmission, ...]
    limits: EffectLimits
    events: tuple[EffectEvent, ...]
    outcome: str
    value: Any
    diagnostic: Mapping[str, Any] | None
    authority: Mapping[str, bool]
    identity: str

    def __post_init__(self) -> None:
        object.__setattr__(self, "events", tuple(self.events))
        object.__setattr__(self, "value", _freeze(self.value))
        if self.diagnostic is not None:
            object.__setattr__(self, "diagnostic", _freeze(self.diagnostic))
        object.__setattr__(self, "authority", _freeze(self.authority))

    @property
    def format(self) -> str:
        return RECEIPT_FORMAT

    @property
    def digest(self) -> str:
        return self.identity

    def to_dict(self) -> dict[str, Any]:
        return {
            "format": RECEIPT_FORMAT,
            "evidence_scope": EVIDENCE_SCOPE,
            "source_sha256": self.source_sha256,
            "module": {"name": self.module.name, "version": self.module.version, "identity": self.module.identity},
            "runtime_identity": self.runtime_identity,
            "capabilities": [asdict(capability) for capability in self.capabilities],
            "limits": asdict(self.limits),
            "events": [event.to_dict() for event in self.events],
            "outcome": self.outcome,
            "value": _plain(self.value),
            "diagnostic": _plain(self.diagnostic),
            "authority": _plain(self.authority),
            "identity": self.identity,
        }

    def canonical(self) -> bytes:
        return canonical(self.to_dict())


class EffectJournal:
    """An append-only event boundary with immutable snapshots and receipts."""

    def __init__(
        self,
        source: bytes,
        *,
        module: str,
        version: str,
        module_identity: str,
        capabilities: Iterable[Capability],
        runtime_identity: str | None = None,
        limits: EffectLimits | Mapping[str, int] | None = None,
    ) -> None:
        if type(source) is not bytes:
            raise LanguageError("EFFECT_SOURCE", "source identity requires the original source bytes")
        if len(source) > MAX_SOURCE_BYTES:
            raise LanguageError("EFFECT_SOURCE_RESOURCE_LIMIT", "source bytes exceed the host budget")
        self._source = source
        self.module = ModuleIdentity(module, version, module_identity)
        self.runtime_identity = (
            digest(implementation_identity()) if runtime_identity is None
            else _identity(runtime_identity, "runtime identity")
        )
        self.limits = _limits(limits)
        admitted = tuple(capabilities)
        if any(not isinstance(capability, Capability) for capability in admitted):
            raise LanguageError("EFFECT_CAPABILITY", "all capabilities must be typed Capability instances")
        keys = [(capability.effect, capability.operation) for capability in admitted]
        if len(set(keys)) != len(keys):
            raise LanguageError("EFFECT_CAPABILITY_DUPLICATE", "an effect operation has multiple admitted capabilities")
        self._handlers = MappingProxyType({key: capability for key, capability in zip(keys, admitted)})
        self.capabilities = tuple(sorted((item.admission for item in admitted),
                                         key=lambda item: (item.effect, item.operation, item.identity)))
        self._events: list[EffectEvent] = []
        self._attempt_count = 0
        self._stopped = False
        self._in_handler = False
        self._running = False
        self._finished = False
        self._receipt: EffectReceipt | None = None

    @property
    def events(self) -> tuple[EffectEvent, ...]:
        return tuple(self._events)

    @property
    def receipt(self) -> EffectReceipt | None:
        return self._receipt

    @property
    def stopped(self) -> bool:
        return self._stopped

    def _mutable(self) -> None:
        if self._finished:
            raise LanguageError("EFFECT_JOURNAL_SEALED", "a finalized effect journal cannot accept more events")

    def _append(self, event: EffectEvent) -> None:
        if len(self._events) >= self.limits.max_events:
            error = LanguageError("EFFECT_EVENT_RESOURCE_LIMIT", "effect event budget exhausted")
            error.effect_events = self.events
            raise error
        self._events.append(event)

    def _diagnostic(self, code: str, message: str, source: Span) -> Mapping[str, Any]:
        _text(code, "diagnostic code", 1024)
        raw = message.encode("utf-8", errors="replace")
        limit = self.limits.max_text_bytes
        truncated = len(raw) > limit
        if truncated:
            marker = "…".encode("utf-8")
            keep = max(0, limit - len(marker))
            raw = raw[:keep]
            while raw:
                try:
                    raw.decode("utf-8")
                    break
                except UnicodeDecodeError:
                    raw = raw[:-1]
            message = raw.decode("utf-8") + ("…" if limit >= len(marker) else "")
            message = message.encode("utf-8")[:limit].decode("utf-8", errors="ignore")
        else:
            message = raw.decode("utf-8")
        return MappingProxyType({
            "code": code,
            "message": message,
            "span": MappingProxyType(export(source)),
            "truncated": truncated,
        })

    def invoke(
        self,
        effect: str,
        operation: str,
        arguments: Mapping[str, Any] | None = None,
        *,
        source: Span = Span(),
    ) -> Any:
        """Execute one admitted effect, recording its terminal outcome immutably."""
        self._mutable()
        effect = _effect(effect)
        operation = _operation(operation)
        source = _source_span(source)
        if arguments is None:
            arguments = {}
        if not isinstance(arguments, Mapping):
            raise LanguageError("EFFECT_ARGUMENTS", "effect arguments must be a mapping")
        copied = _json_copy(arguments, self.limits.max_value_bytes,
                            text_limit=self.limits.max_text_bytes)
        frozen_arguments = _freeze(copied)
        if self._attempt_count >= self.limits.max_attempts:
            error = LanguageError("EFFECT_ATTEMPT_RESOURCE_LIMIT", "effect attempt budget exhausted")
            error.effect_events = self.events
            raise error

        attempt = self._attempt_count
        self._attempt_count += 1
        capability = self._handlers.get((effect, operation))
        denial = None
        if self._stopped:
            denial = ("EFFECT_JOURNAL_STOPPED", "no effect may be invoked after a stopping event")
        elif self._in_handler:
            denial = ("EFFECT_REENTRANT_EFFECT", "reentrant host effect invocation is not admitted")
        elif capability is None:
            denial = ("EFFECT_CAPABILITY_DENIED", f"no admitted capability for {effect}:{operation}")
        if denial is not None:
            diagnostic = self._diagnostic(denial[0], denial[1], source)
            self._append(AttemptEvent(
                len(self._events), attempt, effect, operation, None,
                frozen_arguments, source, "DENIED", diagnostic=diagnostic,
            ))
            error = LanguageError(*denial)
            error.effect_events = self.events
            error.effect_attempt = attempt
            raise error

        assert capability is not None
        pending = AttemptEvent(
            len(self._events), attempt, effect, operation, capability.identity,
            frozen_arguments, source, "PENDING",
        )
        self._append(pending)
        index = pending.sequence
        request = EffectRequest(attempt, effect, operation, capability.identity,
                                frozen_arguments, source)
        self._in_handler = True
        try:
            produced = capability.handler(request)
            copied_result = _json_copy(produced, self.limits.max_value_bytes,
                                       text_limit=self.limits.max_text_bytes)
            result = _freeze(copied_result)
        except LanguageError as error:
            outcome = "RESOURCE_LIMIT" if "RESOURCE_LIMIT" in error.code else "FAILED"
            diagnostic = self._diagnostic(error.code, error.message, source)
            self._events[index] = replace(pending, outcome=outcome, diagnostic=diagnostic)
            error.effect_events = self.events
            error.effect_attempt = attempt
            raise
        except Exception as error:
            diagnostic = self._diagnostic(
                "EFFECT_EXECUTION_FAILED", f"{type(error).__name__}: {error}", source,
            )
            self._events[index] = replace(pending, outcome="FAILED", diagnostic=diagnostic)
            failure = LanguageError("EFFECT_EXECUTION_FAILED", diagnostic["message"])
            failure.effect_events = self.events
            failure.effect_attempt = attempt
            raise failure from error
        except BaseException as error:
            diagnostic = self._diagnostic(
                "EFFECT_EXECUTION_INTERRUPTED", f"host execution interrupted: {type(error).__name__}", source,
            )
            self._events[index] = replace(pending, outcome="INTERRUPTED", diagnostic=diagnostic)
            raise error
        finally:
            self._in_handler = False
        self._events[index] = replace(pending, outcome="SUCCESS", value=result)
        return result

    def fallback(
        self,
        attempt: int,
        effect: str,
        operation: str,
        reason: str,
        *,
        source: Span = Span(),
    ) -> FallbackEvent:
        """Record an explicit transition from a non-successful attempt."""
        self._mutable()
        if self._stopped:
            raise LanguageError("EFFECT_JOURNAL_STOPPED", "fallback cannot follow a stopping event")
        if type(attempt) is not int or not 0 <= attempt < len(self._events):
            raise LanguageError("EFFECT_FALLBACK", "fallback must reference a retained attempt")
        candidates = [event for event in self._events
                      if isinstance(event, AttemptEvent) and event.attempt == attempt]
        if len(candidates) != 1 or candidates[0].outcome not in {
            "FAILED", "RESOURCE_LIMIT", "DENIED", "INTERRUPTED",
        }:
            raise LanguageError("EFFECT_FALLBACK", "fallback must reference a non-successful effect attempt")
        effect = _effect(effect)
        operation = _operation(operation)
        capability = self._handlers.get((effect, operation))
        if capability is None:
            raise LanguageError("EFFECT_CAPABILITY_DENIED", "fallback target has no admitted capability")
        reason = _text(reason, "fallback reason", self.limits.max_text_bytes)
        source = _source_span(source)
        event = FallbackEvent(len(self._events), attempt, effect, operation,
                              capability.identity, reason, source)
        self._append(event)
        return event

    def stop(self, reason: str, detail: str = "", *, source: Span = Span()) -> StoppingEvent:
        """Record adaptive stopping; subsequent effect attempts are denied and journaled."""
        self._mutable()
        if self._stopped:
            raise LanguageError("EFFECT_JOURNAL_STOPPED", "a journal cannot have multiple stopping events")
        reason = _text(reason, "stopping reason", self.limits.max_text_bytes)
        detail = _text(detail, "stopping detail", self.limits.max_text_bytes, empty=True)
        source = _source_span(source)
        event = StoppingEvent(len(self._events), reason, detail, source)
        self._append(event)
        self._stopped = True
        return event

    def finish(self, value: Any = None) -> EffectReceipt:
        """Finalize direct imperative use; ``run`` is preferred for replayable programs."""
        if self._finished:
            raise LanguageError("EFFECT_JOURNAL_SEALED", "effect journal is already finalized")
        copied = _json_copy(value, self.limits.max_value_bytes,
                            text_limit=self.limits.max_text_bytes)
        return self._finish("STOPPED" if self._stopped else "SUCCESS", copied, None)

    def _finish(self, outcome: str, value: Any, diagnostic: Mapping[str, Any] | None) -> EffectReceipt:
        if any(isinstance(event, AttemptEvent) and event.outcome == "PENDING" for event in self._events):
            raise LanguageError("EFFECT_JOURNAL_INCOMPLETE", "a pending effect attempt cannot be finalized")
        interrupted = [event for event in self._events
                       if isinstance(event, AttemptEvent) and event.outcome == "INTERRUPTED"]
        if interrupted and outcome in {"SUCCESS", "STOPPED"}:
            outcome = "FAILED"
            value = None
            diagnostic = interrupted[0].diagnostic
        self._finished = True
        authority = MappingProxyType({
            "host_execution_evidence": True,
            "execution_completed": outcome in {"SUCCESS", "STOPPED"},
            "stochastic_independence": False,
            "native_semantics": False,
            "scientific_qualification": False,
            "external_side_effect_sandbox": False,
        })
        body = {
            "format": RECEIPT_FORMAT,
            "evidence_scope": EVIDENCE_SCOPE,
            "source_sha256": "sha256:" + sha256(self._source).hexdigest(),
            "module": {"name": self.module.name, "version": self.module.version, "identity": self.module.identity},
            "runtime_identity": self.runtime_identity,
            "capabilities": [asdict(capability) for capability in self.capabilities],
            "limits": asdict(self.limits),
            "events": [event.to_dict() for event in self._events],
            "outcome": outcome,
            "value": _plain(value),
            "diagnostic": _plain(diagnostic),
            "authority": _plain(authority),
        }
        identity = digest(body)
        receipt = EffectReceipt(
            body["source_sha256"], self.module, self.runtime_identity, self.capabilities,
            self.limits, self.events, outcome, value, diagnostic, authority, identity,
        )
        try:
            encoded = receipt.canonical()
        except LanguageError as error:
            error.effect_events = self.events
            raise
        if len(encoded) > self.limits.max_receipt_bytes:
            error = LanguageError("EFFECT_RECEIPT_RESOURCE_LIMIT", "effect receipt exceeds its canonical byte budget")
            error.effect_events = self.events
            raise error
        self._receipt = receipt
        return receipt

    def run(self, program: Callable[[EffectJournal], Any]) -> EffectReceipt:
        """Execute a fresh program, retaining an unhandled failure as evidence."""
        if self._finished or self._running or self._events:
            raise LanguageError("EFFECT_JOURNAL_SEALED", "run requires a fresh effect journal")
        if not callable(program):
            raise LanguageError("EFFECT_PROGRAM", "effect program must be callable")
        self._running = True
        try:
            try:
                produced = program(self)
                value = _json_copy(produced, self.limits.max_value_bytes,
                                   text_limit=self.limits.max_text_bytes)
                outcome = "STOPPED" if self._stopped else "SUCCESS"
                diagnostic = None
            except LanguageError as error:
                outcome = "RESOURCE_LIMIT" if "RESOURCE_LIMIT" in error.code else "FAILED"
                value = None
                source = error.span if isinstance(error.span, Span) else Span()
                diagnostic = self._diagnostic(error.code, error.message, source)
            except Exception as error:
                outcome = "FAILED"
                value = None
                diagnostic = self._diagnostic(
                    "EFFECT_PROGRAM_FAILED", f"{type(error).__name__}: {error}", Span(),
                )
            return self._finish(outcome, value, diagnostic)
        finally:
            self._running = False

    def replay(self, program: Callable[[EffectJournal], Any], receipt: EffectReceipt | Mapping[str, Any] | bytes) -> EffectReceipt:
        """Independently rerun with this journal's exact configuration."""
        fresh = EffectJournal(
            self._source,
            module=self.module.name,
            version=self.module.version,
            module_identity=self.module.identity,
            capabilities=tuple(self._handlers.values()),
            runtime_identity=self.runtime_identity,
            limits=self.limits,
        )
        return _replay_with_journal(fresh, program, receipt)


def _limits(value: EffectLimits | Mapping[str, int] | None) -> EffectLimits:
    if value is None:
        return EffectLimits()
    if isinstance(value, Mapping):
        if set(value) != set(CEILINGS):
            raise LanguageError("EFFECT_LIMITS", "all and only the defined effect budgets are required")
        try:
            value = EffectLimits(**value)
        except (TypeError, ValueError) as error:
            raise LanguageError("EFFECT_LIMITS", str(error)) from None
    if not isinstance(value, EffectLimits):
        raise LanguageError("EFFECT_LIMITS", "expected typed effect limits")
    for name, ceiling in CEILINGS.items():
        if getattr(value, name) > ceiling:
            raise LanguageError("EFFECT_RESOURCE_LIMIT", f"host ceiling for {name} is {ceiling}")
    return value


def _receipt_dict(receipt: EffectReceipt | Mapping[str, Any] | bytes) -> dict[str, Any]:
    if isinstance(receipt, EffectReceipt):
        return receipt.to_dict()
    if type(receipt) is bytes:
        value = decode_json(receipt)
    elif isinstance(receipt, Mapping):
        value = _json_copy(receipt, MAX_WIRE_BYTES, text_limit=None,
                           max_depth=128, max_nodes=200_000)
    else:
        raise LanguageError("EFFECT_RECEIPT_FORMAT", "expected an effect receipt, mapping or canonical bytes")
    if type(value) is not dict or value.get("format") != RECEIPT_FORMAT:
        raise LanguageError("EFFECT_RECEIPT_FORMAT", "expected an effect journal receipt")
    return value


def _replay_with_journal(
    journal: EffectJournal,
    program: Callable[[EffectJournal], Any],
    receipt: EffectReceipt | Mapping[str, Any] | bytes,
) -> EffectReceipt:
    candidate = _receipt_dict(receipt)
    # Validate the self-contained envelope before executing potentially external
    # effects.  Hash validity alone is never accepted as replay evidence.
    probe = EffectReceipt(
        "sha256:" + "0" * 64, journal.module, journal.runtime_identity, (), journal.limits,
        (), "FAILED", None, None, {}, "sha256:" + "0" * 64,
    )
    required = set(probe.to_dict())
    if set(candidate) != required:
        raise LanguageError("EFFECT_RECEIPT_FIELDS", "effect receipt fields are incomplete or unknown")
    body = {key: value for key, value in candidate.items() if key != "identity"}
    if type(candidate["identity"]) is not str or digest(body) != candidate["identity"]:
        raise LanguageError("EFFECT_RECEIPT_IDENTITY", "effect receipt content identity does not match")
    expected = journal.run(program)
    if canonical(candidate) != expected.canonical():
        raise LanguageError(
            "EFFECT_REPLAY_MISMATCH",
            "source, module, runtime, capabilities, budget, events, outcome or authority changed during replay",
        )
    return expected


def run(
    program: Callable[[EffectJournal], Any],
    *,
    source: bytes,
    module: str,
    version: str,
    module_identity: str,
    capabilities: Iterable[Capability],
    runtime_identity: str | None = None,
    limits: EffectLimits | Mapping[str, int] | None = None,
) -> EffectReceipt:
    journal = EffectJournal(
        source, module=module, version=version, module_identity=module_identity,
        capabilities=capabilities, runtime_identity=runtime_identity, limits=limits,
    )
    return journal.run(program)


def replay(
    program: Callable[[EffectJournal], Any],
    receipt: EffectReceipt | Mapping[str, Any] | bytes,
    *,
    source: bytes,
    module: str,
    version: str,
    module_identity: str,
    capabilities: Iterable[Capability],
    runtime_identity: str | None = None,
    limits: EffectLimits | Mapping[str, int] | None = None,
) -> EffectReceipt:
    journal = EffectJournal(
        source, module=module, version=version, module_identity=module_identity,
        capabilities=capabilities, runtime_identity=runtime_identity, limits=limits,
    )
    return _replay_with_journal(journal, program, receipt)


__all__ = [
    "AttemptEvent", "CEILINGS", "Capability", "CapabilityAdmission", "EFFECTS",
    "EVIDENCE_SCOPE", "EffectEvent", "EffectJournal", "EffectLimits", "EffectReceipt",
    "EffectRequest", "FallbackEvent", "ModuleIdentity", "RECEIPT_FORMAT", "StoppingEvent",
    "replay", "run",
]
