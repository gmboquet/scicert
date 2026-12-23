"""Bounded scheduling for explicit, pure, typed-source compiled tasks.

The scheduler uses the existing source-bound compiler and reference interpreter;
it is not a verified compiler or a native execution backend.  Parallel execution
uses deterministic ready rounds: all starts are traced in declaration order and
terminal records are collected in that same order, while independent tasks may
execute concurrently.  Collection order never depends on completion timing.

Foreign implementations are arbitrary Python callables admitted through
``ForeignBinding``.  They are HOST-TRUSTED, not sandboxed or proved pure by this
module.  Cancellation is cooperative between tasks; running interpreter/foreign
calls are not forcibly interrupted.  No exactly-once claim is made for arbitrary
side effects.  Cache and checkpoint digests detect accidental or un-rehashed
modification, but are not authentication against a writer that can consistently
forge every identity.
"""
from __future__ import annotations

from collections import OrderedDict
from collections.abc import Mapping
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass, field
from fractions import Fraction
from graphlib import CycleError
import hashlib
from itertools import islice
import re
import threading
from types import MappingProxyType
from typing import Any

from .ast import LanguageError, freeze
from .compiler import RECEIPT_FORMAT, canonical, decode_json, decode_value, digest, run_compiled, validate_compilation
from .dependency_order import dependency_waves
from .modules import resolve
from .runtime import ForeignBinding, Limits, encode_value


TASK_FORMAT = "scicert-compiled-pure-task/1"
PLAN_FORMAT = "scicert-compiled-schedule-plan/1"
RUN_FORMAT = "scicert-compiled-schedule-run/1"
CHECKPOINT_FORMAT = "scicert-compiled-schedule-checkpoint/1"
CACHE_ENTRY_FORMAT = "scicert-compiled-schedule-cache-entry/1"
SCHEDULER_IMPLEMENTATION = "host-python-deterministic-ready-rounds/1"
PROOF_REPLAY = "PROOF_REPLAY"
REANALYSIS = "REANALYSIS"
INDEPENDENT_REPLICATION = "INDEPENDENT_REPLICATION"
AUTHORIZED_PRODUCER_EXECUTION = "AUTHORIZED_PRODUCER_EXECUTION"
EXECUTION_PURPOSES = (
    PROOF_REPLAY, REANALYSIS, INDEPENDENT_REPLICATION, AUTHORIZED_PRODUCER_EXECUTION,
)
DEFAULT_ENVIRONMENT = "environment:host-python-unqualified/1"
AUTHORITY = {
    "typed_source_checking": True,
    "verified_compilation": False,
    "scientific_qualification": False,
    "proof_replay_established": False,
    "reanalysis_established": False,
    "independent_replication_established": False,
    "producer_execution_qualification": False,
    "cross_machine_qualification": False,
    "foreign_handlers": "HOST_TRUSTED",
    "foreign_handlers_sandboxed": False,
    "hard_host_resource_isolation": False,
    "cooperative_cancellation_only": True,
    "exactly_once_arbitrary_side_effects": False,
    "checkpoint_authentication": False,
}
_NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9]{0,511}")
_RECEIPT_FIELDS = {
    "format", "source_sha256", "compiled_identity", "lock", "binding", "inputs", "limits",
    "outcome", "value", "diagnostic", "trace", "steps", "authority", "identity",
}


def _plain(value):
    if isinstance(value, Mapping):
        return {key: _plain(item) for key, item in value.items()}
    if isinstance(value, (tuple, list)):
        return [_plain(item) for item in value]
    return value


def _encoded_inputs(inputs):
    # Match compiler.run_source's exact input wire representation.
    return {
        name: encode_value(value if type(value) is not int else Fraction(value))
        for name, value in inputs.items()
    }


def _bounded_integer(name, value, *, positive=False):
    if type(value) is not int or value < (1 if positive else 0):
        qualifier = "positive" if positive else "nonnegative"
        raise ValueError(f"{name} must be a {qualifier} integer")


def _identity(name, value):
    if (type(value) is not str or not value or len(value) > 4096
            or not value.isascii() or value != value.strip()):
        raise ValueError(f"{name} must be bounded nonempty ASCII without surrounding whitespace")
    return value


@dataclass(frozen=True)
class SchedulerLimits:
    """Host scheduling bounds, separate from each task's source fuel limits."""

    max_tasks: int = 1024
    max_parallelism: int = 16
    max_attempts: int = 4096
    max_trace_events: int = 100_000
    max_checkpoint_bytes: int = 16_000_000

    def __post_init__(self):
        for name in self.__dataclass_fields__:
            _bounded_integer(name, getattr(self, name), positive=name == "max_parallelism")


@dataclass(frozen=True)
class CompiledTask:
    """An immutable compiled invocation and its explicit causal dependencies.

    ``dependencies`` contains task names.  ``module_dependencies`` contains the
    original bytes of imported modules and is passed to the existing compiler.
    Inputs and the artifact are defensively frozen at construction.
    """

    name: str
    source: bytes
    artifact: Mapping[str, Any]
    inputs: Mapping[str, Any] = field(default_factory=dict)
    binding: str = "result"
    dependencies: tuple[str, ...] = ()
    module_dependencies: tuple[bytes, ...] = ()

    def __post_init__(self):
        if type(self.name) is not str or not _NAME.fullmatch(self.name):
            raise ValueError("task name must be a bounded identifier")
        if type(self.source) is not bytes:
            raise TypeError("task source must be original bytes")
        if not isinstance(self.artifact, Mapping):
            raise TypeError("task artifact must be a compiled mapping")
        if not isinstance(self.inputs, Mapping) or any(type(key) is not str for key in self.inputs):
            raise TypeError("task inputs must be an exact string-keyed mapping")
        if type(self.binding) is not str or not _NAME.fullmatch(self.binding):
            raise ValueError("task binding must be a bounded identifier")
        if type(self.dependencies) is not tuple or any(type(item) is not str for item in self.dependencies):
            raise TypeError("task dependencies must be a tuple of task names")
        if len(set(self.dependencies)) != len(self.dependencies) or self.name in self.dependencies:
            raise ValueError("task dependencies must be unique and non-self-referential")
        if type(self.module_dependencies) is not tuple or any(
                type(item) is not bytes for item in self.module_dependencies):
            raise TypeError("module dependencies must be original source bytes")
        object.__setattr__(self, "artifact", freeze(_plain(self.artifact)))
        object.__setattr__(self, "inputs", freeze(dict(self.inputs)))
        encoded = _encoded_inputs(self.inputs)
        artifact = _plain(self.artifact)
        identity = artifact.get("identity")
        if type(identity) is not str or not identity.startswith("sha256:"):
            raise ValueError("task artifact has no compiled content identity")
        object.__setattr__(self, "_wire_inputs", freeze(encoded))
        object.__setattr__(self, "input_identity", digest({
            "format": "scicert-compiled-task-inputs/1", "inputs": encoded,
        }))
        implementation = {
            "compiled_identity": identity,
            "implementation": artifact.get("implementation"),
            "foreign_bindings": artifact.get("foreign_bindings", {}),
        }
        object.__setattr__(self, "implementation_identity", digest({
            "format": "scicert-compiled-task-implementation/1", **implementation,
        }))
        body = {
            "format": TASK_FORMAT,
            "name": self.name,
            "source_sha256": "sha256:" + hashlib.sha256(self.source).hexdigest(),
            "compiled_identity": identity,
            "implementation_identity": self.implementation_identity,
            "input_identity": self.input_identity,
            "inputs": encoded,
            "binding": self.binding,
            "dependencies": list(self.dependencies),
        }
        object.__setattr__(self, "identity", digest(body))
        object.__setattr__(self, "execution_identity", digest({
            "format": "scicert-compiled-task-execution/1",
            **{key: value for key, value in body.items() if key not in {"format", "dependencies"}},
        }))

    @property
    def wire_inputs(self):
        return _plain(self._wire_inputs)

    def export(self):
        return {
            "name": self.name,
            "identity": self.identity,
            "execution_identity": self.execution_identity,
            "input_identity": self.input_identity,
            "implementation_identity": self.implementation_identity,
            "source_sha256": "sha256:" + hashlib.sha256(self.source).hexdigest(),
            "compiled_identity": self.artifact["identity"],
            "binding": self.binding,
            "inputs": self.wire_inputs,
            "dependencies": list(self.dependencies),
        }


Task = CompiledTask


class BoundedCache:
    """A bounded, in-memory, content-addressed successful-receipt cache.

    Keys hash implementation, exact inputs, binding and source limits.  Values
    carry their key and a content identity and are copied across the boundary.
    Least-recently-used entries are evicted deterministically.  Oversized values
    are not admitted.  This cache provides integrity checks, not authentication.
    """

    def __init__(self, max_entries=128, max_bytes=16_000_000):
        _bounded_integer("max_entries", max_entries)
        _bounded_integer("max_bytes", max_bytes)
        self.max_entries, self.max_bytes = max_entries, max_bytes
        self._entries: OrderedDict[str, bytes] = OrderedDict()
        self._bytes = 0
        self._lock = threading.RLock()

    def __len__(self):
        with self._lock:
            return len(self._entries)

    @property
    def byte_size(self):
        with self._lock:
            return self._bytes

    def keys(self):
        with self._lock:
            return tuple(self._entries)

    def clear(self):
        with self._lock:
            self._entries.clear()
            self._bytes = 0

    def get(self, key):
        with self._lock:
            raw = self._entries.get(key)
            if raw is None:
                return None
            try:
                entry = decode_json(raw)
                body = {name: value for name, value in entry.items() if name != "identity"}
                if (set(entry) != {"format", "key", "value", "identity"}
                        or entry["format"] != CACHE_ENTRY_FORMAT or entry["key"] != key
                        or digest(body) != entry["identity"]):
                    raise LanguageError("CACHE_POISON", "cache entry content or key identity differs")
                self._entries.move_to_end(key)
                return _plain(entry["value"])
            except (LanguageError, AttributeError, KeyError, TypeError, ValueError) as error:
                if isinstance(error, LanguageError) and error.code == "CACHE_POISON":
                    raise
                raise LanguageError("CACHE_POISON", "cache entry is malformed or fails its identity check") from error

    def put(self, key, value):
        if type(key) is not str or not key.startswith("sha256:"):
            raise ValueError("cache key must be a SHA-256 content identity")
        entry = {"format": CACHE_ENTRY_FORMAT, "key": key, "value": _plain(value)}
        entry["identity"] = digest(entry)
        raw = canonical(entry)
        with self._lock:
            previous = self._entries.pop(key, None)
            if previous is not None:
                self._bytes -= len(previous)
            if len(raw) > self.max_bytes or self.max_entries == 0:
                return False
            while self._entries and (len(self._entries) >= self.max_entries
                                     or self._bytes + len(raw) > self.max_bytes):
                _, evicted = self._entries.popitem(last=False)
                self._bytes -= len(evicted)
            self._entries[key] = raw
            self._bytes += len(raw)
            return True

    def _reanalysis_wave(self, tasks, nodes, parents, options):
        """Stage only current graph receipts. The normal scheduler checks every hit."""
        # A different key space separates context-specific receipts from the
        # unscoped API. A local staging cache prevents aliasing across scopes.
        staged = BoundedCache(self.max_entries, self.max_bytes)
        engine = Scheduler(tasks, cache=staged, **options)
        if engine.purpose != REANALYSIS or engine.bindings:
            raise LanguageError("REUSE_SCOPE", "only pure reanalysis supports incremental execution")
        keys = {task.name: engine._execution_key(task) for task in tasks}
        for name, key in keys.items():
            prior = self.get(nodes[name]["lineage"])
            if prior is None:
                continue
            if (type(prior) is not dict or set(prior) != {"format", "parents", "execution_key", "receipt"}
                    or prior["format"] != "scicert-scoped-receipt/1"):
                raise LanguageError("CACHE_POISON", "malformed scoped receipt")
            if prior["execution_key"] == key and prior["parents"] == parents[name]:
                staged.put(key, prior["receipt"])
        report = engine.run()
        for name, item in report["results"].items():
            if item["status"] == "SUCCESS" and item["origin"] == "EXECUTED":
                self.put(nodes[name]["lineage"], {"format": "scicert-scoped-receipt/1",
                         "execution_key": keys[name], "parents": parents[name], "receipt": item["receipt"]})
        return report


class Scheduler:
    """Validate and execute a finite DAG of pure compiled tasks."""

    def __init__(self, tasks, *, bindings=None, mode="sequential", workers=None,
                 limits=None, scheduler_limits=None, cache=None, cancel_event=None,
                 checkpoint=None, purpose=REANALYSIS, environment_identity=DEFAULT_ENVIRONMENT,
                 producer_authorization=None):
        self.limits = Limits() if limits is None else limits
        self.scheduler_limits = SchedulerLimits() if scheduler_limits is None else scheduler_limits
        if not isinstance(self.limits, Limits) or not isinstance(self.scheduler_limits, SchedulerLimits):
            raise TypeError("limits must use runtime.Limits and scheduler.SchedulerLimits")
        if purpose not in EXECUTION_PURPOSES or type(purpose) is not str:
            raise ValueError(f"execution purpose must be one of {EXECUTION_PURPOSES}")
        self.purpose = purpose
        self.environment_identity = _identity("environment_identity", environment_identity)
        self.tasks = tuple(islice(tasks, self.scheduler_limits.max_tasks + 1))
        if bindings is not None and not isinstance(bindings, Mapping):
            raise TypeError("bindings must map foreign names to ForeignBinding instances")
        self.bindings = MappingProxyType(dict(bindings) if bindings is not None else {})
        if mode not in {"sequential", "parallel"}:
            raise ValueError("schedule mode must be sequential or parallel")
        if workers is None:
            workers = 1 if mode == "sequential" else min(4, self.scheduler_limits.max_parallelism)
        _bounded_integer("workers", workers, positive=True)
        if workers > self.scheduler_limits.max_parallelism:
            raise ValueError("workers exceed max_parallelism")
        if len(self.tasks) > self.scheduler_limits.max_tasks:
            raise LanguageError("SCHEDULE_TASK_LIMIT", "compiled schedule task budget exhausted")
        if cache is not None and not isinstance(cache, BoundedCache):
            raise TypeError("cache must be scheduler.BoundedCache")
        if cancel_event is not None and not isinstance(cancel_event, threading.Event):
            raise TypeError("cancel_event must be threading.Event")
        if purpose in (INDEPENDENT_REPLICATION, AUTHORIZED_PRODUCER_EXECUTION) and (
                checkpoint is not None or cache is not None):
            raise LanguageError("FRESH_EXECUTION_REQUIRED",
                                "replication and producer execution cannot reuse checkpoints or cache entries")
        if purpose == PROOF_REPLAY:
            if checkpoint is None or cache is not None:
                raise LanguageError("PROOF_REPLAY_CHECKPOINT_REQUIRED",
                                    "proof replay requires a checkpoint and cannot use the execution cache")
        self.producer_authorization = None
        if purpose == AUTHORIZED_PRODUCER_EXECUTION:
            if self.environment_identity == DEFAULT_ENVIRONMENT:
                raise LanguageError("PRODUCER_ENVIRONMENT_REQUIRED",
                                    "authorized producer execution requires an explicit environment identity")
            if (type(producer_authorization) is not dict
                    or set(producer_authorization) != {"approval_identity", "bindings"}
                    or type(producer_authorization["bindings"]) is not dict):
                raise LanguageError("PRODUCER_AUTHORIZATION_REQUIRED",
                                    "authorized producer execution requires exact approval and binding identities")
            self.producer_authorization = {
                "approval_identity": _identity(
                    "producer approval_identity", producer_authorization["approval_identity"]),
                "bindings": {
                    _identity("producer binding name", name): _identity("producer contract identity", identity)
                    for name, identity in producer_authorization["bindings"].items()
                },
            }
        elif producer_authorization is not None:
            raise ValueError("producer_authorization is only valid for authorized producer execution")
        self.mode, self.workers, self.cache = mode, workers, cache
        self.cancel_event = threading.Event() if cancel_event is None else cancel_event
        self._by_name = {}
        for task in self.tasks:
            if not isinstance(task, CompiledTask):
                raise TypeError("every scheduled item must be a CompiledTask")
            if task.name in self._by_name:
                raise LanguageError("DUPLICATE_TASK", f"duplicate task name {task.name}")
            self._by_name[task.name] = task
        used_foreign = {}
        for task in self.tasks:
            unknown = set(task.dependencies) - set(self._by_name)
            if unknown:
                raise LanguageError("UNKNOWN_TASK_DEPENDENCY", f"unknown dependencies: {sorted(unknown)}")
            # Preflight the original source closure before compilation: scientific
            # arguments can execute while elaborating. A scalar result type and
            # even a submitted artifact's foreign list cannot establish purity.
            for decl in resolve(task.source, task.module_dependencies).module.declarations:
                if decl.kind == "foreign":
                    host = self.bindings.get(decl["binding"])
                    if (tuple(decl.get("effects", ("pure",))) != ("pure",)
                            or isinstance(host, ForeignBinding) and host.signature.args[2] != ("pure",)):
                        raise LanguageError("PURE_TASK_REQUIRED",
                                            "every declared foreign function must have exactly the pure effect", decl.span)
                    if purpose == AUTHORIZED_PRODUCER_EXECUTION:
                        if not isinstance(host, ForeignBinding):
                            raise LanguageError("PRODUCER_AUTHORIZATION_MISMATCH",
                                                "an authorized producer binding is missing")
                        used_foreign[host.name] = host.identity
        if (purpose == AUTHORIZED_PRODUCER_EXECUTION
                and self.producer_authorization["bindings"] != used_foreign):
            raise LanguageError("PRODUCER_AUTHORIZATION_MISMATCH",
                                "producer approval does not exactly cover the scheduled foreign bindings")
        execution = {
            "purpose": purpose,
            "environment_identity": self.environment_identity,
            "producer_authorization": _plain(self.producer_authorization),
        }
        if purpose == PROOF_REPLAY:
            # Replay is a new operation over the original immutable schedule, not
            # a new schedule. Retain its plan and attempt/cache identities.
            if type(checkpoint) is bytes and len(checkpoint) > self.scheduler_limits.max_checkpoint_bytes:
                raise LanguageError("CHECKPOINT_RESOURCE_LIMIT", "checkpoint exceeds its byte budget")
            retained = decode_json(checkpoint) if type(checkpoint) is bytes else checkpoint
            if type(retained) is not dict or type(retained.get("plan")) is not dict:
                raise LanguageError("CHECKPOINT_FORMAT", "proof replay checkpoint has no original plan")
            original = retained["plan"].get("execution")
            if (type(original) is not dict
                    or set(original) != {"purpose", "environment_identity", "producer_authorization"}
                    or original.get("purpose") not in EXECUTION_PURPOSES
                    or original["purpose"] == PROOF_REPLAY):
                raise LanguageError("CHECKPOINT_FIELDS", "proof replay original execution fields differ")
            if original["environment_identity"] != self.environment_identity:
                raise LanguageError("STALE_CHECKPOINT", "proof replay environment differs from the original schedule")
            execution = _plain(original)
        self.execution = freeze(execution)
        self._waves = self._make_waves()
        plan = {
            "format": PLAN_FORMAT,
            "scheduler_implementation": SCHEDULER_IMPLEMENTATION,
            "schedule": {"mode": mode, "workers": workers},
            "execution": execution,
            "runtime_limits": asdict(self.limits),
            "scheduler_limits": asdict(self.scheduler_limits),
            "tasks": [task.export() for task in self.tasks],
            "foreign_implementations": "HOST_TRUSTED",
            "verified_compilation": False,
        }
        plan["identity"] = digest(plan)
        self.plan = freeze(plan)
        self.plan_identity = plan["identity"]
        self._results = {task.name: self._pending(task) for task in self.tasks}
        self._attempts = []
        self._trace = []
        self._resumed_names = set()
        self._fresh_executions = 0
        self._trace_exhausted = False
        self._stop_kind = None
        if checkpoint is not None:
            self._restore(checkpoint)
        if purpose == PROOF_REPLAY and any(
                result["status"] == "PENDING" for result in self._results.values()):
            raise LanguageError("PROOF_REPLAY_INCOMPLETE",
                                "proof replay cannot execute a task absent from terminal checkpoint evidence")
        # Validation is also non-executing during proof replay. In particular,
        # scientific argument elaboration must not invoke an admitted producer.
        validation_bindings = self.bindings
        if purpose == PROOF_REPLAY:
            def replay_blocked(_arguments):
                raise LanguageError("PROOF_REPLAY_EXECUTION_FORBIDDEN",
                                    "proof replay cannot execute a foreign handler during elaboration")
            validation_bindings = MappingProxyType({
                name: ForeignBinding(host.name, host.signature, replay_blocked, host.identity)
                if isinstance(host, ForeignBinding) else host
                for name, host in self.bindings.items()
            })
        # Check the complete restart plan and journal before any possible call.
        for task in self.tasks:
            artifact = _plain(task.artifact)
            validate_compilation(task.source, artifact, task.module_dependencies, bindings=validation_bindings)
            signature = artifact["bindings"].get(task.binding)
            if signature is None:
                raise LanguageError("UNKNOWN_TASK_BINDING", f"task binding {task.binding} is not compiled")
            if signature.get("name") == "Function":
                effects = signature.get("arguments", [None, None, []])[2]
                if list(effects) != ["pure"]:
                    raise LanguageError("PURE_TASK_REQUIRED", "scheduled functions must have exactly the pure effect")

    def _make_waves(self):
        try:
            dependencies = {task.name: task.dependencies for task in self.tasks}
            waves = [tuple(self._by_name[name] for name in wave) for wave in dependency_waves(dependencies)]
        except CycleError:
            raise LanguageError("TASK_DEPENDENCY_CYCLE", "compiled task dependency graph is cyclic") from None
        if self.mode == "sequential":
            return [(task,) for wave in waves for task in wave]
        return waves

    def _pending(self, task):
        return {
            "task": task.name, "task_identity": task.identity, "status": "PENDING",
            "origin": None, "attempt": None, "value": None, "receipt": None, "diagnostic": None,
        }

    def _execution_key(self, task):
        return digest({
            "format": "scicert-compiled-schedule-cache-key/1",
            "task_execution_identity": task.execution_identity,
            "compiled_identity": task.artifact["identity"],
            "implementation_identity": task.implementation_identity,
            "input_identity": task.input_identity,
            "inputs": task.wire_inputs,
            "execution": _plain(self.execution),
            "runtime_limits": asdict(self.limits),
        })

    def _cached(self, task, key):
        if self.cache is None:
            return None
        try:
            receipt = self.cache.get(key)
            if receipt is not None:
                self._validate_receipt(task, receipt, successful=True)
            return receipt
        except LanguageError as error:
            if error.code == "CACHE_POISON":
                raise
            raise LanguageError("CACHE_POISON", "cached receipt is stale, malformed, or fails validation") from error

    def _validate_receipt(self, task, receipt, *, successful=False):
        from . import execution_refusal
        if type(receipt) is dict and receipt.get("format") == execution_refusal.FORMAT:
            if successful:
                raise LanguageError("CACHE_POISON", "a refused attempt cannot supply cached execution evidence")
            execution_refusal.validate(receipt)
            artifact = _plain(task.artifact)
            from .compiler import _resolve_input_names
            execution_refusal.match_originals(receipt, artifact, _resolve_input_names(artifact, task.wire_inputs))
            if (receipt["binding"] != task.binding or receipt["limits"] != asdict(self.limits)
                    or receipt["failed_stage"] not in {"receipt_body", "receipt_identity"}):
                raise LanguageError("STALE_RECEIPT", "refused task binding, limits or stage differ")
            return
        if type(receipt) is not dict or set(receipt) != _RECEIPT_FIELDS:
            raise LanguageError("RECEIPT_FIELDS", "scheduled receipt is incomplete or has unknown fields")
        body = {key: value for key, value in receipt.items() if key != "identity"}
        if digest(body) != receipt["identity"]:
            raise LanguageError("RECEIPT_IDENTITY", "scheduled receipt content identity differs")
        expected = {
            "format": RECEIPT_FORMAT,
            "source_sha256": task.artifact["source_sha256"],
            "lock": _plain(task.artifact["lock"]),
            "compiled_identity": task.artifact["identity"],
            "binding": task.binding,
            "inputs": task.wire_inputs,
            "limits": asdict(self.limits),
        }
        if any(canonical(receipt[key]) != canonical(value) for key, value in expected.items()):
            raise LanguageError("STALE_RECEIPT", "receipt source, implementation, binding, inputs, or limits differ")
        if receipt["outcome"] not in ("SUCCESS", "FAILED", "RESOURCE_LIMIT"):
            raise LanguageError("RECEIPT_OUTCOME", "scheduled receipt has an invalid terminal outcome")
        success = receipt["outcome"] == "SUCCESS"
        authority = {"execution_completed": success, "verified_compilation": False,
                     "scientific_qualification": False, "rsi_eligibility": False}
        if (canonical(receipt["authority"]) != canonical(authority)
                or type(receipt["steps"]) is not int or receipt["steps"] < 0 or type(receipt["trace"]) is not list
                or (success and (receipt["diagnostic"] is not None or type(receipt["value"]) is not dict))
                or (not success and (receipt["value"] is not None or type(receipt["diagnostic"]) is not dict))):
            raise LanguageError("RECEIPT_OUTCOME", "receipt authority, value or diagnostic is inconsistent")
        if successful and receipt["outcome"] != "SUCCESS":
            raise LanguageError("CACHE_POISON", "only successful receipts may be cached")

    def _restore(self, checkpoint):
        if type(checkpoint) is bytes:
            if len(checkpoint) > self.scheduler_limits.max_checkpoint_bytes:
                raise LanguageError("CHECKPOINT_RESOURCE_LIMIT", "checkpoint exceeds its byte budget")
            checkpoint = decode_json(checkpoint)
        if type(checkpoint) is not dict:
            raise LanguageError("CHECKPOINT_FORMAT", "checkpoint must be a mapping or encoded JSON bytes")
        if len(canonical(checkpoint)) > self.scheduler_limits.max_checkpoint_bytes:
            raise LanguageError("CHECKPOINT_RESOURCE_LIMIT", "checkpoint exceeds its byte budget")
        required = {"format", "plan", "results", "attempts", "trace", "outcome", "identity"}
        if set(checkpoint) != required or checkpoint.get("format") != CHECKPOINT_FORMAT:
            raise LanguageError("CHECKPOINT_FORMAT", "compiled schedule checkpoint fields differ")
        body = {key: value for key, value in checkpoint.items() if key != "identity"}
        if digest(body) != checkpoint["identity"]:
            raise LanguageError("CHECKPOINT_IDENTITY", "checkpoint content identity differs")
        if canonical(checkpoint["plan"]) != canonical(_plain(self.plan)):
            raise LanguageError("STALE_CHECKPOINT",
                                "checkpoint plan, execution purpose, environment, inputs, limits, or schedule differs")
        if type(checkpoint["attempts"]) is not list or type(checkpoint["trace"]) is not list:
            raise LanguageError("CHECKPOINT_FIELDS", "checkpoint attempts and trace must be arrays")
        if type(checkpoint["results"]) is not dict or set(checkpoint["results"]) != set(self._by_name):
            raise LanguageError("CHECKPOINT_FIELDS", "checkpoint task results differ from the current plan")
        latest, successes = {}, set()
        for sequence, attempt in enumerate(checkpoint["attempts"], 1):
            if type(attempt) is not dict or "identity" not in attempt:
                raise LanguageError("CHECKPOINT_ATTEMPT", "checkpoint attempt is malformed")
            attempt_body = {key: value for key, value in attempt.items() if key != "identity"}
            if digest(attempt_body) != attempt["identity"]:
                raise LanguageError("CHECKPOINT_ATTEMPT", "checkpoint attempt identity differs")
            name = attempt.get("task")
            if (type(name) is not str or name not in self._by_name or type(attempt.get("sequence")) is not int
                    or attempt["sequence"] != sequence):
                raise LanguageError("CHECKPOINT_ATTEMPT", "checkpoint attempt order or task differs")
            task = self._by_name[name]
            if attempt.get("task_identity") != task.identity:
                raise LanguageError("STALE_CHECKPOINT", "checkpoint attempt task identity differs")
            if type(attempt.get("attempt")) is not int or attempt["attempt"] != latest.get(name, {}).get("attempt", 0) + 1:
                raise LanguageError("CHECKPOINT_ATTEMPT", "checkpoint per-task attempt numbering differs")
            if name in successes or not set(task.dependencies) <= successes:
                raise LanguageError("CHECKPOINT_ATTEMPT", "a retry followed success or a dependency had not succeeded")
            if attempt.get("origin") not in ("EXECUTED", "CACHE"):
                raise LanguageError("CHECKPOINT_ATTEMPT", "checkpoint attempt origin is invalid")
            if attempt.get("status") not in ("SUCCESS", "FAILED", "RESOURCE_LIMIT"):
                raise LanguageError("CHECKPOINT_ATTEMPT", "checkpoint attempt outcome is invalid")
            if attempt.get("execution_key") != self._execution_key(task):
                raise LanguageError("STALE_CHECKPOINT", "checkpoint attempt execution key differs")
            if attempt.get("receipt") is not None:
                self._validate_receipt(task, attempt["receipt"], successful=attempt["origin"] == "CACHE")
                if (attempt["status"] != attempt["receipt"]["outcome"]
                        or attempt.get("diagnostic") != attempt["receipt"]["diagnostic"]):
                    raise LanguageError("CHECKPOINT_ATTEMPT", "checkpoint attempt and receipt outcomes or diagnostics differ")
            elif attempt["origin"] == "CACHE" or attempt["status"] != "FAILED" or type(attempt.get("diagnostic")) is not dict:
                raise LanguageError("CHECKPOINT_ATTEMPT", "checkpoint attempt lacks its required receipt")
            latest[name] = attempt
            if attempt["status"] == "SUCCESS":
                successes.add(name)
        for name, result in checkpoint["results"].items():
            if type(result) is not dict or result.get("task") != name or set(result) != set(self._pending(self._by_name[name])):
                raise LanguageError("CHECKPOINT_RESULT", "checkpoint result is malformed")
            task = self._by_name[name]
            if result.get("task_identity") != task.identity:
                raise LanguageError("STALE_CHECKPOINT", "checkpoint result task identity differs")
            status = result.get("status")
            if status not in ("SUCCESS", "FAILED", "RESOURCE_LIMIT", "CANCELLED", "NOT_STARTED", "PENDING"):
                raise LanguageError("CHECKPOINT_RESULT", "checkpoint result outcome is invalid")
            if result.get("receipt") is not None:
                self._validate_receipt(task, result["receipt"])
                if status != result["receipt"]["outcome"] or result.get("value") != result["receipt"].get("value"):
                    raise LanguageError("CHECKPOINT_RESULT", "checkpoint result and receipt differ")
            if (status == "SUCCESS") != (name in successes):
                raise LanguageError("CHECKPOINT_RESULT", "checkpoint success and retained attempt history differ")
            if result["attempt"] is not None:
                last = latest.get(name, {})
                if (type(result["attempt"]) is not int or result["attempt"] != last.get("attempt")
                        or status != last.get("status") or result["receipt"] != last.get("receipt")
                        or result["diagnostic"] != last.get("diagnostic")
                        or (result["origin"] != last.get("origin") and not (status == "SUCCESS" and result["origin"] == "CHECKPOINT"))
                        or (result["receipt"] is None and result["value"] is not None)):
                    raise LanguageError("CHECKPOINT_RESULT", "checkpoint result does not match its retained last attempt")
            elif (status in ("SUCCESS", "FAILED") or any(result[key] is not None for key in ("receipt", "origin", "value"))
                  or (status == "PENDING" and checkpoint["attempts"])):
                raise LanguageError("CHECKPOINT_RESULT", "an unattempted checkpoint row cannot supply an execution result")
            if status == "SUCCESS":
                if result.get("receipt") is None or result["receipt"]["outcome"] != "SUCCESS":
                    raise LanguageError("CHECKPOINT_RESULT", "successful checkpoint result lacks a valid receipt")
                resumed = _plain(result)
                resumed["origin"] = "CHECKPOINT"
                self._results[name] = resumed
                self._resumed_names.add(name)
            elif self.purpose == PROOF_REPLAY and status != "PENDING":
                # Ordinary resume retries these rows; replay retains their exact
                # terminal evidence and never turns them into fresh execution.
                self._results[name] = _plain(result)
        self._attempts = _plain(checkpoint["attempts"])
        self._trace = _plain(checkpoint["trace"])
        self._fresh_executions = sum(item["origin"] == "EXECUTED" for item in self._attempts)
        if self._fresh_executions > self.scheduler_limits.max_attempts:
            raise LanguageError("CHECKPOINT_ATTEMPT", "checkpoint exceeds the execution attempt budget")
        if len(self._trace) > self.scheduler_limits.max_trace_events:
            raise LanguageError("STALE_CHECKPOINT", "checkpoint exceeds the current trace budget")
        # A run can exhaust a full trace while recording its final event.
        # This may conservatively limit otherwise successful results.
        declared_outcome = checkpoint["outcome"]
        trace_limited = (declared_outcome == "RESOURCE_LIMIT" and
                         len(self._trace) == self.scheduler_limits.max_trace_events)
        if declared_outcome != self._outcome_for(checkpoint["results"], trace_limited):
            raise LanguageError("CHECKPOINT_RESULT", "checkpoint outcome differs from its retained results")
        # Audit the two independent representations of the execution history.
        # A consistently rehashed result must not erase a failed paid attempt.
        journal = {(row["task"], row["attempt"]): row for row in self._attempts}
        starts, terminal_count = set(), 0
        terminal = {"task_succeeded": "SUCCESS", "task_failed": "FAILED", "task_resource_limited": "RESOURCE_LIMIT"}
        for sequence, event in enumerate(self._trace, 1):
            if (type(event) is not dict or type(event.get("sequence")) is not int
                    or event["sequence"] != sequence or type(event.get("event")) is not str):
                raise LanguageError("CHECKPOINT_TRACE", "checkpoint trace sequence or fields differ")
            tag = event["event"]
            if tag in ("schedule_started", "schedule_finished"):
                if event.get("plan_identity") != self.plan_identity:
                    raise LanguageError("CHECKPOINT_TRACE", "trace refers to another schedule")
                if tag == "schedule_finished":
                    completed_outcome = event.get("outcome")
                    if (completed_outcome not in ("SUCCESS", "FAILED", "RESOURCE_LIMIT", "CANCELLED", "INCOMPLETE")
                            or (sequence == len(self._trace) and not trace_limited
                                and completed_outcome != declared_outcome)):
                        raise LanguageError("CHECKPOINT_TRACE", "trace records a different schedule outcome")
                continue
            name = event.get("task")
            if (type(name) is not str or name not in self._by_name or event.get("task_identity") != self._by_name[name].identity
                    or tag not in (*terminal, "task_started", "task_resumed", "task_cancelled", "task_not_started")):
                raise LanguageError("CHECKPOINT_TRACE", "trace event or task binding differs")
            if tag in ("task_cancelled", "task_not_started") or (tag == "task_resource_limited" and event.get("attempt") is None):
                continue
            if type(event.get("attempt")) is not int:
                raise LanguageError("CHECKPOINT_TRACE", "trace has no matching attempt number")
            key = (name, event["attempt"])
            row = journal.get(key)
            if row is None:
                raise LanguageError("CHECKPOINT_TRACE", "trace refers to an absent attempt")
            if tag == "task_started":
                if key in starts or row["sequence"] <= terminal_count or event.get("execution_key") != row["execution_key"]:
                    raise LanguageError("CHECKPOINT_TRACE", "trace start differs from retained attempt")
                starts.add(key)
            elif tag == "task_resumed":
                if (row["sequence"] > terminal_count or row["status"] != "SUCCESS"
                        or event.get("receipt_identity") != row["receipt"]["identity"]):
                    raise LanguageError("CHECKPOINT_TRACE", "trace reuses an unconfirmed receipt")
            else:
                terminal_count += 1
                if (key not in starts or row["sequence"] != terminal_count or terminal[tag] != row["status"]
                        or event.get("origin") != row["origin"] or event.get("diagnostic") != row.get("diagnostic")
                        or event.get("receipt_identity") != (row["receipt"]["identity"] if row["receipt"] else None)):
                    raise LanguageError("CHECKPOINT_TRACE", "trace terminal differs from retained attempt")
                starts.remove(key)
        if starts or terminal_count != len(self._attempts):
            raise LanguageError("CHECKPOINT_TRACE", "trace does not retain every attempt")

    def _emit(self, event, task=None, **details):
        if len(self._trace) >= self.scheduler_limits.max_trace_events:
            self._trace_exhausted = True
            return
        record = {"sequence": len(self._trace) + 1, "event": event, **details}
        if task is not None:
            record.update({"task": task.name, "task_identity": task.identity})
        self._trace.append(record)

    def _next_attempt(self, task):
        return 1 + sum(item["task"] == task.name for item in self._attempts)

    def _record(self, task, receipt, *, origin, diagnostic=None, status=None):
        status = receipt["outcome"] if receipt is not None else status
        number = self._next_attempt(task)
        key = self._execution_key(task)
        result = {
            "task": task.name, "task_identity": task.identity, "status": status,
            "origin": origin, "attempt": number,
            "value": receipt.get("value") if receipt is not None else None,
            "receipt": _plain(receipt), "diagnostic": _plain(diagnostic),
        }
        attempt = {
            "sequence": len(self._attempts) + 1,
            "task": task.name, "task_identity": task.identity, "attempt": number,
            "execution_key": key, "origin": origin, "status": status,
            "receipt": _plain(receipt), "diagnostic": _plain(diagnostic),
        }
        attempt["identity"] = digest(attempt)
        self._attempts.append(attempt)
        self._results[task.name] = result
        event = {"SUCCESS": "task_succeeded", "FAILED": "task_failed",
                 "RESOURCE_LIMIT": "task_resource_limited"}[status]
        self._emit(event, task, attempt=number, origin=origin,
                   receipt_identity=receipt["identity"] if receipt is not None else None,
                   diagnostic=_plain(diagnostic))
        if status == "SUCCESS" and origin == "EXECUTED" and self.cache is not None:
            self.cache.put(key, receipt)
        return status

    def _execute(self, task):
        if self.purpose == PROOF_REPLAY:
            raise LanguageError("PROOF_REPLAY_EXECUTION_FORBIDDEN",
                                "proof replay cannot freshly execute a compiled task")
        return run_compiled(
            task.source, _plain(task.artifact), dependencies=task.module_dependencies,
            # Execute the exact snapshot used as the cache key. A caller-owned
            # enum payload can enclose a mutable container inside a frozen dataclass.
            inputs={name: decode_value(value) for name, value in task.wire_inputs.items()},
            binding=task.binding, limits=self.limits, bindings=self.bindings,
        )

    def _run_wave(self, wave, executor):
        if len(self._trace) + 2 * len(wave) + 1 > self.scheduler_limits.max_trace_events:
            # Never launch work without space for both start and terminal evidence.
            self._trace_exhausted = True
            self._stop_kind = "RESOURCE_LIMIT"
            task = wave[0]
            diagnostic = {"code": "SCHEDULE_TRACE_LIMIT", "message": "insufficient trace budget for this ready round"}
            self._results[task.name] = {**self._pending(task), "status": "RESOURCE_LIMIT", "diagnostic": diagnostic}
            self._emit("task_resource_limited", task, attempt=None, origin=None, diagnostic=diagnostic)
            return False
        keys = {task.name: self._execution_key(task) for task in wave}
        cached = {task.name: self._cached(task, keys[task.name]) for task in wave}
        misses = tuple(task for task in wave if cached[task.name] is None)
        if misses and self._fresh_executions + len(misses) > self.scheduler_limits.max_attempts:
            task = misses[0]
            diagnostic = {"code": "SCHEDULE_ATTEMPT_LIMIT", "message": "schedule execution attempt budget exhausted"}
            self._results[task.name] = {
                **self._pending(task), "status": "RESOURCE_LIMIT", "diagnostic": diagnostic,
            }
            self._emit("task_resource_limited", task, attempt=None, origin=None, diagnostic=diagnostic)
            self._stop_kind = "RESOURCE_LIMIT"
            return False
        for task in wave:
            self._emit("task_started", task, attempt=self._next_attempt(task),
                       execution_key=keys[task.name])
        futures = {task.name: executor.submit(self._execute, task) for task in misses}
        self._fresh_executions += len(misses)
        for task in wave:
            receipt = cached[task.name]
            if receipt is not None:
                self._record(task, receipt, origin="CACHE")
                continue
            try:
                receipt = futures[task.name].result()
            except Exception as error:  # A failed host-trusted call is terminal evidence, not success.
                if isinstance(error, LanguageError):
                    diagnostic = {"code": error.code, "message": error.message}
                else:
                    diagnostic = {"code": "HOST_EXECUTION_FAILED",
                                  "message": f"{type(error).__name__}: {error}"}
                self._record(task, None, origin="EXECUTED", diagnostic=diagnostic, status="FAILED")
            else:
                self._record(task, receipt, origin="EXECUTED", diagnostic=receipt["diagnostic"])
        if any(self._results[task.name]["status"] != "SUCCESS" for task in wave):
            kinds = {self._results[task.name]["status"] for task in wave}
            self._stop_kind = "FAILED" if "FAILED" in kinds else "RESOURCE_LIMIT"
            return False
        return not self._trace_exhausted

    def _mark_pending(self, status, code, message):
        for task in self.tasks:
            if self._results[task.name]["status"] == "PENDING":
                diagnostic = {"code": code, "message": message}
                self._results[task.name] = {
                    **self._pending(task), "status": status, "diagnostic": diagnostic,
                }
                event = "task_cancelled" if status == "CANCELLED" else "task_not_started"
                self._emit(event, task, diagnostic=diagnostic)

    def _outcome(self):
        return self._outcome_for(self._results, self._trace_exhausted)

    @staticmethod
    def _outcome_for(results, trace_limited):
        statuses = {result["status"] for result in results.values()}
        if "FAILED" in statuses:
            return "FAILED"
        if "RESOURCE_LIMIT" in statuses or trace_limited:
            return "RESOURCE_LIMIT"
        if "NOT_STARTED" in statuses:
            return "FAILED"
        if "CANCELLED" in statuses:
            return "CANCELLED"
        if statuses <= {"SUCCESS"}:
            return "SUCCESS"
        return "INCOMPLETE"

    def cancel(self):
        """Request cooperative cancellation before the next ready round."""
        self.cancel_event.set()

    def checkpoint(self):
        """Return an independent, content-identified fresh-resume artifact."""
        checkpoint = {
            "format": CHECKPOINT_FORMAT,
            "plan": _plain(self.plan),
            "results": _plain(self._results),
            "attempts": _plain(self._attempts),
            "trace": _plain(self._trace),
            "outcome": self._outcome(),
        }
        checkpoint["identity"] = digest(checkpoint)
        raw = canonical(checkpoint)
        if len(raw) > self.scheduler_limits.max_checkpoint_bytes:
            raise LanguageError("CHECKPOINT_RESOURCE_LIMIT", "checkpoint exceeds its byte budget")
        return decode_json(raw)

    def run(self):
        self._emit("schedule_started", mode=self.mode, workers=self.workers,
                   purpose=self.purpose, environment_identity=self.environment_identity,
                   resumed=bool(self._resumed_names), plan_identity=self.plan_identity)
        for task in self.tasks:
            if task.name in self._resumed_names:
                self._emit("task_resumed", task, attempt=self._results[task.name]["attempt"],
                           receipt_identity=self._results[task.name]["receipt"]["identity"])
        stopped = self._trace_exhausted
        with ThreadPoolExecutor(max_workers=self.workers, thread_name_prefix="scicert-pure-task") as executor:
            for wave in self._waves:
                wave = tuple(task for task in wave if self._results[task.name]["status"] == "PENDING")
                if not wave:
                    continue
                if stopped:
                    break
                if self.cancel_event.is_set():
                    self._stop_kind = "CANCELLED"
                    break
                if not self._run_wave(wave, executor):
                    stopped = True
                    break
        if self._trace_exhausted and self._stop_kind is None:
            self._stop_kind = "RESOURCE_LIMIT"
        if self._stop_kind == "CANCELLED":
            self._mark_pending("CANCELLED", "CANCEL_REQUESTED", "cancellation requested before task start")
        elif self._stop_kind is not None:
            self._mark_pending("NOT_STARTED", "PRIOR_TASK_UNSUCCESSFUL",
                               "an earlier failure, resource outcome, or scheduler limit prevented task start")
        outcome = self._outcome()
        self._emit("schedule_finished", outcome=outcome, purpose=self.purpose,
                   plan_identity=self.plan_identity)
        outcome = self._outcome()
        checkpoint = self.checkpoint()
        run = {
            "format": RUN_FORMAT,
            "outcome": outcome,
            "plan_identity": self.plan_identity,
            "results": _plain(self._results),
            "attempts": _plain(self._attempts),
            "trace": _plain(self._trace),
            "authority": dict(AUTHORITY),
            "checkpoint": checkpoint,
        }
        run["identity"] = digest(run)
        return run


def schedule_investigation(source, *, dependencies=(), compilation=None, limits=None):
    """Prepare tasks against original source without reading data or claiming a solve."""
    from .compiler import compile_source
    from .dependency_order import canonical_waves

    artifact = (compile_source(source, dependencies) if compilation is None
                else validate_compilation(source, compilation, dependencies))
    graph = artifact.get("investigation")
    if graph is None:
        raise LanguageError("INVESTIGATION_FORM", "select a source investigation")
    limits = SchedulerLimits() if limits is None else limits
    if type(limits) is not SchedulerLimits or len(graph["nodes"]) > limits.max_tasks:
        raise LanguageError("INVESTIGATION_LIMIT", "investigation exceeds task budget")
    edges = {node["identity"]: {edge["identity"] for edge in node["dependencies"]}
             for node in graph["nodes"]}
    waves = canonical_waves(edges)
    if waves != graph["waves"] or len(edges) != len(graph["nodes"]):
        raise LanguageError("INVESTIGATION_GRAPH", "inconsistent dependency plan")
    return {"format": "scicert-investigation-schedule/1", "graph": graph,
            "compilation": artifact["identity"], "waves": waves, "status": "PLANNED",
            "requested_work": graph["roots"], "authorized_reads": [], "execution_established": False}


def budgeted_schedule(tasks, *, ledger, request, measure, **kwargs):
    """Charge one pure compiled schedule as a single tool, including setup and cache hits."""
    from ...campaign.resource_ledger import ResourceLedger
    from ...core.errors import require
    from .compiler import implementation_identity

    require(type(ledger) is ResourceLedger, "RESOURCE_LEDGER")
    ledger.plan.require_tool(request, "scicert.schedule", digest(implementation_identity()))
    admitted = tuple(tasks)
    require(not kwargs.get("bindings") and all(type(task) is CompiledTask for task in admitted),
            "RESOURCE_PURE_SCHEDULE")
    require(request.context == digest([task.export() for task in admitted]), "RESOURCE_CONTEXT_BINDING")

    def execute(_ticket):
        # Construction can elaborate arguments. Reserve before constructing
        # the scheduler as well as before launching its first parallel wave.
        return Scheduler(admitted, **kwargs).run()

    def classify(result):
        return {"SUCCESS": "SUCCESS", "RESOURCE_LIMIT": "EXHAUSTED",
                "CANCELLED": "CANCELLED"}.get(result["outcome"], "FAILED")

    return ledger.dispatch(request, execute, classify=classify, measure=measure)


def classify_scientific_schedule(source, artifact=None, dependencies=()):
    """Bind scientific dependency waves without granting any acquisition or solver effect."""
    from .compiler import compile_source
    from .scientific_study_graph import FORMAT

    compiled = (compile_source(source, dependencies) if artifact is None
                else validate_compilation(source, artifact, dependencies))
    graph = compiled.get("scientific", {})
    if graph.get("format") != FORMAT:
        raise LanguageError("SCI_RSI_PROFILE", "the schedule expects a compiled scientific study")
    nodes = {row["identity"]: row for row in graph["nodes"]}
    edges = {key: [edge["identity"] for edge in row["dependencies"]] for key, row in nodes.items()}
    waves = [list(wave) for wave in dependency_waves(edges)]
    if waves != graph["waves"]:
        raise LanguageError("SCI_RSI_CYCLE", "the scientific graph and scheduler disagree on dependencies")
    result = {
        "format": "scicert-scientific-study-schedule/1",
        "compilation_identity": compiled["identity"],
        "root": graph["study"],
        "waves": waves,
        "nodes": [{
            "identity": key, "name": row["name"], "operation": row["category"], "origin": row["origin"],
            "dependencies": edges[key], "requires": row["effects"], "data_roles": row["effective_roles"],
            "dispatch": "OPEN_AUTHORITY" if row["effects"] != ["pure"] else "SOURCE_ONLY",
        } for key, row in nodes.items()],
        "status": "OPEN",
        "execution_authorized": False,
    }
    return {**result, "identity": digest(result)}


def schedule(tasks, **kwargs):
    """Execute a fresh compiled task schedule."""
    return Scheduler(tasks, **kwargs).run()


def resume(checkpoint, tasks, **kwargs):
    """Freshly validate a checkpoint and retain successes; retry other tasks."""
    return Scheduler(tasks, checkpoint=checkpoint, **kwargs).run()


def encode_checkpoint(checkpoint):
    return canonical(checkpoint)


def decode_checkpoint(raw):
    checkpoint = decode_json(raw)
    if type(checkpoint) is not dict or checkpoint.get("format") != CHECKPOINT_FORMAT:
        raise LanguageError("CHECKPOINT_FORMAT", "expected a compiled schedule checkpoint")
    return checkpoint


__all__ = [
    "AUTHORITY", "AUTHORIZED_PRODUCER_EXECUTION", "BoundedCache", "CHECKPOINT_FORMAT",
    "CompiledTask", "DEFAULT_ENVIRONMENT", "EXECUTION_PURPOSES", "INDEPENDENT_REPLICATION",
    "Limits", "PLAN_FORMAT", "PROOF_REPLAY", "REANALYSIS", "RUN_FORMAT", "Scheduler",
    "SchedulerLimits", "TASK_FORMAT", "Task", "decode_checkpoint", "encode_checkpoint",
    "classify_scientific_schedule", "resume", "schedule",
]
