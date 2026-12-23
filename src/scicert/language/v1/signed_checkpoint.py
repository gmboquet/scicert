"""Authenticated handoff of a scheduler checkpoint between hosts.

The receiving host selects the logical run, original file pins, plan and issuer independently of the
archive. Selecting a newer checkpoint invalidates an older archive for that
selection. An archive never supplies keys, a latest pointer or executable code.
Publish immutable originals first and their discoverable descriptor last.
"""
from collections.abc import Mapping
from dataclasses import dataclass
from itertools import islice
import re

from scicert.core import codec
from scicert.core.budget import Limits as WireLimits
from scicert.core.errors import VerificationError, require
from scicert.core.store import ContentStore
from scicert.evidence.attestations import verify_attestation
from scicert.policy.trust_snapshot import TrustSnapshot

from .ast import export
from .compiler import MAX_WIRE_BYTES, canonical, decode_json, digest, implementation_identity
from .modules import validate_lock
from .runtime import ForeignBinding, Limits
from .scheduler import (
    AUTHORITY, CHECKPOINT_FORMAT, DEFAULT_ENVIRONMENT, PLAN_FORMAT, REANALYSIS, RUN_FORMAT,
    CompiledTask, Scheduler, SchedulerLimits,
)

ARCHIVE = "scicert-signed-scheduler-checkpoint/1"
STATEMENT = "scicert-scheduler-checkpoint-origin/1"
PIN = re.compile(r"sha256:[a-f0-9]{64}")
META = WireLimits(bytes=65_536, depth=16, nodes=1000, string_chars=8192)


def _pin(value):
    require(type(value) is str and PIN.fullmatch(value), "CHECKPOINT_PIN")
    return value


def _fields(value, keys, code):
    require(type(value) is dict and set(value) == set(keys), code)


@dataclass(frozen=True)
class CheckpointSelection:
    """Host-selected logical run ID, original file hashes, plan identity and origin signer.

    Use a distinct run_id (e.g. a host-issued job specification digest) when
    identical deterministic computations represent separately commissioned jobs.
    """

    run_sha256: str
    plan_identity: str
    checkpoint_sha256: str
    signer: str
    run_id: str

    def __post_init__(self):
        for value in (self.run_id, self.run_sha256, self.plan_identity, self.checkpoint_sha256):
            _pin(value)
        require(type(self.signer) is str and self.signer and self.signer == self.signer.strip(), "CHECKPOINT_SIGNER")

    def statement(self):
        """Sign this exact body with purpose 'origin' and subject checkpoint_sha256."""
        return {"format": STATEMENT, "run_id": self.run_id, "run_sha256": self.run_sha256, "plan_identity": self.plan_identity,
                "checkpoint_sha256": self.checkpoint_sha256, "signer": self.signer}


def _fresh(selection, trust, now, max_age):
    require(type(selection) is CheckpointSelection, "CHECKPOINT_HOST_SELECTION")
    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), "STALE_TRUST_SNAPSHOT")
    require(selection.signer in trust.issuers, "UNTRUSTED_ISSUER")


def _refs(attestation):
    _fields(attestation, ("subject","purpose","signer_id","issued_at","payload","signature"), "ATTESTATION_FIELDS")
    for field in ("payload", "signature"):
        ref = attestation[field]
        _fields(ref, ("bytes", "sha256", "media_type"), "ATTACHMENT_FIELDS")
        _pin(ref["sha256"])
        media = "application/json" if field == "payload" else "application/octet-stream"
        require(type(ref["bytes"]) is int and ref["media_type"] == media and
                (0 < ref["bytes"] <= META.bytes if field == "payload" else ref["bytes"] == 64), "ATTACHMENT_LENGTH")
        yield ref


def _verify_signature(selection, envelope, attachments, trust, now, max_age, archive):
    require(envelope["signer_id"] == selection.signer, "CHECKPOINT_SIGNER")
    issuer = trust.issuers[selection.signer]
    reject = {archive, selection.run_id, selection.run_sha256, selection.plan_identity, selection.checkpoint_sha256,
              selection.signer, codec.raw_digest(codec.canonical(envelope)), issuer["public_key"],
              codec.raw_digest(bytes.fromhex(issuer["public_key"]))}
    require(not reject.intersection(trust.withdrawn), "WITHDRAWN_CHECKPOINT")
    body = verify_attestation(envelope, attachments, trust.issuers, subject=selection.checkpoint_sha256,
                              purpose="origin", evaluation_time=now, max_age=max_age, withdrawn=trust.withdrawn)
    require(body == selection.statement(), "CHECKPOINT_SIGNED_STATEMENT")


def _document(raw, pin, fmt):
    require(type(raw) is bytes and len(raw) <= MAX_WIRE_BYTES and codec.raw_digest(raw) == pin, "CHECKPOINT_ORIGINAL_PIN")
    doc = decode_json(raw)
    require(type(doc) is dict and doc.get("format") == fmt and
            doc.get("identity") == digest({k: v for k, v in doc.items() if k != "identity"}), "CHECKPOINT_ORIGINAL_IDENTITY")
    return doc


def _originals(run, checkpoint, selection, trust):
    r = _document(run, selection.run_sha256, RUN_FORMAT)
    c = _document(checkpoint, selection.checkpoint_sha256, CHECKPOINT_FORMAT)
    shared = ("results", "attempts", "trace", "outcome")
    _fields(c, ("format", "identity", "plan", *shared), "CHECKPOINT_ORIGINAL_FIELDS")
    _fields(r, ("format", "identity", "checkpoint", "authority", "plan_identity", *shared), "CHECKPOINT_ORIGINAL_FIELDS")
    p = c["plan"]
    require(type(p) is dict and p.get("format") == PLAN_FORMAT and
            p.get("identity") == r["plan_identity"] == selection.plan_identity ==
            digest({k: v for k, v in p.items() if k != "identity"}), "CHECKPOINT_PLAN_PIN")
    require(canonical(r["authority"]) == canonical(AUTHORITY) and canonical(r["checkpoint"]) == canonical(c)
            and all(canonical(r[k]) == canonical(c[k]) for k in shared), "CHECKPOINT_RUN_BINDING")
    require(type(p.get("tasks")) is list, "CHECKPOINT_PLAN_FIELDS")
    dependencies = {c["identity"], r["identity"]}
    for task in p["tasks"]:
        require(type(task) is dict, "CHECKPOINT_PLAN_FIELDS")
        for k in ("identity", "source_sha256", "compiled_identity", "implementation_identity", "input_identity", "execution_identity"):
            dependencies.add(_pin(task.get(k)))
    require(type(c["attempts"]) is list, "CHECKPOINT_ORIGINAL_FIELDS")
    for attempt in c["attempts"]:
        require(type(attempt) is dict, "CHECKPOINT_ORIGINAL_FIELDS")
        dependencies.update((_pin(attempt.get("identity")), _pin(attempt.get("execution_key"))))
        receipt = attempt.get("receipt")
        if receipt is not None:
            require(type(receipt) is dict and type(receipt.get("lock")) is dict and
                    type(receipt["lock"].get("modules")) is list, "CHECKPOINT_ORIGINAL_FIELDS")
            dependencies.add(_pin(receipt.get("identity")))
            for module in receipt["lock"]["modules"]:
                require(type(module) is dict, "CHECKPOINT_ORIGINAL_FIELDS")
                dependencies.add(_pin(module.get("source_sha256")))
    require(not dependencies.intersection(trust.withdrawn), "WITHDRAWN_CHECKPOINT")
    return c


def _descriptor(selection, envelope):
    return {"format": ARCHIVE, "selection": selection.statement(), "attestation": envelope}


def persist_signed_checkpoint(store, run, checkpoint, *, selection, attestation, attachments, trust, now, max_age):
    """Verify the origin, then durably publish a descriptor for the exact original bytes."""
    _fresh(selection, trust, now, max_age)
    require(isinstance(store, ContentStore) and isinstance(attachments, Mapping), "CHECKPOINT_STORE")
    envelope = codec.decode(codec.canonical(attestation, META), META)
    material = {}
    for ref in _refs(envelope):
        key = ref["sha256"]
        raw = attachments.get(key)
        require(type(raw) is bytes and len(raw) == ref["bytes"], "ATTACHMENT_MISSING")
        material[key] = raw
    descriptor = codec.canonical(_descriptor(selection, envelope), META)
    _verify_signature(selection, envelope, material, trust, now, max_age, codec.raw_digest(descriptor))
    _originals(run, checkpoint, selection, trust)
    for raw in (run, checkpoint, *material.values()):
        store.put_attachment(raw)
    return store.put_attachment(descriptor)


def _read(store, key, limit):
    try:
        return store.get_attachment(_pin(key), max_bytes=limit)
    except FileNotFoundError as error:
        raise VerificationError("CHECKPOINT_ORIGINAL_MISSING", key) from error


def _verified_archive(store, archive, selection, trust, now, max_age):
    _fresh(selection, trust, now, max_age)
    require(isinstance(store, ContentStore), "CHECKPOINT_STORE")
    doc = codec.decode(_read(store, archive, META.bytes), META)
    _fields(doc, ("format", "selection", "attestation"), "CHECKPOINT_ARCHIVE_FIELDS")
    require(doc["format"] == ARCHIVE and doc["selection"] == selection.statement(), "CHECKPOINT_SELECTION_MISMATCH")
    envelope = doc["attestation"]
    material = {ref["sha256"]: _read(store, ref["sha256"], ref["bytes"]) for ref in _refs(envelope)}
    _verify_signature(selection, envelope, material, trust, now, max_age, archive)
    run = _read(store, selection.run_sha256, MAX_WIRE_BYTES)
    raw = _read(store, selection.checkpoint_sha256, MAX_WIRE_BYTES)
    checkpoint = _originals(run, raw, selection, trust)
    receipt = {"format":"scicert-scheduler-restart-authentication/1", "archive": archive,
               "selection": selection.statement(), "trust_snapshot": trust.identity(), "verified_at": now,
               "issued_at": envelope["issued_at"], "origin_attestation": codec.raw_digest(codec.canonical(envelope)),
               "checkpoint_origin_authenticated": True, "scientific_qualification": False, "verified_compilation": False}
    return checkpoint, receipt


def read_signed_checkpoint(store, archive, *, selection, trust, now, max_age):
    """Reopen and authenticate stored originals using the receiver's current trust and pins."""
    checkpoint, receipt = _verified_archive(store, archive, selection, trust, now, max_age)
    return {"authentication": receipt, "checkpoint": checkpoint}


def _preflight_tasks(tasks, plan, bindings, trust):
    # Compare the entire set before scientific argument elaboration could call a
    # host binding in an earlier task. Only data and source syntax are inspected.
    declared = plan["tasks"]
    tasks = tuple(islice(tasks, len(declared) + 1))
    require(len(tasks) == len(declared) and all(type(t) is CompiledTask for t in tasks)
            and canonical([t.export() for t in tasks]) == canonical(declared), "CHECKPOINT_TASK_PLAN")
    implementation = implementation_identity()
    for task in tasks:
        artifact = export(task.artifact)
        require(digest({k: v for k, v in artifact.items() if k != "identity"}) == artifact["identity"]
                and artifact["implementation"] == implementation, "CHECKPOINT_TASK_IMPLEMENTATION")
        validate_lock(task.source, artifact["lock"], task.module_dependencies)
        dependencies = set(artifact["implementation"].values()) | {codec.raw_digest(raw) for raw in task.module_dependencies}
        for name, selected in artifact.get("foreign_bindings", {}).items():
            host = bindings.get(name)
            require(isinstance(host, ForeignBinding) and host.name == name and host.identity == selected["identity"]
                    and host.signature.export() == selected["signature"] and host.signature.args[2] == ("pure",),
                    "CHECKPOINT_FOREIGN_BINDING")
            dependencies.add(host.identity)
        require(not dependencies.intersection(trust.withdrawn), "WITHDRAWN_CHECKPOINT")
    return tasks


def resume_signed_checkpoint(
    store, archive, tasks, *, selection, trust, now, max_age, bindings=None, cancel_event=None,
    environment_identity=DEFAULT_ENVIRONMENT,
):
    """Resume a signed reanalysis with receiver-selected environment and local source originals."""
    checkpoint, receipt = _verified_archive(store, archive, selection, trust, now, max_age)
    plan = checkpoint["plan"]
    execution = plan.get("execution")
    _fields(execution, ("purpose", "environment_identity", "producer_authorization"), "CHECKPOINT_PLAN_FIELDS")
    require(execution["purpose"] == REANALYSIS and execution["producer_authorization"] is None,
            "CHECKPOINT_EXECUTION_PURPOSE")
    require(type(environment_identity) is str and execution["environment_identity"] == environment_identity,
            "CHECKPOINT_RECEIVER_ENVIRONMENT")
    require(environment_identity not in trust.withdrawn | trust.advisories, "WITHDRAWN_CHECKPOINT")
    registry = dict(bindings) if bindings is not None else {}
    tasks = _preflight_tasks(tasks, plan, registry, trust)
    try:
        runtime_limits = Limits(**plan["runtime_limits"])
        scheduler_limits = SchedulerLimits(**plan["scheduler_limits"])
        options = {"mode": plan["schedule"]["mode"], "workers": plan["schedule"]["workers"]}
    except (KeyError, TypeError, ValueError) as error:
        raise VerificationError("CHECKPOINT_PLAN_FIELDS") from error
    require(len(canonical(checkpoint)) <= scheduler_limits.max_checkpoint_bytes, "CHECKPOINT_RESOURCE_LIMIT")
    scheduler = Scheduler(tasks, bindings=registry, limits=runtime_limits, scheduler_limits=scheduler_limits,
                          cancel_event=cancel_event, checkpoint=checkpoint,
                          environment_identity=environment_identity, **options)
    return {"authentication": receipt, "run": scheduler.run()}


__all__ = ["CheckpointSelection", "persist_signed_checkpoint", "read_signed_checkpoint", "resume_signed_checkpoint"]
