"""Bounded terminal records for attempts that cannot publish execution evidence."""
from __future__ import annotations

from hashlib import sha256
import json
import re

from .ast import LanguageError, Span, export


FORMAT = "scicert-source-execution-refusal/1"
RESERVE = 4096
_ENCODING = frozenset(("receipt_body", "receipt_identity"))
_PUBLICATION = frozenset(("cli_encoding", "file_publication", "stdout", "workflow_publication"))
_AUTHORITY = {"execution_completed": False, "verified_compilation": False,
              "scientific_qualification": False, "rsi_eligibility": False}
_FIELDS = {"format", "source_sha256", "compiled_identity", "module_lock_sha256", "inputs_sha256",
           "input_count", "binding", "limits", "record_budget", "outcome", "diagnostic", "failed_stage",
           "execution_outcome", "execution_diagnostic", "execution_identity", "steps", "work", "trace",
           "trace_sha256", "last_recorded_event", "last_complete_action", "authority", "identity"}


def budget():
    from . import compiler
    return {"bytes": compiler.MAX_WIRE_BYTES, "nodes": compiler.MAX_ARTIFACT_NODES,
            "depth": compiler.MAX_ARTIFACT_DEPTH}


def fingerprint(value):
    """Stream exact internal JSON into a digest without allocating a second receipt.

    Only call on the already encoded inputs, lock and trace. This is not an
    alternative serializer for admitting untrusted or oversized documents.
    """
    h = sha256()
    encoder = json.JSONEncoder(sort_keys=True, ensure_ascii=False, allow_nan=False, separators=(",", ":"))
    for piece in encoder.iterencode(value):
        h.update(piece.encode("utf-8"))
    return "sha256:" + h.hexdigest()


def _reject(why):
    raise LanguageError("RECEIPT_FIELDS", why)


def _pin(value):
    return type(value) is str and re.fullmatch("sha256:[0-9a-f]{64}", value) is not None


def _count(value):
    return type(value) is int and value >= 0


def _diagnostic(code, stage):
    return {"code": code, "message": f"Execution evidence unavailable at {stage}. "
            "Keep the original source, modules and inputs for replay.", "span": export(Span())}


def _last(trace):
    if not trace:
        return None
    event = trace[-1]
    return {"index": len(trace) - 1, "event": event["event"][:96], "source_start": event["source_start"],
            "event_sha256": fingerprint(event)}


def terminal(attempt, meter, stage, code="RECEIPT_RESOURCE_LIMIT", *, policy=None):
    from .compiler import canonical, digest

    trace = attempt["trace"]
    steps = attempt["steps"]
    policy = budget() if policy is None else policy
    work = {"attempted_steps": meter.get("attempted_steps", steps),
            "completed_steps": meter.get("completed_steps", min(steps, attempt["limits"]["max_steps"])),
            "attempted_calls": meter.get("attempted_calls", 0),
            "attempted_events": meter.get("attempted_events", len(trace)),
            "observed_events": len(trace), "retained_events": 0}
    # The v1 receipt, its partial identity and its value must never escape
    # as execution evidence when they cannot be serialized together.
    diagnostic = attempt["diagnostic"]
    record = {
        "format": FORMAT, "source_sha256": attempt["source_sha256"],
        "compiled_identity": attempt["compiled_identity"], "module_lock_sha256": fingerprint(attempt["lock"]),
        "inputs_sha256": fingerprint(attempt["inputs"]), "input_count": len(attempt["inputs"]),
        "binding": attempt["binding"], "limits": dict(attempt["limits"]), "record_budget": dict(policy),
        "outcome": "RESOURCE_LIMIT" if code.endswith("RESOURCE_LIMIT") else "FAILED",
        "failed_stage": stage, "diagnostic": _diagnostic(code, stage),
        "execution_outcome": attempt["outcome"],
        "execution_diagnostic": None if diagnostic is None else diagnostic["code"][:96],
        "execution_identity": attempt.get("identity") if stage in _PUBLICATION else None,
        "steps": steps, "work": work, "trace": [], "trace_sha256": fingerprint(trace),
        "last_recorded_event": _last(trace), "last_complete_action": dict(meter["last_action"]) if meter.get("last_action") else None,
        "authority": dict(_AUTHORITY),
    }
    record["identity"] = digest(record)
    if len(canonical(record)) > min(RESERVE, policy["bytes"]):
        raise LanguageError("RECEIPT_RESOURCE_LIMIT", "Insufficient space for terminal execution metadata")
    return record


def publication_failure(receipt, meter, stage, code):
    """Mark a sink failure separately from a rejected receipt. Never retry the write."""
    if receipt["format"] == FORMAT:
        return receipt
    if stage not in _PUBLICATION:
        _reject("Unknown publication stage")
    return terminal(receipt, meter, stage, code)


def validate(record):
    """Check shape and identity only. Fresh replay still needs the original inputs."""
    from .compiler import canonical, digest, _limits

    if type(record) is not dict or set(record) != _FIELDS or record["format"] != FORMAT:
        _reject("Malformed execution refusal")
    if len(canonical(record)) > RESERVE:
        _reject("Execution refusal exceeds the terminal reserve")
    if digest({k: v for k, v in record.items() if k != "identity"}) != record["identity"]:
        raise LanguageError("RECEIPT_IDENTITY", "Refusal content identity does not match")
    stage, policy = record["failed_stage"], record["record_budget"]
    if (type(stage) is not str or stage not in _ENCODING | _PUBLICATION
            or type(policy) is not dict or policy.keys() != budget().keys()
            or not all(type(policy[k]) is int and 0 < policy[k] <= v for k, v in budget().items())
            or len(canonical(record)) > policy["bytes"]):
        _reject("Unknown failure stage or unsupported record budget")
    if (not all(_pin(record[k]) for k in ("source_sha256", "compiled_identity", "module_lock_sha256",
                                        "inputs_sha256", "trace_sha256"))
            or type(record["binding"]) is not str or not re.fullmatch(r"[a-zA-Z_]\w{0,511}", record["binding"], re.ASCII)
            or not _count(record["input_count"]) or not _count(record["steps"])
            or record["trace"] != [] or canonical(record["authority"]) != canonical(_AUTHORITY)):
        _reject("Invalid refusal identity, binding or authority")
    limits = _limits(record["limits"])
    if type(record["limits"]) is not dict:
        _reject("Missing original execution limits")
    diag = record["diagnostic"]
    code = diag.get("code") if type(diag) is dict else None
    allowed = ({"RECEIPT_RESOURCE_LIMIT"} if stage in _ENCODING else
               {"OUTPUT_EXISTS", "IO_ERROR", "OUTPUT_RESOURCE_LIMIT", "ARTIFACT_RESOURCE_LIMIT"})
    if (type(code) is not str or code not in allowed or canonical(diag) != canonical(_diagnostic(code, stage))
            or record["outcome"] != ("RESOURCE_LIMIT" if code.endswith("RESOURCE_LIMIT") else "FAILED")
            or (not _pin(record["execution_identity"]) if stage in _PUBLICATION
                else record["execution_identity"] is not None)):
        _reject("Invalid publication or resource refusal")
    underlying = record["execution_diagnostic"]
    if (record["execution_outcome"] not in ("SUCCESS", "FAILED", "RESOURCE_LIMIT")
            or (underlying is None) != (record["execution_outcome"] == "SUCCESS")
            or underlying is not None and (type(underlying) is not str or len(underlying) > 96)):
        _reject("Inconsistent underlying execution outcome")
    work = record["work"]
    if (type(work) is not dict or set(work) != {"attempted_steps", "completed_steps", "attempted_calls",
                                               "attempted_events", "observed_events", "retained_events"}
            or not all(_count(v) for v in work.values()) or work["retained_events"] != 0
            or work["observed_events"] > min(limits.max_trace_events, work["attempted_events"])
            or work["completed_steps"] != min(limits.max_steps, work["attempted_steps"])
            or record["steps"] != work["attempted_steps"]):
        _reject("Invalid attempt counters")
    last = record["last_recorded_event"]
    action = record["last_complete_action"]
    if action is not None and (
            type(action) is not dict or set(action) != {"kind", "source_start", "source_sha256", "step", "events"}
            or type(action["kind"]) is not str or not 0 < len(action["kind"]) <= 96
            or not _pin(action["source_sha256"]) or not _count(action["source_start"])
            or not _count(action["events"]) or action["events"] > work["observed_events"]
            or not _count(action["step"]) or action["step"] > work["completed_steps"]):
        _reject("Invalid last completed action")
    if work["observed_events"] == 0:
        if last is not None or record["trace_sha256"] != fingerprint([]):
            _reject("Empty trace has no last action")
    elif (type(last) is not dict or set(last) != {"index", "event", "source_start", "event_sha256"}
          or not _count(last["index"]) or last["index"] + 1 != work["observed_events"]
          or not _count(last["source_start"]) or not _pin(last["event_sha256"])
          or type(last["event"]) is not str or not 0 < len(last["event"]) <= 96):
        _reject("Invalid last recorded action")
    return record


def match_originals(record, compiled, encoded_inputs):
    """Refuse changed originals before invoking even a single external binding."""
    if (record["source_sha256"] != compiled["source_sha256"]
            or record["compiled_identity"] != compiled["identity"]
            or record["module_lock_sha256"] != fingerprint(compiled["lock"])
            or record["input_count"] != len(encoded_inputs)
            or record["inputs_sha256"] != fingerprint(encoded_inputs)):
        raise LanguageError("REPLAY_MISMATCH", "Original source, module lock, compiler or typed inputs changed")


def replay(source, receipt, dependencies, inputs, bindings, meter):
    from .compiler import canonical, _execution_receipt, _limits, _prepare, _require_executable_study

    record = validate(receipt)
    if inputs is None and record["input_count"]:
        raise LanguageError("REPLAY_INPUTS_REQUIRED", "Resupply original typed inputs for this refusal")
    _, _, compiled, executable = _prepare(source, dependencies, bindings=bindings)
    _require_executable_study(compiled)
    fresh = _execution_receipt(executable, compiled, inputs, record["binding"], _limits(record["limits"]),
                               bindings, meter=meter, expected_refusal=record)
    if record["failed_stage"] in _PUBLICATION and fresh["format"] != FORMAT:
        # Reconstruct the attempt. Never repeat or attest an external filesystem event.
        fresh = terminal(fresh, meter, record["failed_stage"], record["diagnostic"]["code"],
                         policy=record["record_budget"])
    if canonical(fresh) != canonical(record):
        raise LanguageError("REPLAY_MISMATCH", "Refusal, original execution, trace or resource cost changed")
    return fresh
