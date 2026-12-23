"""Ordered, replayable trace segments for pure source computations.

The prefix is reconstructed under the original limits. No live interpreter
frames, executable objects or caller-supplied counters are deserialized.
"""
from __future__ import annotations

from hashlib import sha256
import os
from pathlib import Path
import re
import sys

from . import compiler as c
from .ast import LanguageError
from .execution_refusal import budget, fingerprint

FORMAT = "scicert-segmented-execution/1"
CHECKPOINT = "scicert-trace-checkpoint/1"
SEGMENT = "scicert-trace-segment/1"
REQUEST = "scicert-trace-request/1"
MAX_ARCHIVE_BYTES = 2_000_000_000
_MAX_SEGMENTS = 100_000


def _require(ok, reason):
    if not ok:
        raise LanguageError("TRACE_ARCHIVE", reason)


def _pin(pin):
    return type(pin) is str and re.fullmatch("sha256:[0-9a-f]{64}", pin) is not None


def _seal(**body):
    return {**body, "identity": c.digest(body)}


def _read(root, name):
    path = root / name
    _require(not path.is_symlink() and path.is_file(), f"Need regular evidence file {name}")
    with path.open("rb") as stream:
        raw = stream.read(c.MAX_WIRE_BYTES + 1)
    _require(len(raw) <= c.MAX_WIRE_BYTES, f"Oversized evidence file {name}")
    return raw


def _index(root):
    """Permit one fully published segment awaiting its checkpoint."""
    _require(root.is_dir() and not root.is_symlink(), "Select the original trace directory")
    names = set()
    for path in root.iterdir():
        _require(len(names) < 2 * _MAX_SEGMENTS + 2 and not path.is_symlink()
                 and path.is_file() and (path.name in {"request.json", "manifest.json"}
                 or re.fullmatch(r"(segment|checkpoint)-[0-9]{6}\.json", path.name)),
                 "Unexpected or non-regular file in trace directory")
        names.add(path.name)
    n = sum(name.startswith("checkpoint-") for name in names)
    complete = "manifest.json" in names
    expected = {"request.json"}
    if complete:
        expected.add("manifest.json")
    for i in range(n):
        expected.update((f"segment-{i:06d}.json", f"checkpoint-{i:06d}.json"))
    orphan = f"segment-{n:06d}.json"
    _require(n <= _MAX_SEGMENTS and (names == expected or
             (not complete and n < _MAX_SEGMENTS and names == expected | {orphan})),
             "Missing, repeated or nonconsecutive trace evidence")
    return names, n, complete


def _selected(root, name, fmt):
    raw = _read(root, name)
    obj = c.decode_json(raw)
    _require(type(obj) is dict and obj.get("format") == fmt and raw == c.canonical(obj)
             and obj.get("identity") == c.digest({k: v for k, v in obj.items() if k != "identity"}),
             f"Invalid identity or encoding in {name}")
    return obj


def latest_checkpoint(directory):
    """Locate a candidate only. Require independent selection and full prefix replay."""
    root = Path(directory)
    _, n, complete = _index(root)
    _require(not complete, "Manifest already published. Select it for replay")
    return (_selected(root, f"checkpoint-{n-1:06d}.json", CHECKPOINT) if n
            else _selected(root, "request.json", REQUEST))["identity"]


def _remaining(limits, work):
    return {key: max(0, limits[key] - work[counter]) for key, counter in
            (("max_steps", "steps"), ("max_calls", "calls"), ("max_trace_events", "events"))}


class _Pause(Exception):
    pass


class _StoreFailure(Exception):
    """Do not let the interpreter convert an archive failure into a source error."""


class _Oversize(Exception):
    pass


class _Journal:
    def __init__(self, root, width, resume, expected, pause, accounting):
        self.root, self.width = root, width
        self.resume, self.expected, self.pause = resume, expected, pause
        self.accounting = accounting
        self.count = self.events = self.used = self.prefix = self.buffer_bytes = 0
        self.buffer = []
        self.existing = set()
        self.files = {}
        self.work = {"steps": 0, "calls": 0, "events": 0, "attempted_events": 0}

    def start(self, compiled, inputs, binding, limits):
        self.request = _seal(
            format=REQUEST, source_sha256=compiled["source_sha256"],
            compiled_identity=compiled["identity"], module_lock_sha256=fingerprint(compiled["lock"]),
            inputs_sha256=fingerprint(inputs), input_count=len(inputs), binding=binding, limits=limits,
            environment={"implementation": fingerprint(compiled["implementation"]),
                         "backend": compiled["execution_plan"]["backend"],
                         "runtime": sys.implementation.name, "version": list(sys.version_info[:3]),
                         "recursion_limit": sys.getrecursionlimit(), "record_limits": budget()},
            segment_events=self.width, max_archive_bytes=MAX_ARCHIVE_BYTES)
        self.last = self.request["identity"]
        _require(len(c.canonical(self.request)) + c.MAX_WIRE_BYTES <= MAX_ARCHIVE_BYTES,
                 "Insufficient archive budget for request and terminal record")
        if self.resume is None and self.expected is None:
            try:
                self.root.mkdir(parents=True, mode=0o700, exist_ok=False)
            except FileExistsError:
                raise LanguageError("OUTPUT_EXISTS", "Choose a new trace directory or select a checkpoint") from None
        else:
            self.existing, self.prefix, complete = _index(self.root)
            _require(complete == (self.expected is not None),
                     "Replay needs a manifest. Resume needs an incomplete archive")
            if self.resume is not None:
                _require(latest_checkpoint(self.root) == self.resume, "Select the latest committed checkpoint")
            else:
                _require(_selected(self.root, "manifest.json", FORMAT)["identity"] == self.expected,
                         "Manifest differs from the independently selected identity")
        self._bind("request.json", c.canonical(self.request))
        if self.resume is not None and self.prefix == 0:
            _require(self.resume == self.last, "Initial request differs from the checkpoint")

    def _bind(self, name, raw):
        _require(name not in self.files, "Duplicate publication")
        if name not in self.existing:
            _require(self.expected is None and self.count >= self.prefix,
                     "Missing committed trace evidence")
            from .cli import write_bytes_new
            write_bytes_new(self.root / name, raw)
            # Persist the new directory entry before any record can name it.
            fd = os.open(self.root, os.O_RDONLY | getattr(os, "O_DIRECTORY", 0))
            try:
                os.fsync(fd)
            finally:
                os.close(fd)
        _require(_read(self.root, name) == raw, f"Original or reconstructed {name} differs")
        self.files[name] = sha256(raw).digest()
        self.used += len(raw)

    def _intact(self):
        _require({p.name for p in self.root.iterdir()} == set(self.files),
                 "Trace evidence missing or unclaimed")
        for name, digest in self.files.items():
            _require(sha256(_read(self.root, name)).digest() == digest,
                     f"Evidence changed during publication at {name}")

    def append(self, event, steps, calls, attempts):
        event = c._typed_tree(event, {})
        counters = dict(steps=steps, calls=calls, attempted_events=attempts,
                        events=self.events + len(self.buffer) + 1)
        try:
            try:
                size = len(c.canonical(event)) + 1
            except LanguageError as error:
                if error.code != "ARTIFACT_RESOURCE_LIMIT":
                    raise
                self.flush()
                raise _Oversize("event", counters, fingerprint(event)) from None
            if self.buffer and self.buffer_bytes + size > c.MAX_WIRE_BYTES - 1024:
                self.flush()
            self.buffer_bytes += size
            self.buffer.append((event, counters))
            if len(self.buffer) >= self.width:
                self.flush()
        except LanguageError as error:
            raise _StoreFailure(error) from error

    def flush(self):
        if self.buffer:
            pending, self.buffer = self.buffer, []
            self.buffer_bytes = 0
            self._commit(pending)

    def _commit(self, batch):
        i = self.count
        work = batch[-1][1]
        try:
            segment = _seal(format=SEGMENT, request=self.request["identity"], ordinal=i,
                            previous=self.last, start=self.events, stop=work["events"],
                            events=[row[0] for row in batch])
            raw = c.canonical(segment)
        except LanguageError as error:
            if error.code != "ARTIFACT_RESOURCE_LIMIT":
                raise
            if len(batch) == 1:
                raise _Oversize("segment", work, fingerprint(batch[0][0])) from None
            mid = len(batch) // 2
            self._commit(batch[:mid])
            self._commit(batch[mid:])
            return
        checkpoint = _seal(format=CHECKPOINT, request=self.request["identity"], ordinal=i,
                           previous=self.last, segment=segment["identity"], work=work,
                           remaining=_remaining(self.request["limits"], work),
                           bytes_before_checkpoint=self.used + len(raw))
        encoded = c.canonical(checkpoint)
        if self.used + len(raw) + len(encoded) + c.MAX_WIRE_BYTES > MAX_ARCHIVE_BYTES:
            raise _Oversize("archive", work, segment["identity"])
        self._bind(f"segment-{i:06d}.json", raw)
        self._bind(f"checkpoint-{i:06d}.json", encoded)
        self.count += 1
        self.last, self.work, self.events = checkpoint["identity"], work, work["events"]
        if self.count == self.prefix and self.resume is not None:
            _require(self.last == self.resume, "Reconstructed prefix differs from the selected checkpoint")
        if f"segment-{i:06d}.json" in self.existing:
            self.accounting["reconstructed"] = dict(work)
        if self.pause is not None and self.count == self.prefix + self.pause:
            raise _Pause

    def paused(self):
        self._intact()
        return _seal(format="scicert-trace-pause/1", outcome="PAUSED", checkpoint=self.last,
                     trace_events=self.events, steps=self.work["steps"], segments=self.count,
                     remaining=_remaining(self.request["limits"], self.work),
                     authority={"execution_completed": False})

    def finish(self, outcome, value, diagnostic, meter, *, lost=None):
        if lost is None:
            self.flush()
        _require(self.count >= self.prefix and self.existing - {"manifest.json"} <= self.files.keys(),
                 "Reconstruction ended before all original evidence was consumed")
        work = {"steps": meter.get("attempted_steps", 0), "calls": meter.get("attempted_calls", 0),
                "attempted_events": meter.get("attempted_events", 0), "events": self.events}
        if outcome == "SUCCESS":
            _require(work["attempted_events"] == self.events and lost is None,
                     "A successful result requires every event")
        data = dict(format=FORMAT, request=self.request, last=self.last, segments=self.count,
                    trace_events=self.events, steps=work["steps"], work=work, bytes_before_manifest=self.used,
                    remaining=_remaining(self.request["limits"], work),
                    outcome=outcome, diagnostic=diagnostic, value=value, missing_evidence=lost,
                    last_complete_action=meter.get("last_action"),
                    authority={"execution_completed": outcome == "SUCCESS", "verified_compilation": False,
                               "scientific_qualification": False, "rsi_eligibility": False})
        try:
            manifest = _seal(**data)
            raw = c.canonical(manifest)
        except LanguageError as error:
            if error.code != "ARTIFACT_RESOURCE_LIMIT":
                raise
            data.update(outcome="RESOURCE_LIMIT", value=None, diagnostic={"code": "TRACE_MANIFEST_LIMIT"},
                        missing_evidence={"stage": "manifest", "body_sha256": fingerprint(data)})
            data["authority"]["execution_completed"] = False
            manifest = _seal(**data)
            raw = c.canonical(manifest)
        if self.expected is not None:
            _require(self.count == self.prefix and manifest["identity"] == self.expected,
                     "Reconstructed manifest differs from the selected identity")
        else:
            self._intact()
        c._unchanged_implementation()
        self._bind("manifest.json", raw)
        self._intact()
        return manifest


def run_segmented(source, *, directory, dependencies=(), artifact=None, inputs=None, binding="result",
                  limits=None, segment_events=1024, resume=None, expected_manifest=None, pause_after=None,
                  accounting=None):
    """Execute or reproduce a pure source trace, using an immutable ordered journal.

    A pause is measured in newly committed segments. Resuming re-derives the
    prefix before advancing. The optional accounting mapping separates prefix
    reconstruction charges from new work without changing scientific identities.
    """
    _require(type(segment_events) is int and 1 <= segment_events <= _MAX_SEGMENTS,
             "Choose between 1 and 100000 events per segment")
    _require(pause_after is None or (type(pause_after) is int and 1 <= pause_after <= _MAX_SEGMENTS),
             "Choose a positive pause interval within the segment ceiling")
    _require((resume is None or _pin(resume)) and (expected_manifest is None or
             (_pin(expected_manifest) and resume is None and pause_after is None)),
             "Select a single checkpoint for resume or a complete manifest for replay")
    _require(accounting is None or type(accounting) is dict and not accounting and accounting is not inputs,
             "Supply a fresh empty accounting dictionary")
    accounting = {} if accounting is None else accounting
    if artifact is None:
        _, _, compiled, executable = c._prepare(source, dependencies)
        c._require_executable_study(compiled)
    else:
        executable, compiled, _ = c._validated_program(source, artifact, dependencies, None)
    journal = _Journal(Path(directory), segment_events, resume, expected_manifest, pause_after, accounting)
    meter = {}
    accounting["reconstructed"] = dict(journal.work)
    try:
        return c._execution_receipt(executable, compiled, inputs, binding, limits, None,
                                    meter=meter, archive=journal)
    except _Pause:
        c._unchanged_implementation()
        return journal.paused()
    except _StoreFailure as failure:
        raise failure.args[0] from None
    except _Oversize as failure:
        stage, work, commitment = failure.args
        return journal.finish("RESOURCE_LIMIT", None, {"code": "TRACE_STORAGE_LIMIT"}, meter,
                              lost={"stage": stage, "work": work, "content_sha256": commitment})
    finally:
        completed = dict(steps=meter.get("attempted_steps", 0), calls=meter.get("attempted_calls", 0),
                         events=journal.events, attempted_events=meter.get("attempted_events", 0))
        accounting["executed"] = {k: v - accounting["reconstructed"][k] for k, v in completed.items()}
