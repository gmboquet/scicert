"""Immutable graph-step evidence, independent of the scientific calculation.

The caller binds the source, implementation, exact admitted inputs and contract
in subject. The caller re-derives events from the beginning on every invocation,
including resume and replay. Only hashes and counts survive in memory mode.
An earlier record cannot authorize a read, restore a state or set a counter.
"""
from __future__ import annotations

from hashlib import sha256
from pathlib import Path

from . import compiler as c
from .ast import LanguageError
from .segmented_trace import (
    MAX_ARCHIVE_BYTES, _MAX_SEGMENTS, _Journal, _index, _pin, _seal, _selected,
)


FORMAT = "scicert-graph-trace/1"
REQUEST = "scicert-graph-trace-request/1"
CHECKPOINT = "scicert-graph-trace-checkpoint/1"
MAX_EVENTS = 100_000_000
MAX_EVENT_BYTES = 1_048_576
_MANIFEST_RESERVE = 4096


def _authority():
    return {"input_access": False, "execution_authorized": False, "scientific_qualification": False,
            "verified_compilation": False, "proof_established": False, "rsi_eligibility": False}


class Paused(Exception):
    """The last published checkpoint is complete. Start a new trace to resume."""

    def __init__(self, checkpoint):
        self.checkpoint = checkpoint
        super().__init__("Graph trace paused at " + checkpoint["identity"])


def _require(ok, reason):
    if not ok:
        raise LanguageError("GRAPH_TRACE_ARCHIVE", reason)


def _bound(ok, reason):
    if not ok:
        raise LanguageError("GRAPH_TRACE_RESOURCE_LIMIT", reason)


def _archive_call(fn, *args):
    try:
        return fn(*args)
    except LanguageError as error:
        raise LanguageError("GRAPH_TRACE_ARCHIVE", error.message) from error


def _open(directory, request, resume, expected):
    # Share the pure execution journal's inventory, byte-for-byte binding,
    # exclusive publication, fsync and final integrity checks. Graph step
    # events have a different schema from interpreter events.
    root = Path(directory)
    journal = _Journal(root, request["segment_size"], resume, expected, None, {})
    if resume is None and expected is None:
        try:
            root.mkdir(mode=0o700, parents=True, exist_ok=False)
        except FileExistsError:
            raise LanguageError("OUTPUT_EXISTS", "Select a new graph archive or a pinned checkpoint") from None
    else:
        journal.existing, journal.prefix, complete = _archive_call(_index, root)
        _require(complete == (expected is not None),
                 "Replay requires a complete trace. Resume requires an incomplete trace")
        if complete:
            selected = _archive_call(_selected, root, "manifest.json", FORMAT)
            _require(selected["identity"] == expected, "The selected graph manifest differs")
        elif journal.prefix:
            name = f"checkpoint-{journal.prefix - 1:06d}.json"
            selected = _archive_call(_selected, root, name, CHECKPOINT)
            _require(selected["identity"] == resume, "Select the last committed graph checkpoint")
        else:
            _require(resume == request["identity"], "Select the exact initial graph request")
    _archive_call(journal._bind, "request.json", c.canonical(request))
    return journal


class Trace:
    """One deterministic event stream. A pause interval counts newly committed segments.

    Supply expected_manifest for a read-only reconstruction of the completed
    trace, or resume for an interrupted prefix. Both require the original
    directory and independently retained digest. Without a directory this
    retains no event payloads and cannot be paused.
    """

    def __init__(self, subject, *, directory=None, resume=None, expected_manifest=None,
                 pause_after=None, segment_size=32):
        _require(_pin(subject) and type(segment_size) is int and 1 <= segment_size <= _MAX_SEGMENTS,
                 "Supply an exact graph subject and a bounded positive segment size")
        _require(pause_after is None or type(pause_after) is int and 1 <= pause_after <= _MAX_SEGMENTS,
                 "Pause after a positive number of new segments")
        _require((resume is None or _pin(resume)) and (expected_manifest is None or
                 _pin(expected_manifest) and resume is None and pause_after is None),
                 "Select a single checkpoint or a read-only manifest digest")
        _require(directory is not None or resume is None and expected_manifest is None and pause_after is None,
                 "Pause, resume and replay require an explicit directory")
        self._subject, self._width, self._pause = subject, segment_size, pause_after
        self._hash = sha256(b"scicert-graph-events/1\0" + subject.encode("ascii"))
        self._events = self._work = self._buffer_bytes = 0
        self._reconstructed = {"events": 0, "work": 0}
        self._closed = False
        self._buffer = []
        self._journal = self._checkpoint = self._request = None
        if directory is not None:
            request = _seal(format=REQUEST, subject=subject, segment_size=segment_size,
                            max_events=MAX_EVENTS, max_event_bytes=MAX_EVENT_BYTES,
                            max_segments=_MAX_SEGMENTS, max_archive_bytes=MAX_ARCHIVE_BYTES,
                            max_record_bytes=c.MAX_WIRE_BYTES, events=0, work=0, authority=_authority())
            _bound(len(c.canonical(request)) + _MANIFEST_RESERVE <= MAX_ARCHIVE_BYTES,
                   "Insufficient space for graph request and terminal evidence")
            self._journal = _open(directory, request, resume, expected_manifest)
            self._checkpoint = request
            self._request = request["identity"]

    @property
    def checkpoint(self):
        """Latest locally reproduced checkpoint, or the initial request before the first segment."""
        if self._checkpoint is not None:
            return {**self._checkpoint, "authority": _authority()}
        return None

    @property
    def accounting(self):
        """Separate prefix reconstruction from new work without changing the scientific identity."""
        return {"reconstructed": dict(self._reconstructed),
                "executed": {"events": self._events - self._reconstructed["events"],
                             "work": self._work - self._reconstructed["work"]}}

    def _digest(self):
        return "sha256:" + self._hash.hexdigest()

    def append(self, event):
        """Consume an exact JSON step with its positive, cumulative work counter."""
        _require(not self._closed, "A paused, failed or finished graph trace is closed")
        self._closed = True  # A caller cannot suppress an event failure and then report success.
        _require(type(event) is dict and type(event.get("work")) is int
                 and 0 < event["work"] and event["work"] >= self._work,
                 "Each graph event must carry nondecreasing cumulative work")
        _bound(self._events < MAX_EVENTS, "Graph event count exceeded")
        try:
            raw = c.canonical(event)
        except LanguageError as error:
            if error.code == "ARTIFACT_RESOURCE_LIMIT":
                raise LanguageError("GRAPH_TRACE_RESOURCE_LIMIT", "Graph event exceeds wire limits") from error
            raise
        _bound(len(raw) <= MAX_EVENT_BYTES, "Graph event exceeds the event byte ceiling")
        if self._journal is not None:
            if self._buffer and self._buffer_bytes + len(raw) + 32 > c.MAX_WIRE_BYTES:
                self._flush()
            # Snapshot original canonical bytes, never a caller-owned mutable dictionary.
            self._buffer.append(raw)
            self._buffer_bytes += len(raw) + 1
        self._hash.update(len(raw).to_bytes(8, "big"))
        self._hash.update(raw)
        self._events += 1
        self._work = event["work"]
        if len(self._buffer) >= self._width:
            self._flush()
        self._closed = False

    def _flush(self):
        if not self._buffer:
            return
        journal = self._journal
        ordinal = journal.count
        _bound(ordinal < _MAX_SEGMENTS, "Graph segment count exceeded")
        _require(journal.expected is None or ordinal < journal.prefix,
                 "Reconstruction produced extra graph events")
        # A segment contains an ordered list of canonical JSON originals. Its
        # complete byte string, count and position are sealed in the checkpoint.
        raw = b'{"events":[' + b",".join(self._buffer) + b"]}"
        checkpoint = _seal(
            format=CHECKPOINT, subject=self._subject, request=self._request, ordinal=ordinal,
            previous=self._checkpoint["identity"], segment_sha256="sha256:" + sha256(raw).hexdigest(),
            start=self._events - len(self._buffer), events=self._events, work=self._work,
            trace_sha256=self._digest(), bytes_before_checkpoint=journal.used + len(raw),
            outcome="PAUSED", authority=_authority(),
        )
        encoded = c.canonical(checkpoint)
        _bound(journal.used + len(raw) + len(encoded) + _MANIFEST_RESERVE <= MAX_ARCHIVE_BYTES,
               "Graph trace exceeds archive budget")
        segment_name = f"segment-{ordinal:06d}.json"
        _archive_call(journal._bind, segment_name, raw)
        _archive_call(journal._bind, f"checkpoint-{ordinal:06d}.json", encoded)
        journal.count += 1
        self._checkpoint = checkpoint
        self._buffer.clear()
        self._buffer_bytes = 0
        if journal.count == journal.prefix and journal.resume is not None:
            _require(checkpoint["identity"] == journal.resume, "Reconstructed checkpoint differs")
        if segment_name in journal.existing:
            self._reconstructed = {"events": self._events, "work": self._work}
        if self._pause is not None and journal.count == journal.prefix + self._pause:
            _archive_call(journal._intact)
            raise Paused(self.checkpoint)

    def finish(self, outcome, result_identity):
        """Bind the exact terminal graph result. Failure or pause cannot issue a completed manifest."""
        _require(not self._closed, "A paused, failed or finished graph trace is closed")
        self._closed = True
        _require(type(outcome) is str and outcome in ("CONDITIONAL", "INCONCLUSIVE", "REFUSED")
                 and _pin(result_identity), "Select a scientific disposition and exact result identity")
        _require(self._events or outcome == "REFUSED", "A completed calculation needs its graph events")
        self._flush()
        journal = self._journal
        manifest = _seal(
            format=FORMAT, subject=self._subject, outcome=outcome, result_identity=result_identity,
            events=self._events, work=self._work, trace_sha256=self._digest(), request=self._request,
            segments=journal.count if journal else 0, bytes_before_manifest=journal.used if journal else 0,
            last_checkpoint=self._checkpoint["identity"] if self._checkpoint else None,
            authority=_authority(),
        )
        if journal is not None:
            _require(journal.count >= journal.prefix and
                     journal.existing - {"manifest.json"} <= journal.files.keys(),
                     "Reconstruction stopped before the last graph event")
            if journal.expected is not None:
                _require(manifest["identity"] == journal.expected, "Terminal graph result differs from selected manifest")
            else:
                _archive_call(journal._intact)
            raw = c.canonical(manifest)
            _bound(len(raw) <= _MANIFEST_RESERVE, "Terminal graph evidence exceeds reserved bytes")
            _archive_call(journal._bind, "manifest.json", raw)
            _archive_call(journal._intact)
        return manifest
