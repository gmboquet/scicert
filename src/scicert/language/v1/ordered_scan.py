"""Bounded ordered passes over aligned, exact development inputs.

All state and scientific decisions belong to one checked SciCert source.
The host selects consecutive, non-overlapping slices of one immutable input.
A receipt chain establishes correspondence to a replay, not authorization.
"""
from __future__ import annotations

from dataclasses import replace
from hashlib import sha256
from pathlib import Path
import os
import re
import sys

from . import compiler
from .ast import LanguageError
from .checker import check
from .runtime import EnumValue, RecordValue
from .types import INTEGER, Type

FORMAT = "scicert-ordered-scan/1"
CHECKPOINTED = "scicert-ordered-scan/2"
CHECKPOINT = "scicert-ordered-scan-checkpoint/1"
MAX_CHECKPOINT_BYTES = 2048
MAX_COLUMNS = 64
MAX_BLOCKS = 4096
MAX_STEPS = 256_000_000
MAX_RECEIPT_BYTES = 2_000_000_000
CONTROLS = {"scan_offset": INTEGER, "scan_length": INTEGER, "scan_pass": INTEGER,
            "scan_state": Type("Scan")}


def _require(ok, code, message):
    if not ok:
        raise LanguageError(code, message)


def _pin(raw):
    return "sha256:" + sha256(raw).hexdigest()


def _contract(checked):
    """Only an ordinary exact, pure module with an explicit public transition type."""
    ok = (all(checked.input_types.get(k) == t for k, t in CONTROLS.items())
          and checked.binding_types.get("result") == Type("Scan")
          and not checked.foreign_bindings and "Scan" in checked.enums
          and not checked.structure_parameters.get("Scan"))
    _require(ok, "SCAN_INTERFACE", "declare the four scan controls and a Scan result")
    cases = checked.enums["Scan"]
    _require({name: len(payload) for name, payload in cases.items()} ==
             {"Start": 0, "More": 1, "Again": 1, "Done": 1, "Refuse": 1},
             "SCAN_INTERFACE", "Scan needs Start and one payload each for More, Again, Done and Refuse")


def _columns(raw, names, checked):
    """Decode once. A selected record field never erases its siblings."""
    wire = compiler.decode_json(raw)
    _require(type(wire) is dict and set(wire) == set(checked.input_types) - set(CONTROLS),
             "SCAN_INPUTS", "supply all non-control inputs once by their declared names")
    _require(type(names) in (tuple, list) and 1 <= len(names) <= MAX_COLUMNS
             and all(type(n) is str and re.fullmatch(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)?", n, re.ASCII)
                     for n in names) and len(set(names)) == len(names),
             "SCAN_COLUMNS", "choose distinct top-level arrays or one-level nominal record fields")
    values = {name: compiler.decode_value(value) for name, value in wire.items()}
    selected = {}
    lengths = set()
    for path in names:
        key, _, field = path.partition(".")
        entry = values.get(key)
        if field:
            _require(isinstance(entry, RecordValue) and field in entry.fields,
                     "SCAN_COLUMNS", f"unknown record field {path}")
            entry = entry.fields[field]
        _require(type(entry) is tuple and entry, "SCAN_COLUMNS", f"expected a nonempty array at {path}")
        lengths.add(len(entry))
        selected.setdefault(key, []).append(field)
    _require(len(lengths) == 1, "SCAN_ALIGNMENT", "all selected arrays must have equal length")
    return values, selected, lengths.pop()


def _slice(values, selected, start, stop):
    current = dict(values)
    for k, fields in selected.items():
        x = values[k]
        if fields == [""]:
            current[k] = x[start:stop]
        else:
            changes = {f: x.fields[f][start:stop] for f in fields}
            current[k] = replace(x, fields={**x.fields, **changes})
    return current


class _Archive:
    """An interrupted directory is never considered a successful publication."""

    def __init__(self, directory, expected):
        self.root = Path(directory)
        self.expected = expected
        self.review = expected is not None
        self.files = set()
        if self.review:
            _require(self.root.is_dir() and not self.root.is_symlink(),
                     "SCAN_ARCHIVE", "select an existing original scan directory")
            doc = compiler.decode_json(self._read("manifest.json"))
            _require(type(doc) is dict and doc.get("identity") == expected and
                     compiler.digest({k: v for k, v in doc.items() if k != "identity"}) == expected,
                     "SCAN_ARCHIVE", "manifest differs from the independently selected identity")
        else:
            try:
                self.root.mkdir(mode=0o700, parents=True, exist_ok=False)
            except FileExistsError:
                raise LanguageError("OUTPUT_EXISTS", "choose a new private scan directory") from None

    def _read(self, name):
        path = self.root / name
        _require(path.is_file() and not path.is_symlink(), "SCAN_ARCHIVE", f"missing regular file {name}")
        with path.open("rb") as stream:
            return stream.read(compiler.MAX_WIRE_BYTES + 1)

    def bind(self, name, raw):
        _require(name not in self.files, "SCAN_ARCHIVE", "repeated receipt path")
        self.files.add(name)
        if self.review:
            _require(self._read(name) == raw, "SCAN_MISMATCH", f"reconstructed {name} differs from original")
        else:
            from .cli import write_bytes_new
            write_bytes_new(self.root / name, raw)

    def close(self, manifest):
        if self.review:
            _require(manifest["identity"] == self.expected, "SCAN_MISMATCH",
                     "reconstructed manifest differs from the selected identity")
        self.bind("manifest.json", compiler.canonical(manifest))
        pending = self.files.copy()
        for path in self.root.iterdir():
            _require(path.name in pending, "SCAN_ARCHIVE", "unrecorded file in ordered scan")
            pending.remove(path.name)
        _require(not pending, "SCAN_ARCHIVE", "missing ordered scan files")


def _checkpoint_name(count):
    return f"checkpoint-{count:06d}.json"


def _inventory(root):
    _require(root.is_dir() and not root.is_symlink(), "SCAN_ARCHIVE", "select a private scan directory")
    names = set()
    # One receipt and one checkpoint per block, checkpoint zero, compiled
    # source, request, optional plan and transformation, and final manifest.
    with os.scandir(root) as entries:
        for entry in entries:
            _require(len(names) < 2 * MAX_BLOCKS + 6 and entry.is_file(follow_symlinks=False),
                     "SCAN_ARCHIVE", "unexpected or nonregular scan evidence")
            names.add(entry.name)
    return names


def _latest(root, names):
    indices = {int(match[1]) for name in names
               if (match := re.fullmatch(r"checkpoint-([0-9]{6})[.]json", name))}
    _require(indices and max(indices) <= MAX_BLOCKS and len(indices) == max(indices) + 1,
             "SCAN_CHECKPOINT", "select a contiguous scan checkpoint chain beginning at zero")
    count = max(indices)
    with (root / _checkpoint_name(count)).open("rb") as stream:
        raw = stream.read(MAX_CHECKPOINT_BYTES + 1)
    _require(len(raw) <= MAX_CHECKPOINT_BYTES, "SCAN_CHECKPOINT", "oversized checkpoint")
    doc = compiler.decode_json(raw)
    _require(type(doc) is dict and doc.get("format") == CHECKPOINT
             and type(doc.get("blocks")) is int and doc["blocks"] == count
             and compiler.digest({k: v for k, v in doc.items() if k != "identity"}) == doc.get("identity")
             and compiler.canonical(doc) == raw, "SCAN_CHECKPOINT", "invalid checkpoint head")
    return count, doc["identity"]


def latest_scan_checkpoint(directory):
    """Locate a candidate head. Only reconstruction can establish its correspondence."""
    root = Path(directory)
    return _latest(root, _inventory(root))[1]


class _ScanArchive(_Archive):
    """Append only after the entire independently selected prefix matches."""

    def __init__(self, directory, expected, checkpointed, resume, max_blocks, accounting):
        self.head = None
        self.checkpoint_bytes = 0
        self.accounting = accounting
        self.pins = {}
        self.selected = resume
        self.prefix = None
        self.orphan = None
        self.remaining = set()
        if resume is not None:
            self.root = Path(directory)
            self.review = False
            self.expected = None
            self.files = set()
            self.remaining = _inventory(self.root)
            _require("manifest.json" not in self.remaining, "SCAN_CHECKPOINT",
                     "a published scan must be reviewed using the selected manifest")
            self.prefix, head = _latest(self.root, self.remaining)
            _require(head == resume and self.prefix <= max_blocks, "SCAN_CHECKPOINT",
                     "select the latest committed scan checkpoint and its original limits")
            # An interruption may leave one complete receipt without its
            # checkpoint. It must match a freshly calculated transition.
            name = f"block-{self.prefix:06d}.json"
            if name in self.remaining:
                self.orphan = name
            self.checkpointed = True
        else:
            super().__init__(directory, expected)
            self.checkpointed = checkpointed
            if self.review:
                request = compiler.decode_json(self._read("request.json"))
                _require(type(request) is dict and request.get("format") in (FORMAT, CHECKPOINTED),
                         "SCAN_ARCHIVE", "unknown scan request format")
                if checkpointed:
                    _require(request["format"] == CHECKPOINTED, "SCAN_CHECKPOINT",
                             "the selected scan has no checkpoint chain")
                self.checkpointed = request["format"] == CHECKPOINTED

    def bind(self, name, raw):
        if self.prefix is not None or name == self.orphan:
            _require(name in self.remaining, "SCAN_ARCHIVE", f"missing original scan evidence {name}")
            _require(self._read(name) == raw, "SCAN_MISMATCH", f"reconstructed {name} differs from original")
            self.remaining.remove(name)
            self.files.add(name)
            if name == self.orphan:
                self.orphan = None
        else:
            _require(not self.remaining, "SCAN_ARCHIVE", "unmatched evidence in the prior scan")
            super().bind(name, raw)
            if self.checkpointed and not self.review:
                # Flush and read back the new directory entry before any
                # checkpoint or manifest can depend on its contents.
                fd = os.open(self.root, os.O_RDONLY | getattr(os, "O_DIRECTORY", 0))
                try:
                    os.fsync(fd)
                finally:
                    os.close(fd)
                _require(self._read(name) == raw, "SCAN_MISMATCH", f"published scan file differs at {name}")
        if self.checkpointed:
            self.pins[name] = _pin(raw)

    def record_work(self, name, receipt, size):
        if self.accounting is not None:
            replaying = self.review or self.prefix is not None or name == self.orphan
            counts = self.accounting["reconstructed" if replaying else "executed"]
            counts["blocks"] += 1
            counts["steps"] += receipt["steps"]
            counts["trace_events"] += len(receipt["trace"])
            counts["receipt_bytes"] += size

    def checkpoint(self, request, request_pin, count, last, steps, events, used):
        if not self.checkpointed:
            return
        # Each last link commits to the preceding link and the complete
        # receipt, including pass, exact state, source and remaining limits.
        doc = dict(format=CHECKPOINT, request=request_pin, previous=self.head, blocks=count, last=last,
                   steps=steps, trace_events=events, receipt_bytes=used,
                   remaining={"blocks": request["max_blocks"] - count,
                              "steps": max(0, request["max_steps"] - steps),
                              "receipt_bytes": request["receipt_byte_limit"] - used},
                   execution_completed=False)
        self.head = doc["identity"] = compiler.digest(doc)
        raw = compiler.canonical(doc)
        _require(len(raw) <= MAX_CHECKPOINT_BYTES, "SCAN_CHECKPOINT", "checkpoint metadata exceeds its limit")
        self.bind(_checkpoint_name(count), raw)
        self.checkpoint_bytes += len(raw)
        if count == self.prefix:
            _require(self.head == self.selected, "SCAN_CHECKPOINT", "the selected checkpoint changed")
            _require(self.remaining == ({self.orphan} if self.orphan else set()),
                     "SCAN_ARCHIVE", "unexpected files beyond the selected checkpoint")
            self.prefix = None

    def _intact(self):
        _require(_inventory(self.root) == self.files, "SCAN_ARCHIVE", "scan file set changed")
        for name, expected in self.pins.items():
            _require(_pin(self._read(name)) == expected, "SCAN_MISMATCH", f"changed scan file {name}")

    def close(self, manifest):
        if self.checkpointed:
            _require(self.prefix is None and not self.remaining, "SCAN_CHECKPOINT",
                     "checkpoint or receipt beyond the final transition")
            compiler._unchanged_implementation()
            if not self.review:
                self._intact()
        super().close(manifest)
        if self.checkpointed:
            self._intact()


def ordered_scan(source, raw_inputs, *, inputs_sha256, columns, width, max_blocks,
                 max_steps, directory, dependencies=(), expected_manifest=None,
                 tensor_plan=None, tensor_plan_sha256=None, documents=None,
                 inquiry_plan=None, inquiry_plan_sha256=None, procedures=None,
                 calibration_plan=None, calibration_plan_sha256=None,
                 checkpointed=False, resume=None, accounting=None):
    """Run or reconstruct an ordered scan, retaining exact per-block receipts.

    All host-selected limits are cumulative. Individual interpreters retain
    their original hard ceilings. No partial state is a completed answer.

    Use checkpointed=True on a new directory. Supply resume with the
    independently selected latest checkpoint digest to reconstruct a prefix
    before appending. An optional empty accounting dict receives separate
    reconstruction and new work counters outside the scientific manifest.
    """
    _require(type(checkpointed) is bool and (resume is None or (
             expected_manifest is None and type(resume) is str and re.fullmatch("sha256:[0-9a-f]{64}", resume))),
             "SCAN_CHECKPOINT", "choose a new scan, one resume identity or a manifest review")
    if accounting is not None:
        _require(type(accounting) is dict and not accounting, "SCAN_BUDGET", "supply a fresh accounting dict")
        for role in ("executed", "reconstructed"):
            accounting[role] = dict(blocks=0, steps=0, trace_events=0, receipt_bytes=0)
    binding = None
    learning = any(x is not None for x in (inquiry_plan, inquiry_plan_sha256, procedures))
    calibration = calibration_plan is not None or calibration_plan_sha256 is not None
    if learning or calibration:
        _require(learning != calibration, "SCAN_INPUTS", "select one inquiry phase")
        _require(raw_inputs is None and tensor_plan is None and tensor_plan_sha256 is None and
                 type(columns) in (tuple, list) and list(columns) == ["entries"] and width == 1,
                 "SCAN_INPUTS", "use one complete original inquiry account per block")
        if calibration:
            from .calibration_history import bind_calibration
            raw_inputs, binding = bind_calibration(calibration_plan, calibration_plan_sha256, documents)
        else:
            from .inquiry_history import bind_history
            raw_inputs, binding = bind_history(inquiry_plan, inquiry_plan_sha256, documents, procedures)
    elif tensor_plan is not None or tensor_plan_sha256 is not None or documents is not None:
        from .tensor_input import bind_tensors
        _require(raw_inputs is None, "SCAN_INPUTS", "choose a wire or a tensor plan")
        raw_inputs, binding = bind_tensors(tensor_plan, tensor_plan_sha256, documents)
        _require(type(columns) in (list, tuple) and all(type(k) is str for k in columns)
                 and set(columns) == {binding["input"] + "." + key for key in binding["rows"]},
                 "SCAN_COLUMNS", "slice every tensor row exactly once")

    _require(type(raw_inputs) is bytes and len(raw_inputs) <= compiler.MAX_WIRE_BYTES and
             type(inputs_sha256) is str and _pin(raw_inputs) == inputs_sha256,
             "SCAN_IDENTITY", "select the exact original input bytes by sha256 digest")
    for name, value, ceiling in (("width", width, 65536), ("max_blocks", max_blocks, MAX_BLOCKS),
                                 ("max_steps", max_steps, MAX_STEPS)):
        _require(type(value) is int and 1 <= value <= ceiling, "SCAN_BUDGET",
                 f"{name} must be a positive integer at most {ceiling}")
    dependencies = tuple(dependencies)
    compiled = compiler.compile_source(source, dependencies)
    machine, compiled, registry = compiler._validated_program(source, compiled, dependencies, None)
    checked = check(machine)
    _contract(checked)
    values, selected, n = _columns(raw_inputs, columns, checked)
    store = _ScanArchive(directory, expected_manifest, checkpointed, resume, max_blocks, accounting)
    store.bind("compiled.json", compiler.canonical(compiled))
    request = dict(format=FORMAT, source=compiled["source_sha256"], compiled=compiled["identity"],
                   inputs_sha256=inputs_sha256, columns=sorted(columns), length=n, width=width,
                   max_blocks=max_blocks, max_steps=max_steps, receipt_byte_limit=MAX_RECEIPT_BYTES,
                   ceilings=dict(compiler.CEILINGS))
    if store.checkpointed:
        request.update(format=CHECKPOINTED, checkpoint_byte_limit=MAX_CHECKPOINT_BYTES,
                       environment={"implementation": compiler.digest(compiled["implementation"]),
                                    "module_lock": compiler.digest(compiled["lock"]),
                                    "python": [sys.implementation.name, *sys.version_info[:3]],
                                    "recursion_limit": sys.getrecursionlimit(),
                                    "record_budget": compiler.execution_refusal.budget()})
    if binding is not None:
        if calibration:
            store.bind("calibration-plan.json", calibration_plan)
        elif learning:
            store.bind("inquiry-plan.json", inquiry_plan)
        else:
            store.bind("tensor-plan.json", tensor_plan)
        store.bind("transformation.json", compiler.canonical(binding))
        request["transformation"] = binding["identity"]
    previous = request_pin = compiler.digest(request)
    store.bind("request.json", compiler.canonical(request))
    store.checkpoint(request, request_pin, 0, previous, 0, 0, 0)
    state = EnumValue("Scan", "Start")
    offset = epoch = steps = events = used = 0
    blocks = []
    result = diagnostic = None
    outcome = "BUDGET_EXHAUSTED"
    while len(blocks) < max_blocks and steps < max_steps:
        # Reserve one full ordinary receipt. Never start a block that may
        # need more evidence space than remains in the run.
        if used + compiler.MAX_WIRE_BYTES > MAX_RECEIPT_BYTES:
            diagnostic = {"code": "SCAN_STORAGE_LIMIT"}
            break
        stop = min(offset + width, n)
        inputs = _slice(values, selected, offset, stop)
        inputs.update(scan_offset=offset, scan_length=n, scan_pass=epoch, scan_state=state)
        limits = dict(compiler.CEILINGS)
        limits["max_steps"] = min(limits["max_steps"], max_steps - steps)
        compiler._unchanged_implementation()
        receipt = compiler._execution_receipt(machine, compiled, inputs, "result", limits, registry,
                                              checked=checked)
        raw = compiler.canonical(receipt)
        filename = f"block-{len(blocks):06d}.json"
        store.record_work(filename, receipt, len(raw))
        store.bind(filename, raw)
        used += len(raw)
        steps += receipt["steps"]
        events += len(receipt["trace"])
        entry = {"pass": epoch, "offset": offset, "stop": stop, "previous": previous,
                 "file": filename, "receipt": receipt["identity"], "sha256": _pin(raw),
                 "steps": receipt["steps"], "events": len(receipt["trace"])}
        if receipt["format"] == compiler.execution_refusal.FORMAT:
            entry["attempted_events"] = receipt["work"]["attempted_events"]
            entry["observed_events"] = receipt["work"]["observed_events"]
        previous = compiler.digest(entry)
        blocks.append(entry)
        store.checkpoint(request, request_pin, len(blocks), previous, steps, events, used)
        if receipt["outcome"] != "SUCCESS":
            outcome, diagnostic = receipt["outcome"], receipt["diagnostic"]
            break
        state = compiler.decode_value(receipt["value"])
        _require(isinstance(state, EnumValue) and state.enum_name == "Scan",
                 "SCAN_INTERFACE", "the transition did not return Scan")
        if state.case == "Refuse":
            outcome = "SOURCE_REFUSED"
            diagnostic = {"code": "SCAN_REFUSED", "file": filename}
            break
        if stop < n and state.case == "More":
            offset = stop
        elif stop == n and state.case == "Again":
            offset = 0
            epoch += 1
        elif stop == n and state.case == "Done":
            outcome, result = "SUCCESS", receipt["value"]
            break
        else:
            outcome = "INVALID_TRANSITION"
            diagnostic = {"code": "SCAN_TRANSITION", "case": state.case, "file": filename}
            break
    if outcome == "BUDGET_EXHAUSTED" and diagnostic is None:
        diagnostic = {"code": "SCAN_BLOCK_LIMIT" if len(blocks) >= max_blocks else "SCAN_STEP_LIMIT"}
    manifest = dict(request=request, blocks=blocks, last=previous, outcome=outcome,
                    value=result, diagnostic=diagnostic, steps=steps, trace_events=events,
                    receipt_bytes=used, authority={"execution_completed": outcome == "SUCCESS",
                    "verified_compilation": False, "scientific_qualification": False,
                    "input_authentication": False, "rsi_eligibility": False})
    if store.checkpointed:
        manifest.update(last_checkpoint=store.head, checkpoint_bytes=store.checkpoint_bytes)
    manifest["identity"] = compiler.digest(manifest)
    store.close(manifest)
    return manifest
