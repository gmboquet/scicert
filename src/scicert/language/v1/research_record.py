"""Local automatic source and evidence capture for the author and the host.

A private working record can track a negative result. It confers no
authority, never opens references and cannot authenticate its own writer.
"""
from __future__ import annotations

from contextvars import ContextVar
from dataclasses import dataclass
import os
from pathlib import Path
import re
import stat
from time import monotonic_ns, process_time_ns

from .ast import LanguageError, export
from .compiler import MAX_WIRE_BYTES, canonical, decode_json, implementation_identity
from .modules import source_digest, resolve
from .parser import parse
from .source_review import diff_sources

ACTIVE = ContextVar("scicert_private_record", default=None)
FORMAT = "scicert-research-record/1"
PIN = re.compile("sha256:[0-9a-f]{64}")
MAX_EVENTS = 8192
MAX_TOTAL = 128_000_000
ACTION = {"check", "compile", "workflow", "run", "run-compiled", "study", "certify", "ordered-scan", "project-tensors"}


def _need(ok, why):
    if not ok:
        raise LanguageError("RESEARCH_RECORD", why)


def _load(path):
    _need(not path.parent.is_symlink(), "do not follow a linked object directory")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as file:
        _need(stat.S_ISREG(os.fstat(fd).st_mode), "expected a regular record")
        raw = file.read(MAX_WIRE_BYTES + 1)
    _need(len(raw) <= MAX_WIRE_BYTES, "record exceeds wire limit")
    return raw


def _object(path, pin):
    _need(type(pin) is str and PIN.fullmatch(pin), "invalid object reference")
    raw = _load(path / "objects" / pin[7:])
    _need(source_digest(raw) == pin, "object content has changed")
    return raw


def _put(path, raw):
    from .cli import write_bytes_new
    write_bytes_new(path, raw)


def _chain(row):
    return source_digest(canonical(row))


def _labels(doc):
    return {row["symbol"]: row["pin"] for row in doc["events"]}


@dataclass(frozen=True)
class Bundle:
    folder: Path
    manifest: dict

    def resolve(self, symbol):
        pins = _labels(self.manifest)
        _need(symbol in pins, "unbound record name")
        return _object(self.folder, pins[symbol])

    def sources(self):
        return self.resolve("source"), tuple(
            self.resolve(e["symbol"]) for e in self.manifest["events"] if e["kind"] == "dependency")


def load(folder, *, expected=None):
    """Resolve only exact content addresses, never asset paths supplied by a record."""
    folder = Path(folder)
    _need(not folder.is_symlink(), "expected an original private directory")
    doc = decode_json(_load(folder / "manifest.json"))
    _need(type(doc) is dict and doc.get("format") == FORMAT, "unknown record")
    body = {k: v for k, v in doc.items() if k != "identity"}
    _need(doc.get("identity") == _chain(body) and (expected is None or expected == doc["identity"]),
          "record or selected identity changed")
    rows = doc.get("events")
    _need(type(rows) is list and 2 <= len(rows) <= MAX_EVENTS, "invalid event count")
    seen, head, total = set(), None, 0
    for pos, row in enumerate(rows):
        _need(type(row) is dict and set(row) == {"index", "kind", "symbol", "pin", "bytes", "parents", "previous"}
              and type(row["index"]) is int and row["index"] == pos and row["previous"] == head
              and type(row["symbol"]) is str and row["symbol"] not in seen
              and type(row["kind"]) is str and type(row["parents"]) is list
              and all(type(k) is str and k in seen for k in row["parents"]), "broken event ancestry")
        data = _object(folder, row["pin"])
        total += len(data)
        _need(total <= MAX_TOTAL and type(row["bytes"]) is int and len(data) == row["bytes"],
              "record object length or budget changed")
        seen.add(row["symbol"])
        head = _chain(row)
    _need(doc.get("approval") == doc.get("independent_review") == "UNESTABLISHED"
          and all(doc.get(k) is False for k in ("signature_created", "protected_access_granted", "promotion_authorized")),
          "capture cannot declare independent authority")
    _need(head == doc.get("head") and rows[0]["kind"] == "begin" and rows[-1]["kind"] == "terminal",
          "incomplete attempt")
    return Bundle(folder, doc)


# Paths are arrays of original JSON keys and indices. No new interpretation
# of a model's own output as a verifier decision is permitted.
INTEREST = {
    "logical": {"subquestions", "requirements", "assumptions", "obligations", "proof_requests",
                "verification", "step_certificate", "transport_certificate", "conditions"},
    "numerical": {"residual", "residuals", "bounds", "error", "error_bound", "tolerance",
                  "roundoff", "uncertainty", "interval", "coverage", "intervals"},
    "decision": {"decision", "decisions", "verdict", "status", "outcome", "diagnostic", "reasons"},
    "attempt": {"attempt", "attempts", "episodes", "history", "events", "observations", "failures"},
    "cost": {"cost", "costs", "resources", "budget", "budgets", "steps", "spending",
             "attempted_steps", "completed_steps", "attempted_calls", "attempted_events",
             "observed_events", "retained_events"},
    "lineage": {"recomputation", "assets", "original_bindings", "source_lines", "source_map", "source",
                "authority", "execution_plan", "transformations", "evidence_cutoff", "identity"},
}
GROUP = {key: group for group, fields in INTEREST.items() for key in fields}


def _locations(doc):
    found = {k: [] for k in INTEREST}
    todo = [(doc, [])]
    count = 0
    while todo:
        obj, path = todo.pop()
        if type(obj) is dict:
            for k, v in obj.items():
                if k in GROUP:
                    count += 1
                    if count > 4096:
                        return {"locations": found, "truncated": True}
                    found[GROUP[k]].append([*path, k])
                if type(v) in (dict, list):
                    todo.append((v, [*path, k]))
        elif type(obj) is list:
            todo.extend((v, [*path, i]) for i, v in enumerate(obj) if type(v) in (dict, list))
    return {"locations": found, "truncated": False}


def _source_map(raw):
    rows = []
    for node in parse(raw).declarations:
        item = {"name": node.get("name"), "kind": node.get("category", node.kind),
                "span": export(node.span), "members": []}
        for m in node.get("members", ()):
            if not hasattr(m, "kind"):
                continue
            binding = m.get("binding")
            item["members"].append({"name": binding.get("name") if hasattr(binding, "get") else m.get("name"),
                                    "role": m.get("role", m.kind), "span": export(m.span)})
        rows.append(item)
    return {"source": source_digest(raw), "declarations": rows}


class Capture:
    """One private, bounded attempt. An interrupted folder must not be retried in place."""

    def __init__(self, folder, operation, *, previous=None):
        self.folder = Path(folder)
        self.previous = previous
        self.events, self.names, self.objects, self.head = [], {}, set(), None
        self.wall = monotonic_ns()
        self.cpu = process_time_ns()
        self.total = 0
        self.operation = operation
        self.last_receipt = None
        self.roots = {}
        self.folder.mkdir(mode=0o700, exist_ok=False, parents=True)
        (self.folder / "objects").mkdir(mode=0o700)
        first = {"operation": operation, "previous_record": previous.manifest["identity"] if previous else None}
        self.add("begin", canonical(first))
        _put(self.folder / "started.json", canonical(self.events[0]))
        self.add("implementation", canonical(dict(implementation_identity())), symbol="implementation")

    def add(self, kind, raw, *, parents=(), symbol=None, terminal=False):
        pos = len(self.events)
        _need(pos < MAX_EVENTS - (0 if terminal else 1), "too many evidence operations")
        _need(type(raw) is bytes and len(raw) <= MAX_WIRE_BYTES
              and self.total + len(raw) <= MAX_TOTAL - (0 if terminal else 65536), "capture exceeds byte budget")
        sequence = self.roots.get(kind, 0)
        self.roots[kind] = sequence + 1
        name = symbol or f"{kind}/{sequence}"
        _need(name not in self.names and all(k in self.names for k in parents), "ambiguous reference")
        pin = source_digest(raw)
        if pin not in self.objects:
            _put(self.folder / "objects" / pin[7:], raw)
            self.objects.add(pin)
        row = {"index": pos, "symbol": name, "kind": kind, "pin": pin, "bytes": len(raw),
               "parents": list(parents), "previous": self.head}
        self.head = _chain(row)
        self.names[name] = pin
        self.events.append(row)
        self.total += len(raw)
        return name

    def document(self, kind, body, **kwargs):
        return self.add(kind, canonical(body), **kwargs)

    def originals(self, source, deps=()):
        from .author_effort import MEASURING
        deps = tuple(deps)
        if MEASURING.get() is not None:
            MEASURING.get().bind((source, *deps))
        self.add("source", source, symbol="source")
        for raw in deps:
            self.add("dependency", raw)
        location = _source_map(source)
        self.document("source-map", location, parents=("source",), symbol="map")
        duties = []
        for block in location["declarations"]:
            if block["kind"] in {"claim", "validation", "study", "model", "observation", "constraint"}:
                duties.append({"declaration": block["name"], "role": block["kind"], "span": block["span"]})
            for member in block["members"]:
                if member["role"] in {"decision", "assume", "constraint", "evidence", "distinguish",
                                       "revision", "progress", "minimize", "maximize", "model_equation"}:
                    duties.append({"declaration": block["name"], **member})
        self.document("declared-obligations", {"declared": duties, "status": "OPEN",
                      "scope": "authored conditions before checking, no inferred discharge"},
                      parents=("map",), symbol="obligations")
        for row in tuple(self.events):
            if row["kind"] == "dependency":
                self.document("source-map", _source_map(_object(self.folder, row["pin"])), parents=(row["symbol"],))

    def receipt(self, kind, value):
        pin = _chain(value)
        if kind == "result" and self.last_receipt and pin == self.names[self.last_receipt]:
            return self.last_receipt
        binding = self.document(kind, value, parents=tuple(
            e["symbol"] for e in self.events if e["kind"] in {
                "source", "dependency", "input", "asset-origin", "prefix", "request", "implementation",
                "file-origin", "declared-obligations", "applied-lock",
                "resolved", "compiler", "package", "artifact", "original-bindings", "issued"}))
        self.last_receipt = binding
        self.document("index", _locations(value), parents=(binding,))
        return binding

    def _sources(self):
        return Bundle(self.folder, {"events": self.events}).sources()

    def prepare(self):
        if "source" not in self.names:
            return
        source, deps = self._sources()
        origins = tuple(e["symbol"] for e in self.events if e["kind"] in {"source", "dependency"})
        try:
            lock = resolve(source, deps).lock
            self.document("resolved", lock, parents=origins, symbol="lock")
        except LanguageError as err:
            self.document("resolution-open", {"code": err.code, "span": export(err.span)}, parents=origins)
        if self.previous and "source" in _labels(self.previous.manifest):
            old, before = self.previous.sources()
            try:
                change = diff_sources(old, source, before_dependencies=before, after_dependencies=deps, preview=True)
            except LanguageError as err:
                change = {"status": "UNRESOLVED", "code": err.code, "span": export(err.span)}
            self.document("source-diff", change, parents=origins, symbol="diff")

    def finish(self, code, *, failure=None):
        old = _labels(self.previous.manifest) if self.previous else {}
        if "inputs" in self.names and "inputs" in old and "source" in self.names and "source" in old:
            previous_raw = self.previous.resolve("inputs")
            current_raw = _object(self.folder, self.names["inputs"])
            left, left_imports = self.previous.sources()
            right, right_imports = self._sources()
            try:
                delta = diff_sources(left, right, before_dependencies=left_imports, after_dependencies=right_imports,
                                     before_inputs=(previous_raw, decode_json(previous_raw)),
                                     after_inputs=(current_raw, decode_json(current_raw)), preview=True)
            except LanguageError as err:
                delta = {"status": "UNRESOLVED", "code": err.code, "span": export(err.span)}
            self.document("input-diff", delta, parents=("inputs", "source"), symbol="input-diff")
        relevant = {e["symbol"] for e in self.events if e["kind"] not in {"begin", "terminal", "index"}}
        change = {"changed": sorted(k for k in relevant if k in old and self.names[k] != old[k]),
                  "added": sorted(relevant - old.keys()),
                  "removed": sorted(e["symbol"] for e in self.previous.manifest["events"]
                                    if e["kind"] not in {"begin", "terminal", "index"}
                                    and e["symbol"] not in relevant) if self.previous else []}
        self.document("terminal", {"exit_code": code, "exception": failure,
                      "elapsed_ns": monotonic_ns() - self.wall, "process_cpu_ns": process_time_ns() - self.cpu,
                      "cost_scope": "local wall and process CPU through terminal preparation"}, terminal=True,
                      symbol="terminal")
        body = {"format": FORMAT, "head": self.head, "events": self.events, "artifact_changes": change,
                "independent_review": "UNESTABLISHED", "approval": "UNESTABLISHED",
                "signature_created": False, "protected_access_granted": False, "promotion_authorized": False}
        _put(self.folder / "manifest.json", canonical({**body, "identity": _chain(body)}))
        from .author_effort import MEASURING
        meter = MEASURING.get()
        if meter is not None:
            meter.notice("impact", _chain(change))
            meter.notice("evidence" if code == 0 and failure is None else "failed_call", _chain(body))
            meter.attempt("capture", _chain({"operation": self.operation}), _chain(body))


def _append_context(book, *, ledger=None, revisions=None, graph=None):
    if ledger is not None:
        from .campaigns import CampaignLedger
        from ...core.codec import decode
        from .campaigns import CHECKPOINT_LIMITS
        _need(type(ledger) is CampaignLedger, "require the original host campaign ledger")
        raw = ledger.checkpoint()
        snapshot = decode(raw, CHECKPOINT_LIMITS)
        name = book.add("campaign", raw)
        book.document("index", _locations(snapshot), parents=(name,))
        decisions = []
        for event in snapshot["events"]:
            item = event["record"]
            if "decision_id" in item:
                decisions.append({"record": event["record_identity"], "sequence": event["sequence"],
                                  "decision": item["decision_id"], "scope": "as recorded"})
        book.document("attributed-decisions", {"head": snapshot["head"], "records": decisions},
                      parents=(name,))
    if revisions is not None:
        from ...campaign.solver_revisions import SolverRevisions
        _need(type(revisions) is SolverRevisions, "require the original revision ledger")
        book.receipt("revision", revisions.history())
    if graph is not None:
        book.receipt("graph", graph)


def host_record(folder, *, operation, source, dependencies=(), ledger=None, revisions=None,
                previous=None, graph=False):
    """Host adapter for an existing approved operation, called once without retries.

    The operation retains its own permissions and charging policy. Only the
    host can supply a ledger. Even a raised failure retains the live journals.
    """
    _need(ACTIVE.get() is None, "do not nest attempts")
    book = Capture(folder, "host", previous=load(previous) if previous else None)
    tok = ACTIVE.set(book)
    error, value = None, None
    try:
        book.originals(source, tuple(dependencies))
        book.prepare()
        value = operation()
        if value is not None and not graph:
            book.receipt("returned", value)
        return value
    except BaseException as exc:
        error = type(exc).__name__
        raise
    finally:
        ACTIVE.reset(tok)
        try:
            _append_context(book, ledger=ledger, revisions=revisions, graph=value if graph else None)
        except BaseException as exc:
            book.finish(None, failure=type(exc).__name__)
            raise
        book.finish(None, failure=error)


def record_command(options, dispatch):
    """Call an existing author command. Never run a second command to recover evidence."""
    args = options.arguments
    _need(args and args[0] in ACTION and ACTIVE.get() is None,
          "choose check, compile, run, run-compiled, ordered-scan, project-tensors, certify, workflow or study")
    prior = load(options.previous) if options.previous else None
    book = Capture(options.folder, args[0], previous=prior)
    tok = ACTIVE.set(book)
    code, failure = None, None
    try:
        code = dispatch(args)
        return code
    except BaseException as exc:
        failure = type(exc).__name__
        raise
    finally:
        ACTIVE.reset(tok)
        book.finish(code, failure=failure)


def note_originals(raw, dependencies=()):
    book = ACTIVE.get()
    if book is not None and "source" not in book.names:
        book.originals(raw, dependencies)
        book.prepare()


def note_origin(kind, raw, *, slot=None, span=None):
    book = ACTIVE.get()
    if book is not None:
        book.document(kind, {"sha256": source_digest(raw), "bytes": len(raw), "slot": slot,
                            "span": export(span) if span is not None else None},
                      parents=("source",) if "source" in book.names else ())


def note_result(value, kind="result"):
    book = ACTIVE.get()
    if book is not None:
        book.receipt(kind, value)
