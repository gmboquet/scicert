"""Correspondence between archived proposal, probe and request-machine records.

Reconstruct local source identities from the two independently selected originals.
Run no compiler or editor here. Archived compiled identities are commitments to be
replayed with the historical implementation, not independently reproduced results.
"""

from __future__ import annotations

from dataclasses import asdict
import re

from ...core.codec import raw_digest
from .ast import LanguageError
from .compiler import RECEIPT_FORMAT, canonical, digest
from .edits import EditPolicy, Patch, Program, Proposal
from .modules import resolve
from .parser import parse
from .runtime import Limits, encode_value


def _require(condition, reason):
    if not condition:
        raise LanguageError("INQUIRY_PROGRAM", reason)


def _same(actual, expected, reason):
    # Python equality would silently let true replace 1 in a declared label,
    # receipt, or policy. Canonical comparison also rejects non-wire values.
    _require(canonical(actual) == canonical(expected), reason)


def _fields(value, keys, what):
    _require(type(value) is dict and set(value) == set(keys.split()), "unexpected " + what + " fields")


def _pin(value):
    _require(type(value) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", value),
             "expected an original content identity")


def _integer(n, lo=0, hi=2**63 - 1):
    return type(n) is int and lo <= n <= hi


def _site(source, name):
    """Find a literal by its UTF-8 byte span, including when comments repeat it."""
    bindings = [node for node in parse(source).declarations
                if node.kind == "let" and node["name"] == name]
    _require(len(bindings) == 1, "select one " + name + " binding")
    value = bindings[0]["value"]
    a, b = value.span.start, value.span.end
    literal = source[a:b]
    _require(value.kind == "number" and re.fullmatch(rb"[1-9][0-9]{0,18}", literal)
             and _integer(int(literal), 1), "expected a positive integer literal in " + name)
    return source[:a], int(literal), source[b:]


def _policy(setup, probe):
    tags = ("study", "solver" if probe else "self", "panel", "signed-slope",
            "best-strict", "public", "four", "no-feedback", "v1")
    fields = [digest([setup, tag]) for tag in tags]
    return EditPolicy(*fields, ("plan" if probe else "method",), Limits())


class InquiryPrograms:
    """Bind the learning and calibration producers. The caller pins the complete setup and journals."""

    def __init__(self, editor: bytes, solver: bytes, setup: dict, policies: list):
        canonical(setup)
        _fields(setup, "arms budget controls core files python status", "setup")
        arms, files, controls = setup["arms"], setup["files"], setup["controls"]
        _require(setup["status"] == "Exposed development only"
                 and type(arms) is list and arms and all(type(a) is str and a for a in arms)
                 and len(arms) == len(set(arms)) and _integer(setup["budget"], 1)
                 and type(controls) is dict and all(k and _integer(v, 1) for k, v in controls.items())
                 and type(setup["core"]) is str and re.fullmatch(r"[a-f0-9]{40}", setup["core"])
                 and type(setup["python"]) is str and setup["python"], "expected an exposed inquiry setup")
        _require(type(files) is dict and all(files), "expected named source identities")
        for identity in files.values():
            _pin(identity)
        _require(type(editor) is bytes and type(solver) is bytes
                 and files.get("Editor.sci") == raw_digest(editor)
                 and files.get("Request.sci") == raw_digest(solver), "program bytes differ from the setup")
        self._arms = frozenset(arms)
        self._policies = (_policy(setup, False), _policy(setup, True))
        _same(policies, [p.manifest for p in self._policies], "changed self-edit or solver policy")
        self._method = _site(editor, "method")
        self._plan = _site(solver, "plan")
        _require(self._method[1] == self._plan[1], "different initial method and plan")
        self._locks = {}
        self._compiled = {}

    @property
    def initial(self) -> int:
        return self._method[1]

    def _program(self, code, solver, memory=0):
        _require(_integer(code, 1), "expected a positive program code")
        prefix, _, suffix = self._plan if solver else self._method
        source = prefix + str(code).encode("ascii") + suffix
        if solver:
            return Program("solver", source)
        _require(_integer(memory), "expected nonnegative integer editor memory")
        return Program("editor", source, memory=canonical({"memory": memory}))

    def editor(self, code: int, memory: int = 0) -> str:
        return self._program(code, False, memory).identity

    def solver(self, code: int) -> str:
        return self._program(code, True).identity

    def _receipt(self, receipt, program, inputs, value):
        _fields(receipt, "format source_sha256 compiled_identity lock binding inputs limits "
                "outcome value diagnostic trace steps authority identity", "receipt")
        source = raw_digest(program.source)
        if source not in self._locks:
            self._locks[source] = digest(resolve(program.source).lock)
        _require(digest(receipt["lock"]) == self._locks[source], "changed source or module lock")
        compiled = receipt["compiled_identity"]
        _pin(compiled)
        _require(self._compiled.get(source, compiled) == compiled, "inconsistent compiled identity")
        limits = Limits()
        events = receipt["trace"]
        _require(_integer(receipt["steps"], 1, limits.max_steps)
                 and type(events) is list and 0 < len(events) <= limits.max_trace_events,
                 "invalid source execution counters")
        for event in events:
            _require(type(event) is dict and event.get("source_sha256") == source
                     and type(event.get("event")) is str
                     and _integer(event.get("source_start"), 0, len(program.source) - 1),
                     "trace outside the original source")
        _require(events[-1].get("event") == "binding" and events[-1].get("name") == "result",
                 "incomplete result trace")
        expected = dict(format=RECEIPT_FORMAT, source_sha256=source, compiled_identity=compiled,
                        lock=receipt["lock"], binding="result",
                        inputs={k: encode_value(v) for k, v in inputs.items()},
                        limits=asdict(limits), outcome="SUCCESS", value=value, diagnostic=None,
                        trace=events, steps=receipt["steps"],
                        authority=dict(execution_completed=True, verified_compilation=False,
                                       scientific_qualification=False, rsi_eligibility=False))
        _same(receipt, {**expected, "identity": digest(expected)}, "inconsistent execution receipt")
        return compiled

    def proposal(self, row: dict, label: list, parent: int, child: int, probe: bool) -> None:
        """Check one self edit, or the follow-up request emitted by that exact editor."""
        _require(type(probe) is bool and type(label) is list and len(label) == (4 if probe else 3)
                 and type(label[0]) is str and label[0] in self._arms
                 and _integer(label[1], 1) and _integer(label[2])
                 and (not probe or label[3] == "probe"), "unknown learning label")
        if probe:
            _require(parent == child, "the probe must issue the new editor's leading request")
        self._attempt(row, label, parent, 0, child, solver_slot=0 if probe else None)

    def calibration(self, row: dict, label: list, method: int, memory: int, child: int) -> None:
        """Bind a calibration offer to the enrolled producer and the pristine solver."""
        _require(type(label) is list and len(label) == 2 and type(label[0]) is str
                 and label[0] and label[0].strip() == label[0] and _integer(label[1], 0, 3),
                 "unknown calibration label")
        _require(_integer(memory) and (memory == 0 or method == self.initial),
                 "only the original editor can carry calibration memory")
        self._attempt(row, label, method, memory, child, solver_slot=label[1])

    def _attempt(self, row, label, method, memory, child, *, solver_slot):
        canonical(row)
        _fields(row, "label memory inputs attempt details cpu_ns receipt patch", "proposal")
        _same(row["label"], label, "wrong proposal account")
        _require(_integer(row["cpu_ns"]) and _integer(row["memory"]) and row["memory"] == memory,
                 "missing measured effort or changed editor memory")
        x = row["inputs"]
        _fields(x, "slot ordinary hint solver", "proposal input")
        solver = solver_slot is not None
        producer = self._program(method, False, memory)
        result = self._program(child, solver)
        if solver:
            _same(x, dict(solver=True, slot=solver_slot, ordinary=self.initial, hint=0),
                  "changed solver proposal inputs")
            target = self._program(self.initial, True)
        else:
            _require(x["solver"] is False and _integer(x["slot"], 0, 3)
                     and _integer(x["ordinary"], 1) and _integer(x["hint"], -1, 1),
                     "invalid editor inputs")
            target = producer
        policy = self._policies[int(solver)]
        request = digest([label, x, producer.identity, target.identity, policy.identity])
        patch = Patch(target.identity, policy.identity, policy.sites[0], str(child))
        _same(row["patch"], asdict(patch), "wrong patch target, site or replacement")
        inputs = dict(x, memory=memory, edit_target=target.identity, edit_policy=policy.identity)
        fields = {k: encode_value(v) for k, v in dict(asdict(patch), expression=child).items()}
        value = {"kind": "record", "type": "Edit", "fields": fields}
        compiled = self._receipt(row["receipt"], producer, inputs, value)
        # An unchanged attempt has an output patch and no candidate. Its
        # effective child is the original target, including its memory.
        same = result == target
        proposal = Proposal(request, producer.identity, target.identity, policy.identity,
                            canonical(row["receipt"]), patch, None if same else result,
                            "EDIT_UNCHANGED" if same else "PROPOSED")
        _same(row["details"], proposal.manifest, "proposal does not bind this producer and child")
        _require(row["attempt"] == proposal.identity, "wrong proposal identity")
        self._compiled[raw_digest(producer.source)] = compiled

    def machine(self, row: dict) -> None:
        """Bind the three paid-query choices to a single request source and compiled identity."""
        canonical(row)
        _fields(row, "plan solver compiled responses choices cpu_ns", "request machine")
        solver = self._program(row["plan"], True)
        _require(row["solver"] == solver.identity and _integer(row["cpu_ns"]), "wrong request machine")
        # The archive stores the digest of the complete IR (including its
        # identity). Reproducing that file requires the historical compiler.
        _pin(row["compiled"])
        choices, responses = row["choices"], row["responses"]
        _require(type(responses) is list and len(responses) == 3
                 and type(choices) is list and len(choices) == 3
                 and all(_integer(k) for k in choices), "expected three observation choices")
        conditions = ((False, False), (True, False), (True, True))
        compiled = {self._receipt(r, solver, dict(after=a, positive=p), encode_value(k))
                    for r, k, (a, p) in zip(responses, choices, conditions, strict=True)}
        _require(len(compiled) == 1, "request table mixes compiled programs")
        self._compiled[raw_digest(solver.source)] = compiled.pop()
