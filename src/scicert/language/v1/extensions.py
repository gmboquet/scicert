"""Versioned host boundary for scientific application checkers.

A host supplies trusted installed code and a separately selected policy. A
source description cannot import code, select a file path or enlarge this
policy. In-process callbacks must be trusted by the embedding application.
"""
from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
import re
from types import MappingProxyType
from typing import Callable, Mapping

from . import compiler
from .ast import LanguageError
from .runtime import encode_value
from .types import Type, matches_value

INTERFACE = "scicert-checker-interface/1"
INVOCATION = "scicert-checker-invocation/1"
SELECTION = "scicert-checker-selection/1"
RECEIPT = "scicert-checker-receipt/1"
MAX_CONTROL = 262_144
MAX_ORIGINAL = 16_000_000
MAX_CONTENT = 64_000_000
MAX_READS = 4096
_NAME = re.compile(r"[a-zA-Z_][a-zA-Z_0-9]{0,127}")
_VERSION = re.compile(r"[0-9]+(?:\.[0-9]+){0,3}")
_SHA = re.compile("sha256:[0-9a-f]{64}")


def _require(condition, code, message):
    if not condition:
        raise LanguageError("EXTENSION_" + code, message)


def _pin(value):
    return type(value) is str and bool(_SHA.fullmatch(value))


def _hash(raw):
    return "sha256:" + sha256(raw).hexdigest()


def _bounded(raw, maximum, role):
    _require(type(raw) is bytes and 0 < len(raw) <= maximum, "SIZE", f"Need bounded bytes for {role}")
    return raw


def _wire(raw, fmt, fields):
    doc = compiler.decode_json(_bounded(raw, MAX_CONTROL, fmt))
    _require(type(doc) is dict and doc.keys() == {"format", *fields}
             and doc["format"] == fmt and compiler.canonical(doc) == raw,
             "FORMAT", f"Expected a canonical {fmt} with exactly the declared fields")
    return doc


def _identifier(value):
    return type(value) is str and bool(_NAME.fullmatch(value))


def _route(operator, version):
    _require(type(operator) is str and 2 <= len(operator.split(".")) <= 8
             and all(_identifier(x) for x in operator.split("."))
             and type(version) is str and _VERSION.fullmatch(version),
             "ROUTE", "Specify a qualified operation and an exact numeric version")
    return operator, version


@dataclass(frozen=True)
class Interface:
    """Trusted operator declarations. A role describes one exact byte original."""
    operator: str
    version: str
    inputs: tuple[tuple[str, Type | str], ...]
    scopes: tuple[str, ...]
    claims: tuple[str, ...]
    reads: tuple[str, ...]

    def descriptor(self):
        _route(self.operator, self.version)
        _require(type(self.inputs) is tuple and len(self.inputs) <= 256
                 and all(type(item) is tuple and len(item) == 2 for item in self.inputs),
                 "SCHEMA", "Declare an ordered input signature")
        fields = []
        for name, expected in self.inputs:
            _require(_identifier(name) and (type(expected) is Type or expected == "sha256"),
                     "SCHEMA", "Use a source type or sha256 for every named parameter")
            fields.append({"name": name, "type": expected.export() if type(expected) is Type else expected})
        _require(len({item["name"] for item in fields}) == len(fields), "SCHEMA", "Repeated parameter")
        for names, minimum in ((self.scopes, 1), (self.claims, 1), (self.reads, 0)):
            _require(type(names) is tuple and minimum <= len(names) <= MAX_READS
                     and all(_identifier(name) for name in names) and len(set(names)) == len(names),
                     "SCHEMA", "Declare distinct scope, claim and evidence role names")
        return dict(format=INTERFACE, operator=self.operator, version=self.version, inputs=fields,
                    scopes=list(self.scopes), claims=list(self.claims), reads=list(self.reads))

    @property
    def identity(self):
        return _hash(_bounded(compiler.canonical(self.descriptor()), MAX_CONTROL, "interface"))


@dataclass(frozen=True)
class Invocation:
    """The extension receives only admitted exact values and declared bytes."""
    operator: str
    version: str
    scope: str
    claim: str
    source_sha256: str
    lock_sha256: str
    inputs: Mapping[str, object]
    originals: Mapping[str, bytes]


@dataclass(frozen=True)
class Finding:
    disposition: str
    evidence: bytes


@dataclass(frozen=True)
class Provider:
    """The host measures the checker and dependencies independently of its answers."""
    interface: Interface
    check: Callable[[Invocation], Finding]


@dataclass(frozen=True)
class Record:
    receipt: bytes
    evidence: bytes


def prepare(operator, version, *, source, lock, scope, claim, inputs, reads):
    """Encode a call from the host's source resolution and evidence commitments.

    A read is a pair of original digest and byte count. Preparing the call
    opens no evidence and grants no access. Supply exact runtime input values.
    """
    _route(operator, version)
    _require(type(source) is bytes and type(lock) is dict and type(inputs) is dict
             and type(reads) is dict and _identifier(scope) and _identifier(claim),
             "FORMAT", "Expected original source bytes, module lock, scope, claim, inputs and reads")
    _require(len(inputs) <= 256 and len(reads) <= MAX_READS and all(_identifier(k) for k in inputs),
             "FORMAT", "Expected bounded named inputs and roles")
    roles = {}
    for role, pin in reads.items():
        _require(_identifier(role) and type(pin) is tuple and len(pin) == 2 and _pin(pin[0])
                 and type(pin[1]) is int and 0 < pin[1] <= MAX_ORIGINAL, "READS",
                 "Select a digest and original byte count per role")
        roles[role] = {"sha256": pin[0], "bytes": pin[1]}
    request = dict(format=INVOCATION, operator=operator, version=version, source_sha256=_hash(source),
                   lock_sha256=compiler.digest(lock), scope=scope, claim=claim,
                   inputs={k: encode_value(v) for k, v in inputs.items()}, reads=roles)
    return _bounded(compiler.canonical(request), MAX_CONTROL, "invocation")


def _inputs(interface, supplied):
    signature = dict(interface.inputs)
    _require(type(supplied) is dict and supplied.keys() == signature.keys(),
             "INPUTS", "Missing or extra scientific inputs")
    checked = {}
    for name, expected in signature.items():
        raw = supplied[name]
        if expected == "sha256":
            # prepare encodes exact string values. Keep the earlier
            # literal digest reader, without rewriting either signed call.
            if type(raw) is dict and raw.keys() == {"kind", "value"} and raw["kind"] == "string":
                raw = raw["value"]
            _require(_pin(raw), "INPUTS", f"Expected an original digest for {name}")
            checked[name] = raw
            continue
        value = compiler.decode_value(raw)
        _require(matches_value(expected, value)
                 and compiler.canonical(encode_value(value)) == compiler.canonical(raw),
                 "INPUTS", f"Expected a canonical {expected} for {name}")
        checked[name] = value
    return MappingProxyType(checked)


def _roster(interface, supplied):
    _require(type(supplied) is dict and supplied.keys() == set(interface.reads),
             "READS", "Missing or unauthorized evidence role")
    roster, seen, total = [], set(), 0
    for role in interface.reads:
        item = supplied[role]
        _require(type(item) is dict and item.keys() == {"sha256", "bytes"} and _pin(item["sha256"])
                 and item["sha256"] not in seen and type(item["bytes"]) is int
                 and 0 < item["bytes"] <= MAX_ORIGINAL, "READS",
                 "Require distinct, bounded originals for all evidence roles")
        seen.add(item["sha256"])
        total += item["bytes"]
        roster.append((role, item["sha256"], item["bytes"]))
    _require(total <= MAX_CONTENT, "SIZE", "Evidence exceeds the total read budget")
    return roster


class ExtensionHost:
    """Install an explicit route table and an independently pinned host selection.

    Selection bytes and their trusted digest come from the embedding host.
    Neither is read from scientific source or supplied by the selected checker.
    No entry point scanning, default checker or network lookup is performed.
    """
    def __init__(self, providers, *, selection: bytes, selected_sha256: str,
                 measure: Callable[[Provider], str]):
        _require(callable(measure), "CHECKER", "The host must supply an independent checker measurement")
        self._measure = measure
        policy = _wire(selection, SELECTION, {"grants"})
        _require(_pin(selected_sha256) and _hash(selection) == selected_sha256,
                 "SELECTION", "Host selection differs from the independent pin")
        routes = {}
        for provider in providers:
            _require(type(provider) is Provider and type(provider.interface) is Interface
                     and callable(provider.check) and len(routes) < 256,
                     "PROVIDER", "Expected a bounded set of installed checker implementations")
            contract = provider.interface
            route = _route(contract.operator, contract.version)
            _require(route not in routes, "PROVIDER", "Ambiguous installed checker")
            routes[route] = (provider, contract.identity)
        grants = {}
        _require(type(policy["grants"]) is list and len(policy["grants"]) <= 1024,
                 "SELECTION", "Expected a bounded host grant list")
        for grant in policy["grants"]:
            _require(type(grant) is dict and grant.keys() == {"invocation_sha256", "interface_sha256",
                     "checker_sha256"} and all(_pin(x) for x in grant.values())
                     and grant["invocation_sha256"] not in grants, "SELECTION",
                     "Each exact invocation needs a single interface and checker selection")
            grants[grant["invocation_sha256"]] = (grant["interface_sha256"], grant["checker_sha256"])
        self._routes = MappingProxyType(routes)
        self._grants = MappingProxyType(grants)
        self._selection = selected_sha256

    def _matches(self, provider, digest):
        measured = self._measure(provider)
        return _pin(measured) and measured == digest

    def _admit(self, request):
        doc = _wire(request, INVOCATION, {"operator", "version", "source_sha256", "lock_sha256",
                                          "scope", "claim", "inputs", "reads"})
        route = _route(doc["operator"], doc["version"])
        _require(route in self._routes, "UNAVAILABLE", "Install the independently selected checker version")
        provider, signature = self._routes[route]
        interface = provider.interface
        _require(_pin(doc["source_sha256"]) and _pin(doc["lock_sha256"]),
                 "SOURCE", "Pin the source and exact import closure")
        _require(_identifier(doc["scope"]) and _identifier(doc["claim"])
                 and doc["scope"] in interface.scopes and doc["claim"] in interface.claims,
                 "SCOPE", "Claim or scope outside the installed contract")
        arguments = _inputs(interface, doc["inputs"])
        roster = _roster(interface, doc["reads"])
        grant = self._grants.get(_hash(request))
        _require(grant is not None and grant[0] == signature and signature == interface.identity,
                 "DENIED", "The host did not select this exact request and interface")
        _require(self._matches(provider, grant[1]), "CHECKER", "Installed checker identity has changed")
        return doc, provider, arguments, roster, grant

    def invoke(self, request: bytes, *, read: Callable[[str], bytes]) -> Record:
        doc, provider, arguments, roster, grant = self._admit(request)
        originals = {}
        for role, digest, size in roster:
            raw = read(digest)
            _require(type(raw) is bytes and len(raw) == size and _hash(raw) == digest,
                     "ORIGINAL", f"Restore the selected original bytes for {role}")
            originals[role] = raw
        call = Invocation(doc["operator"], doc["version"], doc["scope"], doc["claim"],
                          doc["source_sha256"], doc["lock_sha256"], arguments, MappingProxyType(originals))
        _require(self._matches(provider, grant[1]), "CHECKER", "Checker changed while acquiring evidence")
        result = provider.check(call)
        _require(self._matches(provider, grant[1]) and provider.interface.identity == grant[0],
                 "CHECKER", "Checker changed during appraisal")
        _require(type(result) is Finding and type(result.disposition) is str
                 and result.disposition in {"CONSISTENT", "CONTRADICTED", "INCONCLUSIVE", "REFUSED"},
                 "AUTHORITY", "A checker can report a finding only. Keep approval separate")
        evidence = _bounded(result.evidence, MAX_ORIGINAL, "checker evidence")
        return self._record(request, doc, grant, result.disposition, evidence)

    def _record(self, request, doc, grant, disposition, evidence):
        fields = {name: doc[name] for name in ("operator", "version", "scope", "claim",
                                               "source_sha256", "lock_sha256")}
        receipt = dict(format=RECEIPT, selection_sha256=self._selection, invocation_sha256=_hash(request),
                       interface_sha256=grant[0], checker_sha256=grant[1], **fields,
                       consumed=doc["reads"], disposition=disposition, evidence_sha256=_hash(evidence),
                       authority={"native_proof": False, "verified_compilation": False,
                                  "empirical_qualification": False, "intended_use": False, "rsi_eligibility": False})
        return Record(compiler.canonical(receipt), evidence)

    def replay(self, request: bytes, record: Record, *, read: Callable[[str], bytes]) -> Record:
        _require(type(record) is Record and type(record.receipt) is bytes and type(record.evidence) is bytes,
                 "REPLAY", "Supply original checker evidence and receipt")
        prior = compiler.decode_json(record.receipt)
        _require(type(prior) is dict and prior.get("format") == RECEIPT
                 and prior.get("selection_sha256") == self._selection
                 and prior.get("invocation_sha256") == _hash(_bounded(request, MAX_CONTROL, "invocation"))
                 and prior.get("evidence_sha256") == _hash(_bounded(record.evidence, MAX_ORIGINAL, "evidence")),
                 "REPLAY", "Invocation, selection or original evidence differs from the recorded check")
        doc, _, _, _, grant = self._admit(request)
        disposition = prior.get("disposition")
        _require(disposition in ("CONSISTENT", "CONTRADICTED", "INCONCLUSIVE", "REFUSED")
                 and record == self._record(request, doc, grant, disposition, record.evidence),
                 "REPLAY", "Recorded identity, authority or evidence role differs from the selected check")
        fresh = self.invoke(request, read=read)
        _require(fresh == record, "REPLAY", "Original and reconstructed checker records differ")
        return fresh
