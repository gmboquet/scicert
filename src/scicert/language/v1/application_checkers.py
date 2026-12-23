"""Trusted, scoped admission and evidence access for application declarations.

A profile adds literal syntax to a host, never a package selected by source.
An execution needs a separate host selection of code, subject and originals.
"""
from collections.abc import Mapping
from contextlib import contextmanager
from contextvars import ContextVar
from dataclasses import dataclass
from types import MappingProxyType
from typing import Callable

from scicert.core.codec import raw_digest
from .ast import LanguageError


@dataclass(frozen=True)
class Profile:
    name: str
    category: str
    fields: tuple[str, ...]
    format: str
    admit: Callable
    evaluate: Callable
    literal_only: bool = False
    empirical: bool = False
    native: tuple[str, str, str, str] | None = None
    nested_proof: bool = False
    version: str = "1"


@dataclass(frozen=True)
class Selection:
    """The deployment supplies both authenticated grants and the exact call data."""
    policy: bytes
    trusted_digest: str
    calls: tuple[bytes, ...]
    measure: Callable


@dataclass(frozen=True)
class _Session:
    profiles: object
    calls: object
    selection: Selection | None


_session = ContextVar("scicert_scientific_host", default=_Session({}, {}, None))


def _require(condition, message):
    if not condition:
        raise LanguageError("EXTENSION_BINDING", message)


def active():
    return bool(_session.get().profiles)


def profile(name):
    return _session.get().profiles.get(name)


def native(name):
    selected = profile(name)
    return selected is not None and selected.native is not None


@contextmanager
def installed(profiles, *, selection=None):
    """Use only the embedding host's profiles for this operation or task."""
    from . import compiler, extensions, scientific

    table = {}
    for item in profiles:
        _require(type(item) is Profile and extensions._identifier(item.name)
                 and item.category in {"validation", "inference"}
                 and type(item.version) is str and extensions._VERSION.fullmatch(item.version)
                 and type(item.format) is str and 0 < len(item.format) <= 256
                 and type(item.literal_only) is type(item.empirical) is type(item.nested_proof) is bool
                 and (item.native is None or (type(item.native) is tuple and len(item.native) == 4
                      and all(extensions._identifier(key) for key in item.native)))
                 and (not item.nested_proof or item.native is not None)
                 and item.name not in scientific.CONSTRUCTORS and item.name not in table
                 and type(item.fields) is tuple and len(item.fields) <= 256
                 and all(extensions._identifier(k) and k != "format" for k in item.fields)
                 and len(set(item.fields)) == len(item.fields)
                 and callable(item.admit) and callable(item.evaluate) and len(table) < 256,
                 "Install one unambiguous application declaration per new constructor")
        table[item.name] = item
    calls = {}
    if selection is not None:
        _require(type(selection) is Selection and callable(selection.measure)
                 and type(selection.calls) is tuple and 0 < len(selection.calls) <= 1024,
                 "Use the independently selected invocations and checker measurement")
        for raw in selection.calls:
            doc = compiler.decode_json(extensions._bounded(raw, extensions.MAX_CONTROL, "invocation"))
            _require(type(doc) is dict and type(doc.get("inputs")) is dict, "Malformed selected invocation")
            value = doc["inputs"].get("binding_sha256")
            if type(value) is dict:
                value = value.get("value")
            key = (doc.get("source_sha256"), value)
            _require(all(map(extensions._pin, key)) and key not in calls, "Ambiguous selected declaration")
            calls[key] = raw
    token = _session.set(_Session(MappingProxyType(table), MappingProxyType(calls), selection))
    try:
        yield
    finally:
        _session.reset(token)


def _target(binding):
    from .compiler import digest

    return digest(dict(name=binding.name, profile=binding.profile, category=binding.category,
                       value=binding.value, module_lock_sha256=binding.module_lock_sha256))


def _backend(backend):
    from .api import _selected_workflow_kernel
    value = _selected_workflow_kernel(backend)
    _require(backend is None or value is not None, "Supply a separately selected native installation")
    return value


def _lock(binding, backend):
    return {"module_lock_sha256": binding.module_lock_sha256, "backend": _backend(backend)}


def _interface(item, roles):
    from .extensions import Interface

    return Interface("application." + item.name, item.version, (("binding_sha256", "sha256"),),
                     (item.category,), ("conditional",), tuple(sorted(roles)))


def plan(source, binding, *, reads, proof_backend=None):
    """Return the call and interface for independent selection. Open nothing."""
    from . import compiler, extensions

    item = profile(binding.profile)
    _require(item is not None and item.category == binding.category
             and item.version == binding.application_version
             and type(source) is bytes and raw_digest(source) == binding.language_source_sha256,
             "Select the exact source and installed declaration before planning")
    call = extensions.prepare("application." + item.name, item.version, source=source, lock=_lock(binding, proof_backend),
                              scope=item.category, claim="conditional",
                              inputs={"binding_sha256": _target(binding)}, reads=reads)
    contract = _interface(item, reads)
    extensions._roster(contract, compiler.decode_json(call)["reads"])
    return call, contract


def _disposition(status):
    return {"REJECTED": "CONTRADICTED", "OUTSIDE_TOLERANCE": "CONTRADICTED",
            "WITHIN_TOLERANCE": "CONSISTENT", "LOCAL_DECISION_VERIFIED": "CONSISTENT",
            "REFUSED": "REFUSED"}.get(status, "INCONCLUSIVE")


def _admit(binding, backend):
    from . import compiler, extensions

    session = _session.get()
    selected = session.selection
    item = profile(binding.profile)
    key = (binding.language_source_sha256, _target(binding))
    _require(item is not None and item.version == binding.application_version
             and item.format == binding.value.get("format") and selected is not None and key in session.calls,
             "The host must select this exact scientific declaration before opening any evidence")
    call = session.calls[key]
    doc = compiler.decode_json(call)
    _require(doc.get("lock_sha256") == compiler.digest(_lock(binding, backend))
             and type(doc.get("reads")) is dict and item.category == binding.category,
             "Module lock, claim or proof installation changed")
    _require(backend is None or item.native is not None and "request" in doc["reads"],
             "Only a native declaration with a selected request accepts a proof installation")
    contract = _interface(item, doc["reads"])

    def check(invocation):
        # No ambient attachment mapping is reachable from the checker call.
        request = invocation.originals.get("request")
        attachments = {raw_digest(data): data for role, data in invocation.originals.items() if role != "request"}
        result = item.evaluate(binding, attachments, request, backend)
        # The control envelope cannot be replaced with a provider's claims.
        # Preserve negative or explicitly unresolved flags from older result formats.
        _require(type(result) is dict and all(type(key) is str for key in result)
                 and type(result.get("status")) is str
                 and not {"authority", "language_binding", "checker_build", "extension_receipt",
                          "approval", "approved", "approved_by", "verified_compilation",
                          "promotion_authorized", "independent_improvement", "eligible_for_training",
                          "rsi_eligibility", "native_proof_established", "empirical_qualification_established",
                          "physical_qualification_established"} & result.keys()
                 and result["status"].upper() not in {"APPROVED", "PROMOTED", "QUALIFIED", "CERTIFIED"}
                 and all(value is False or value == "NOT_ESTABLISHED" for key, value in result.items()
                         if key.endswith(("_qualification", "_qualification_established", "_authorized",
                                          "_eligibility_established", "_approval_established"))),
                 "Application checkers may report conditional evidence only")
        sign = _disposition(result["status"])
        from .api import _scientific_wire
        return extensions.Finding(sign, compiler.canonical(_scientific_wire(result)))

    service = extensions.ExtensionHost([extensions.Provider(contract, check)], selection=selected.policy,
                                       selected_sha256=selected.trusted_digest, measure=selected.measure)
    service._admit(call)
    return service, call, doc["reads"]


class Originals(Mapping):
    """Declared, host-controlled originals. Indexing is disabled until admission."""

    def __init__(self, rows, reader, *, kind):
        from . import extensions

        self._rows = {key: dict(row) for key, row in rows.items()}
        self._reader = reader
        self._kind = kind
        self._cache = {}
        self._admitted = False
        _require(kind in {"request", "asset-origin"} and callable(reader)
                 and len(rows) <= extensions.MAX_READS
                 and all(type(key) is str and extensions._pin(row.get("sha256"))
                         and type(row.get("bytes")) is int and 0 < row["bytes"] <= extensions.MAX_ORIGINAL
                         and (kind == "request" or row["sha256"] == key) for key, row in self._rows.items())
                 and sum(row["bytes"] for row in self._rows.values()) <= extensions.MAX_CONTENT,
                 "Supply a bounded host roster of original identities and lengths")

    @property
    def identities(self):
        return {k: row["sha256"] for k, row in self._rows.items()}

    def __len__(self):
        return len(self._rows)

    def __iter__(self):
        return iter(self._rows)

    def __contains__(self, key):
        return key in self._rows

    def __getitem__(self, key):
        row = self._rows[key]
        _require(self._admitted, "Select all bindings before accessing evidence")
        if key not in self._cache:
            from .research_record import note_origin

            raw = self._reader(row["path"], row["bytes"])
            _require(type(raw) is bytes and len(raw) == row["bytes"] and raw_digest(raw) == row["sha256"],
                     "Original differs from the independently selected length or identity")
            self._cache[key] = raw
            note_origin(self._kind, raw, slot=key)
        return self._cache[key]

    def _match(self, kind, required):
        _require(self._kind == kind and self.identities == {k: v["sha256"] for k, v in required.items()}
                 and all(self._rows[k]["bytes"] == v["bytes"] for k, v in required.items()),
                 "Selected original roles differ from the scientific request")


def originals(bindings, attachments, backend, requests):
    """Reject the whole input selection before indexing any byte in the store."""
    from . import extensions, scientific

    selected = [item for item in bindings if item.application_version is not None]
    if not selected:
        return scientific._attachments(attachments)
    # All application grants must pass before any role can be opened.
    permitted = {}
    checks = []
    for binding in selected:
        _, _, reads = _admit(binding, backend)
        checks.append((binding.name, reads.get("request")))
        for role, row in reads.items():
            if role != "request":
                _require(permitted.setdefault(row["sha256"], row["bytes"]) == row["bytes"],
                         "Conflicting sizes were selected for one original")
    _require(len(permitted) <= extensions.MAX_READS and sum(permitted.values()) <= extensions.MAX_CONTENT,
             "The module exceeds the selected evidence limit")
    if attachments is None:
        attachments = {}
    _require(isinstance(attachments, Mapping) and len(attachments) == len(permitted)
             and set(attachments) == set(permitted), "Supply only the exact selected attachment identities")
    if type(requests) is Originals:
        requests._match("request", {name: target for name, target in checks if target is not None})
    if type(attachments) is Originals:
        attachments._match("asset-origin", {pin: {"sha256": pin, "bytes": size}
                                             for pin, size in permitted.items()})
    if type(requests) is Originals:
        requests._admitted = True
    if type(attachments) is Originals:
        attachments._admitted = True
    for name, target in checks:
        _check_request(requests.get(name), target)
    opened = {}
    for key, size in sorted(permitted.items()):
        raw = attachments[key]
        _require(type(raw) is bytes and len(raw) == size and raw_digest(raw) == key,
                 "Supply the selected original in its entirety")
        opened[key] = raw
    return opened


def _check_request(request, target):
    _require((target is None and request is None) or
             (target is not None and type(request) is bytes and len(request) == target["bytes"]
              and raw_digest(request) == target["sha256"]),
             "Use the selected independent request without substitution")


def evaluate(binding, attachments, request, backend):
    from . import compiler

    host, call, reads = _admit(binding, backend)
    target = reads.get("request")
    _check_request(request, target)

    def read(key):
        if target is not None and key == target["sha256"]:
            return request
        return attachments[key]

    record = host.invoke(call, read=read)
    result = compiler.decode_json(record.evidence)
    result["extension_receipt"] = compiler.decode_json(record.receipt)
    return result


def inspect(finding, item, version):
    """Check retained correspondence only. Full replay still requires a host."""
    from . import compiler, extensions

    receipt = finding.get("extension_receipt")
    binding = finding["language_binding"]
    _require(item is not None and version == item.version == binding.get("application_version")
             and type(receipt) is dict and type(receipt.get("consumed")) is dict,
             "Use the application version that recorded this binding")
    contract = _interface(item, receipt["consumed"])
    extensions._roster(contract, receipt["consumed"])
    reserved = {"extension_receipt", "language_binding", "checker_build", "native_proof_established",
                "physical_qualification_established", "empirical_qualification_established"}
    payload = {key: value for key, value in finding.items() if key not in reserved}
    keys = {"format", "selection_sha256", "invocation_sha256", "interface_sha256", "checker_sha256",
            "operator", "version", "scope", "claim", "source_sha256", "lock_sha256", "consumed",
            "disposition", "evidence_sha256", "authority"}
    _require(receipt.keys() == keys and receipt["format"] == extensions.RECEIPT
             and all(extensions._pin(receipt[key]) for key in keys if key.endswith("_sha256"))
             and receipt["interface_sha256"] == contract.identity
             and receipt["operator"] == contract.operator and receipt["version"] == item.version
             and receipt["source_sha256"] == binding["source_sha256"]
             and receipt["scope"] == item.category and receipt["claim"] == "conditional"
             and receipt["disposition"] == _disposition(finding["status"])
             and receipt["evidence_sha256"] == compiler.digest(payload)
             and compiler.canonical(receipt["authority"]) == compiler.canonical({
                 "native_proof": False, "verified_compilation": False, "empirical_qualification": False,
                 "intended_use": False, "rsi_eligibility": False})
             and all(finding.get(key) is False for key in reserved if key.endswith("_established")),
             "Original finding, claim, evidence or authority changed")
