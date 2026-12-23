"""Host admission of installed producers and immutable, typed model predictions.

A scientist names a binding in source. The host separately supplies these original
registry bytes and content-addressed materials to both execution and replay.
Recorded producers perform exact lookup on typed inputs. Their pinned code,
model, build, environment and measurement support are opaque provenance.
"""
from collections.abc import Mapping
from dataclasses import dataclass
import re
from types import MappingProxyType

from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.identity import build_identity

from .ast import LanguageError
from .affine import point_chart, point_type
from . import quantity_kinds
from .campaigns import CampaignConfirmationStore, ExecutionIdentity, Observation
from .compiler import decode_value, digest
from .modules import resolve
from .producers import execute_producer, get_producer_contract, verify_receipt
from .runtime import ForeignBinding, encode_value
from .types import MathematicalObject, RATIONAL, array_type, function_type, matches_value, quantity_type, unit_info


HOST_FORMAT = "scicert-language-producer-host/1"
_IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z_0-9]*\Z")
_PROVENANCE = ("code", "model", "build", "environment", "support")


def _require(condition, message):
    if not condition:
        raise LanguageError("PRODUCER_HOST", message)


def _fields(value, names):
    _require(type(value) is dict and set(value) == set(names), f"expected producer fields {sorted(names)}")


def _object_type(descriptor, material):
    _require(type(descriptor) is dict and set(descriptor) in ({"unit", "shape"}, {"unit", "shape", "origin"}, {"unit", "shape", "kinds"}),
             "expected unit, shape and optional affine origin or quantity kinds")
    unit, shape = descriptor["unit"], descriptor["shape"]
    _require(unit is None or type(unit) is str and bool(unit), "expected a physical unit or null for Rational")
    _require(type(shape) is list and all(type(n) is int and n > 0 for n in shape), "expected fixed positive array dimensions")
    if "origin" in descriptor:
        element = point_type(point_chart(unit)[0], descriptor["origin"])
    elif "kinds" in descriptor:
        _require(unit is not None, "a labelled quantity requires a unit")
        factors = quantity_kinds.from_wire(descriptor["kinds"])
        for catalog in {catalog for catalog, _, _ in factors}:
            material(catalog)
        element = quantity_type(unit_info(unit)[0],factors)
    else:
        element = RATIONAL if unit is None else quantity_type(unit_info(unit)[0])
    return array_type(element, tuple(shape)) if shape else element


def _typed(value, expected):
    result = decode_value(value)
    _require(matches_value(expected, result), f"recorded mathematical object differs from {expected}")
    return result


def _recorded(entry, material):
    _fields(entry, ("name", "version", "parameters", "result", "provenance", "random_state", "cases"))
    name, parameters = entry["name"], entry["parameters"]
    _require(type(name) is str and len(name) <= 1024 and all(_IDENTIFIER.fullmatch(part) for part in name.split(".")), "invalid producer name")
    _require(type(entry["version"]) is str and bool(entry["version"]), "expected a producer version")
    _fields(entry["provenance"], _PROVENANCE)
    for reference in entry["provenance"].values():
        material(reference)
    if entry["random_state"] != "deterministic":
        material(entry["random_state"])  # Pinned stochastic realization, supplied by the host.
    _require(type(parameters) is list, "expected ordered producer parameters")
    types = {}
    for parameter in parameters:
        _fields(parameter, ("name", "type"))
        key = parameter["name"]
        _require(type(key) is str and _IDENTIFIER.fullmatch(key) and key not in types, "invalid or duplicate parameter")
        types[key] = _object_type(parameter["type"], material)
    result_type = _object_type(entry["result"], material)
    cases = entry["cases"]
    _require(type(cases) is list and bool(cases), "expected a nonempty list of recorded cases")
    table = {}
    references = {}
    for case in cases:
        _fields(case, ("inputs", "output"))
        inputs = decode(material(case["inputs"]))
        _fields(inputs, types)
        key = canonical({param: encode_value(_typed(inputs[param], expected)) for param, expected in types.items()})
        _require(key not in table, "duplicate inputs after exact unit conversion")
        references[key] = (case["inputs"], case["output"])
        table[key] = MathematicalObject(result_type, _typed(decode(material(case["output"])), result_type))

    def lookup(arguments):
        key = canonical({param: encode_value(item.value) for param, item in arguments.items()})
        if key not in table:
            raise LanguageError("PRODUCER_INPUT_UNRECORDED", f"{name} has no admitted output at the requested inputs")
        return table[key]

    signature = function_type(tuple(types.values()), result_type, names=tuple(types))
    identity = raw_digest(canonical({"format": HOST_FORMAT, "recorded": entry}))
    return ForeignBinding(name, signature, lookup, identity), MappingProxyType(references)


@dataclass(frozen=True, init=False)
class ProducerHost:
    """Bindings reconstructed from an independently supplied manifest and originals."""

    manifest_sha256: str
    original_ids: tuple
    bindings: Mapping
    _cases: Mapping
    _recorded_states: Mapping
    _confirmation_execution: ExecutionIdentity | None
    _confirmation_access: Mapping | None
    _readout_publication: Mapping | None

    def __init__(self, manifest: bytes, originals: Mapping[str, bytes]):
        registry = decode(manifest)
        _fields(registry, ("format", "installed", "recorded"))
        _require(registry["format"] == HOST_FORMAT, "unknown producer host format")
        _require(isinstance(originals, Mapping), "expected content-addressed original bytes")
        materials = dict(originals)
        for identity, raw in materials.items():
            _require(type(raw) is bytes and raw_digest(raw) == identity, "producer original digest mismatch")
        used = set()

        def material(reference):
            _require(type(reference) is str and reference in materials, "producer original is missing")
            used.add(reference)
            return materials[reference]

        bindings = {}
        cases = {}
        recorded_states = {}
        _require(type(registry["installed"]) is dict and type(registry["recorded"]) is list,
                 "expected installed producer identities and recorded producer declarations")
        for name, identity in registry["installed"].items():
            _require(type(identity) is str and bool(identity), "expected an independently pinned installed producer identity")
            bindings[name] = get_producer_contract(name, contract_identity=identity).binding
        for entry in registry["recorded"]:
            binding, references = _recorded(entry, material)
            _require(binding.name not in bindings, "duplicate installed or recorded producer name")
            bindings[binding.name] = binding
            cases[binding.name] = references
            if entry["random_state"] != "deterministic":
                recorded_states[binding.name] = entry["random_state"]
        _require(set(materials) == used, "unreferenced producer originals")
        object.__setattr__(self, "manifest_sha256", raw_digest(manifest))
        object.__setattr__(self, "original_ids", tuple(sorted(used)))
        object.__setattr__(self, "bindings", MappingProxyType(bindings))
        object.__setattr__(self, "_cases", MappingProxyType(cases))
        object.__setattr__(self, "_recorded_states", MappingProxyType(recorded_states))
        object.__setattr__(self, "_confirmation_execution", None)
        object.__setattr__(self, "_confirmation_access", None)
        object.__setattr__(self, "_readout_publication", None)

    @classmethod
    def from_readout(cls, path, pin, *, trust_raw, trust_sha256, now, max_age, replacement=None):
        """Reopen a paired solver publication under the independently pinned trust snapshot."""
        from scicert.evidence.language_solver_readout_intake import reopen_readout

        registry, materials, evidence = reopen_readout(
            path, pin, trust_raw=trust_raw, trust_sha256=trust_sha256, now=now, max_age=max_age,
            replacement=replacement,
        )
        return cls.from_reconstructed_readout(registry, materials, evidence)

    @classmethod
    def from_reconstructed_readout(cls, registry, materials, evidence):
        """Attach a trusted adapter’s checked publication to the exact producer it reconstructed."""
        from scicert.evidence._language_readout import _ReadoutEvidence

        _require(type(evidence) is _ReadoutEvidence, "expected an independently reopened publication")
        host = cls(registry, materials)
        _require(evidence.matches(host.manifest_sha256, host.original_ids), "reconstructed publication changed")
        snapshot = decode(evidence._snapshot)
        snapshot["upstream_capture_originals"] = tuple(snapshot["upstream_capture_originals"])
        object.__setattr__(host, "_readout_publication", MappingProxyType(snapshot))
        return host

    @classmethod
    def from_confirmation(cls, manifest: bytes, originals: Mapping[str, bytes], *, source: bytes, dependencies=(),
                          custody: CampaignConfirmationStore, expected_head: str,
                          execution: ExecutionIdentity, observation: Observation, read_original,
                          observation_clock=None, capture_workflow=False, authority=None, selection_sha256=None,
                          sampling_request_pins=None):
        """Open an adopted recorded output through durable host-owned custody."""
        _require(type(custody) is CampaignConfirmationStore and type(observation) is Observation,
                 "expected independently selected confirmation custody and observation")
        _require(type(manifest) is bytes and type(execution) is ExecutionIdentity and execution.runtime == build_identity()
                 and dict(execution.data).get("producer_registry") == raw_digest(manifest),
                 "producer host registry or installed runtime differs from the campaign selection")
        dependencies = tuple(dependencies)
        if (type(source) is not bytes or raw_digest(source) != execution.source
                or digest(resolve(source, dependencies).lock) != execution.module):
            raise LanguageError("CAMPAIGN_CONFIRMATION_EXECUTION", "source or module lock differs from the adopted campaign")
        _require(isinstance(originals, Mapping), "expected content-addressed public originals")
        public_ids = tuple(originals)
        registry = decode(manifest)
        _fields(registry, ("format", "installed", "recorded"))
        _require(registry["format"] == HOST_FORMAT and type(registry["recorded"]) is list,
                 "expected an original producer registry")
        subject = observation.subject_identity
        outputs = set()
        tracks_realizations = False
        for entry in registry["recorded"]:
            _require(type(entry) is dict and type(entry.get("cases")) is list, "expected recorded cases")
            state = entry.get("random_state")
            if state != "deterministic":
                _require(type(state) is str and state != subject and state in public_ids,
                         "expected the public original stochastic state")
                retained_state = originals[state]
                _require(type(retained_state) is bytes and raw_digest(retained_state) == state,
                         "recorded stochastic state differs from its public original")
                tracks_realizations = True
            for case in entry["cases"]:
                _fields(case, ("inputs", "output"))
                _require(type(case["output"]) is str, "expected a recorded output digest")
                outputs.add(case["output"])
        _require(subject in outputs, "confirmation subject is absent from the recorded output roster")
        raw, access = custody.open_original(
            observation, expected_head=expected_head, execution=execution,
            read_original=read_original, public_original_ids=public_ids, observation_clock=observation_clock,
            capture_workflow=capture_workflow, authority=authority, selection_sha256=selection_sha256,
            capture_recorded_realizations=capture_workflow and tracks_realizations,
            sampling_request_pins=sampling_request_pins,
            source_original_ids=(tuple(raw_digest(dependency) for dependency in dependencies)
                                 if authority is not None else ()),
        )
        materials = {pin: originals[pin] for pin in public_ids}
        materials[subject] = raw
        host = cls(manifest, materials)
        object.__setattr__(host, "_confirmation_execution", execution)
        object.__setattr__(host, "_confirmation_access", MappingProxyType(access))
        return host

    def check_confirmation_scope(self, source: bytes, module_lock: str | None = None) -> None:
        execution = self._confirmation_execution
        if execution is None:
            return
        if (execution.source != raw_digest(source) or execution.runtime != build_identity()
                or module_lock is not None and execution.module != module_lock):
            raise LanguageError("CAMPAIGN_CONFIRMATION_EXECUTION", "source, module lock or runtime differs from the adopted campaign")

    def _foreign_invocations(self, trace):
        """Pair the source invocation with its observed disposition, if retained."""
        pending = None
        for index, event in enumerate(trace):
            if event["event"] == "foreign_call":
                _require(pending is None, "a foreign invocation overlaps an unfinished call")
                name = event["binding"]
                binding = self.bindings.get(name)
                _require(binding is not None and binding.identity == event["contract_identity"]
                         and tuple(event["effects"]) == binding.signature.args[2],
                         "foreign invocation differs from the admitted binding")
                pending = index, event, binding
            elif event["event"] in ("foreign_return", "foreign_failed"):
                _require(pending is not None, "foreign disposition lacks its source invocation")
                call_index, call, binding = pending
                _require(call["binding"] == event["binding"] and call["function"] == event["function"]
                         and call["source_start"] == event["source_start"]
                         and call.get("source_sha256") == event.get("source_sha256")
                         and event["contract_identity"] == binding.identity,
                         "foreign invocation and disposition identities differ")
                yield call_index, call, binding, index, event
                pending = None
        if pending is not None:
            call_index, call, binding = pending
            yield call_index, call, binding, None, None

    def _recorded_witness(self, binding, arguments, result):
        case = self._cases[binding.name].get(canonical(arguments))
        _require(case is not None, "foreign result has no registered input case")
        types, _, _, names = binding.signature.args
        typed = {key: MathematicalObject(expected, decode_value(arguments[key])) for key, expected in zip(names, types)}
        produced = binding.handler(typed)
        _require(encode_value(produced.value) == result, "foreign result differs from the original output")
        return {"kind": "recorded-output-correspondence", "input_original": case[0], "output_original": case[1]}

    def witnesses(self, trace, *, stochastic_only=False):
        """Relate successful source-level returns to their recorded or computed witnesses."""
        calls = []
        for call_index, call, binding, index, event in self._foreign_invocations(trace):
            name = binding.name
            if event is None or event["event"] != "foreign_return":
                continue
            if stochastic_only and name not in self._recorded_states:
                continue
            arguments = call["arguments"]
            if name in self._cases:
                witness = self._recorded_witness(binding, arguments, event["result"])
            else:
                types, _, _, names = binding.signature.args
                typed = {key: MathematicalObject(expected, decode_value(arguments[key]))
                         for key, expected in zip(names, types)}
                contract = get_producer_contract(name, contract_identity=binding.identity)
                fresh = execute_producer(name, typed, environment_identity=contract.environment_identity,
                                         contract_identity=binding.identity)
                _require(fresh.result is not None and encode_value(fresh.result.value) == event["result"],
                         "producer witness disagrees with the source result")
                witness = {"kind": "installed-producer-execution", "receipt": fresh.receipt}
            calls.append({"call_event": call_index, "return_event": index, "binding": name,
                          "contract_identity": binding.identity, "witness": witness})
        return calls

    def governed_producer_effects(self, trace, witnesses, *, outcome, maximum_trace_events):
        """Reconcile all observed calls and their witnesses without running the producers."""
        effects = []
        next_witness = iter(witnesses)
        for call_index, call, binding, end_index, event in self._foreign_invocations(trace):
            arguments = call["arguments"]
            types, _, declared, names = binding.signature.args
            _require(type(arguments) is dict and arguments.keys() == set(names)
                     and all(matches_value(expected, decode_value(arguments[name]))
                             for name, expected in zip(names, types)),
                     "producer call has different typed arguments")
            effect = {
                "binding": binding.name, "contract_identity": binding.identity, "effects": list(declared),
                "call_event": call_index, "disposition_event": end_index,
                "arguments_sha256": raw_digest(canonical(arguments)),
                "disposition": "UNRESOLVED", "failure_code": None,
                "witness_sha256": None, "returned_value_sha256": None,
                "input_original_sha256": None, "output_original_sha256": None,
            }
            if event is None:
                _require(outcome in ("FAILED", "RESOURCE_LIMIT") and len(trace) == maximum_trace_events,
                         "only a truncated adverse trace may end with an unresolved call")
            elif event["event"] == "foreign_failed":
                reason = event.get("reason")
                _require(outcome in ("FAILED", "RESOURCE_LIMIT") and type(reason) is str and bool(reason),
                         "producer failure differs from the execution outcome")
                if binding.name in self._cases and reason == "PRODUCER_INPUT_UNRECORDED":
                    _require(canonical(arguments) not in self._cases[binding.name],
                             "producer refused an admitted input case")
                effect.update(disposition="FAILED", failure_code=reason)
            else:
                row = next(next_witness, None)
                _require(type(row) is dict and row.keys() == {
                    "call_event", "return_event", "binding", "contract_identity", "witness",
                } and (row["call_event"], row["return_event"], row["binding"], row["contract_identity"])
                    == (call_index, end_index, binding.name, binding.identity), "producer witness is missing or reordered")
                witness = row["witness"]
                if binding.name in self._cases:
                    _require(witness == self._recorded_witness(binding, arguments, event["result"]),
                             "recorded producer witness differs from its admitted originals")
                    effect.update(input_original_sha256=witness["input_original"],
                                  output_original_sha256=witness["output_original"])
                else:
                    _fields(witness, ("kind", "receipt"))
                    _require(witness["kind"] == "installed-producer-execution", "expected the installed producer receipt")
                    receipt = witness["receipt"]
                    verified = verify_receipt(receipt)
                    _require(verified["execution_status"] == "EXECUTED" and verified["contract_identity"] == binding.identity
                             and {name: item["value"] for name, item in receipt["arguments"].items()} == arguments
                             and receipt["result"]["value"] == event["result"],
                             "installed producer receipt differs from the observed call or return")
                effect.update(disposition="RETURNED", witness_sha256=raw_digest(canonical(witness)),
                              returned_value_sha256=raw_digest(canonical(event["result"])))
            effects.append(effect)
        _require(next(next_witness, None) is None, "producer witness lacks a matching observed return")
        return tuple(effects)

    def recorded_realization_uses(self, trace, calls):
        """Check the exact selected original for each observed recorded stochastic return."""
        if not self._recorded_states:
            return ()
        verified = self.witnesses(trace, stochastic_only=True)
        claimed = [call for call in calls if call["binding"] in self._recorded_states]
        _require(verified == claimed, "recorded stochastic witnesses differ from the source execution trace")
        return tuple({**call, "state_sha256": self._recorded_states[call["binding"]]} for call in verified)

    def evidence(self):
        result = {"format": HOST_FORMAT, "manifest_sha256": self.manifest_sha256,
                  "originals": list(self.original_ids),
                  "bindings": {name: binding.identity for name, binding in sorted(self.bindings.items())},
                  "recorded_output_semantics": "exact-lookup-on-typed-inputs",
                  "upstream_model_rerun_established": False, "scientific_qualification_established": False}
        if self._confirmation_access is not None:
            result["confirmation_access"] = dict(self._confirmation_access)
        if self._readout_publication is not None:
            result["readout_publication"] = {
                **self._readout_publication,
                "upstream_capture_originals": list(self._readout_publication["upstream_capture_originals"]),
            }
        return result
