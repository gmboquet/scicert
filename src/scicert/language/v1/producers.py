"""Bounded, receipt-producing external producer semantics for language v1.

The registry is closed and host-owned.  Names are exact lookup keys, never
Python import paths, and callers cannot supply an implementation or register a
new producer.  Every admitted implementation is wrapped in a ``ForeignBinding``
with exact argument/result checks.  The direct producer API additionally binds
code, build, model, input-data and environment identities and checks a fixed
computational witness.

A successful receipt records execution and witness correspondence only.  It is
not a proof, producer qualification, empirical validation, or physical
qualification.  Two-producer comparison is exact computational comparison, not
independent scientific validation.  The current registry is deterministic and
exact-rational only; random producers, tolerance-based numerical comparison,
sandboxing, and build/environment attestation are outside this bounded slice.
"""
from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
import json
from types import MappingProxyType
from typing import Any, Callable

from scicert.core.codec import canonical as _core_canonical, raw_digest
from scicert.core.budget import Limits as CodecLimits
from scicert.core.errors import VerificationError

from .ast import LanguageError
from .exact_wire import MAX_TEXT, format_rational, parse_rational
from .runtime import ForeignBinding, Quantity, encode_value
from .types import (
    RATIONAL,
    MathematicalObject,
    Type,
    array_type,
    function_type,
    matches_value,
)


REGISTRY_FORMAT = "scicert-language-producer-registry/1"
CONTRACT_FORMAT = "scicert-language-producer-contract/1"
RECEIPT_FORMAT = "scicert-language-producer-execution-receipt/1"
RECEIPT_VERIFICATION_FORMAT = "scicert-language-producer-receipt-check/1"
COMPARISON_FORMAT = "scicert-language-producer-comparison/1"
MAX_ELEMENTS = 65_536
MAX_EXACT_BITS = 16_384
MAX_IDENTITY_CHARS = 256

_Arguments = Mapping[str, MathematicalObject]
_Implementation = Callable[[_Arguments], Any]
_WitnessBuilder = Callable[[_Arguments, MathematicalObject], dict[str, Any]]
_WitnessChecker = Callable[[_Arguments, MathematicalObject, dict[str, Any]], None]
_RATIONAL_ARRAY = array_type(RATIONAL)
_RECEIPT_FIELDS = frozenset({
    "format", "status", "contract", "identities", "effects", "randomness",
    "arguments", "result", "witness", "failure", "authority", "receipt_identity",
})
_AUTHORITY = {
    "receipt_is_scientific_validation": False,
    "external_producer_qualification_established": False,
    "independent_scientific_validation_established": False,
    "empirical_validation_established": False,
    "physical_qualification_established": False,
    "native_proof_established": False,
    "production_admitted": False,
    "qualification_status": "NOT_QUALIFIED",
    "unverified_internal_to_qualified_promotion": False,
}


def _fail(code: str, message: str) -> None:
    raise LanguageError(code, message)


def canonical(value):
    """Retain core packet bounds; extend only admitted exact rational strings."""
    raw = _core_canonical(value, limits=CodecLimits(string_chars=MAX_TEXT))
    pending = [value]
    while pending:
        item = pending.pop()
        if type(item) is str and len(item) > CodecLimits().string_chars:
            try:
                valid = format_rational(parse_rational(item)) == item
            except LanguageError:
                valid = False
            if not valid:
                raise VerificationError("STRING_LIMIT", "Extended producer strings must be bounded canonical rationals")
        elif type(item) is dict:
            pending.extend(item.keys())
            pending.extend(item.values())
        elif type(item) is list:
            pending.extend(item)
    return raw


def _number(value: Any) -> Fraction:
    if type(value) is int:
        value = Fraction(value)
    if type(value) is not Fraction:
        _fail("PRODUCER_EXACT_VALUE", "Producer arithmetic requires exact rational values")
    if max(abs(value.numerator).bit_length(), value.denominator.bit_length()) > MAX_EXACT_BITS:
        _fail("PRODUCER_RESOURCE_LIMIT", "Producer exact arithmetic exceeds its bit budget")
    return value


def _resource(value: Any, depth: int = 0) -> None:
    if depth > 64:
        _fail("PRODUCER_RESOURCE_LIMIT", "Producer value nesting exceeds its budget")
    if type(value) in (int, Fraction):
        _number(value)
    elif isinstance(value, Quantity):
        _number(value.reference_value)
    elif type(value) is tuple:
        if len(value) > MAX_ELEMENTS:
            _fail("PRODUCER_RESOURCE_LIMIT", "Producer array exceeds its element budget")
        for item in value:
            _resource(item, depth + 1)


def _canonical_numbers(value: Any) -> Any:
    if type(value) is int:
        return Fraction(value)
    if type(value) is tuple:
        return tuple(_canonical_numbers(item) for item in value)
    return value


def _arguments(signature: Type, arguments: _Arguments) -> _Arguments:
    if not isinstance(arguments, Mapping):
        _fail("PRODUCER_ARGUMENTS", "Producer arguments must be a mapping of typed objects")
    parameters, _, _, names = signature.args
    if set(arguments) != set(names) or any(type(name) is not str for name in arguments):
        _fail("PRODUCER_ARGUMENTS", "Producer argument names must exactly match the admitted signature")
    admitted = {}
    for name, expected in zip(names, parameters):
        envelope = arguments[name]
        if type(envelope) is not MathematicalObject or envelope.type != expected:
            _fail("PRODUCER_ARGUMENT_TYPE", f"Producer argument {name} has the wrong typed envelope or shape")
        if not matches_value(expected, envelope.value):
            _fail("PRODUCER_ARGUMENT_TYPE", f"Producer argument {name} differs from its declared exact type, shape, or unit")
        _resource(envelope.value)
        admitted[name] = MathematicalObject(expected, _canonical_numbers(envelope.value))
    return MappingProxyType(admitted)


def _result(signature: Type, produced: Any) -> MathematicalObject:
    expected = signature.args[1]
    if type(produced) is not MathematicalObject or produced.type != expected:
        _fail("PRODUCER_RESULT_TYPE", "Producer returned the wrong result envelope, shape, or unit")
    if not matches_value(expected, produced.value):
        _fail("PRODUCER_RESULT_TYPE", "Producer result differs from its declared exact type, shape, or unit")
    _resource(produced.value)
    return produced


def _object_wire(value: MathematicalObject) -> dict[str, Any]:
    return {"type": value.type.export(), "value": encode_value(value.value)}


def _arguments_wire(arguments: _Arguments) -> dict[str, Any]:
    return {name: _object_wire(arguments[name]) for name in sorted(arguments)}


def _data_identity(arguments: dict[str, Any]) -> str:
    return raw_digest(canonical(arguments))


def _json_witness(witness: Any) -> dict[str, Any]:
    if type(witness) is not dict:
        _fail("PRODUCER_WITNESS", "Producer witness must be a JSON object")
    try:
        return json.loads(canonical(witness))
    except (VerificationError, ValueError, RecursionError) as error:
        raise LanguageError("PRODUCER_WITNESS", "Producer witness is not bounded canonical JSON") from error


@dataclass(frozen=True)
class _Produced:
    result: MathematicalObject
    witness: dict[str, Any]


def _run_fixed(
    signature: Type,
    implementation: _Implementation,
    witness_builder: _WitnessBuilder,
    witness_checker: _WitnessChecker,
    arguments: _Arguments,
) -> _Produced:
    checked = _arguments(signature, arguments)
    produced = implementation(checked)
    candidate = _result(
        signature,
        produced if type(produced) is MathematicalObject
        else MathematicalObject(signature.args[1], produced),
    )
    witness = _json_witness(witness_builder(checked, candidate))
    witness_checker(checked, candidate, witness)
    # Recheck after all host-owned witness code has run.  No witness can promote
    # a malformed result into an admitted MathematicalObject.
    return _Produced(_result(signature, candidate), witness)


def _handler(run: Callable[[_Arguments], _Produced]) -> Callable[[_Arguments], MathematicalObject]:
    def admitted(arguments: _Arguments) -> MathematicalObject:
        try:
            return run(arguments).result
        except LanguageError:
            raise
        except Exception as error:
            raise LanguageError(
                "PRODUCER_EXECUTION_FAILED",
                f"Admitted producer failed closed: {type(error).__name__}",
            ) from error
    return admitted


@dataclass(frozen=True)
class ProducerContract:
    """One immutable host-pinned producer and its shared scientific signature."""

    name: str
    version: str
    shared_contract_identity: str
    binding: ForeignBinding
    code_identity: str
    build_identity: str
    model_identity: str
    data_identity: str
    environment_identity: str
    randomness: str
    _run: Callable[[_Arguments], _Produced]

    @property
    def identity(self) -> str:
        return self.binding.identity

    @property
    def signature(self) -> Type:
        return self.binding.signature

    @property
    def effects(self) -> tuple[str, ...]:
        return self.signature.args[2]


@dataclass(frozen=True)
class ProducerExecution:
    """A typed result, when successful, and its deterministic wire receipt."""

    result: MathematicalObject | None
    receipt: dict[str, Any]

    @property
    def status(self) -> str:
        return self.receipt["status"]

    def canonical(self) -> bytes:
        return canonical_receipt(self.receipt)


def _contract(
    name: str,
    version: str,
    shared_contract_identity: str,
    implementation: _Implementation,
    *,
    code_identity: str,
    build_identity: str,
    environment_identity: str,
) -> ProducerContract:
    signature = function_type((array_type(RATIONAL),), RATIONAL, ("pure",), ("values",))
    identity = f"scicert.language.v1.producer/{name}/{version}"
    for value in (
        name, version, shared_contract_identity, identity, code_identity,
        build_identity, environment_identity,
    ):
        if type(value) is not str or not value or len(value) > MAX_IDENTITY_CHARS or not value.isascii():
            raise ValueError("Producer identities must be bounded nonempty ASCII strings")
    # The only admitted randomness declaration in this registry is deterministic.
    # The signature and declaration are checked together rather than inferred
    # from a producer's observed behavior.
    randomness = "none"
    if signature.args[2] != ("pure",):
        raise ValueError("This bounded registry admits deterministic pure producers only")

    def run(arguments: _Arguments) -> _Produced:
        return _run_fixed(signature, implementation, _mean_witness, _check_mean_witness, arguments)

    binding = ForeignBinding(name, signature, _handler(run), identity)
    return ProducerContract(
        name, version, shared_contract_identity, binding,
        code_identity, build_identity, "model:exact-arithmetic-mean/v1",
        "data:one-dimensional-exact-rational-array/v1", environment_identity,
        randomness, run,
    )


def _sequential_mean(arguments: _Arguments) -> Fraction:
    values = arguments["values"].value
    if not values:
        _fail("EMPTY_REDUCTION", "Producer mean requires a nonempty input")
    total = Fraction(0)
    for value in values:
        total = _number(total + _number(value))
    return _number(total / Fraction(len(values)))


def _pairwise_mean(arguments: _Arguments) -> Fraction:
    values = arguments["values"].value
    if not values:
        _fail("EMPTY_REDUCTION", "Producer mean requires a nonempty input")
    level = list(values)
    while len(level) > 1:
        following = []
        for index in range(0, len(level) - 1, 2):
            following.append(_number(_number(level[index]) + _number(level[index + 1])))
        if len(level) % 2:
            following.append(level[-1])
        level = following
    return _number(level[0] / Fraction(len(values)))


def _format_number(value: Any) -> str:
    value = _number(value)
    return format_rational(value)


def _mean_witness(arguments: _Arguments, result: MathematicalObject) -> dict[str, Any]:
    # The witness is derived from the retained exact inputs, not by merely
    # restating the candidate result.  Its checker independently reconstructs
    # the mean equation sum = result * count.
    values = arguments["values"].value
    return {
        "format": "scicert-language-exact-mean-witness/1",
        "sum": _format_number(sum(values, Fraction(0))),
        "count": len(values),
        "result": _format_number(result.value),
    }


def _parse_number(value: Any) -> Fraction:
    try:
        result = parse_rational(value)
    except LanguageError as error:
        code = "PRODUCER_RESOURCE_LIMIT" if "RESOURCE_LIMIT" in error.code else "PRODUCER_WITNESS"
        _fail(code, error.message)
    if _format_number(result) != value:
        _fail("PRODUCER_WITNESS", "Witness rational text is not canonical")
    _number(result)
    return result


def _check_mean_witness(
    arguments: _Arguments, result: MathematicalObject, witness: dict[str, Any],
) -> None:
    if set(witness) != {"format", "sum", "count", "result"} or witness["format"] != "scicert-language-exact-mean-witness/1":
        _fail("PRODUCER_WITNESS", "Exact-mean witness has incorrect fields or format")
    values = arguments["values"].value
    if type(witness["count"]) is not int or witness["count"] != len(values) or not values:
        _fail("PRODUCER_WITNESS", "Exact-mean witness count differs from the retained input")
    witness_sum = _parse_number(witness["sum"])
    witness_result = _parse_number(witness["result"])
    if witness_sum != sum(values, Fraction(0)) or witness_result != result.value:
        _fail("PRODUCER_WITNESS", "Exact-mean witness differs from the retained input or result")
    if witness_sum != witness_result * len(values):
        _fail("PRODUCER_WITNESS", "Exact-mean witness equation does not hold")


_SHARED_MEAN = "scicert.language.v1.shared/exact-arithmetic-mean/1"
_CONTRACTS = (
    _contract(
        "science.stats.mean.sequential", "1", _SHARED_MEAN, _sequential_mean,
        code_identity="code:exact-sequential-accumulation/v1",
        build_identity="build:scicert-host-python-exact-rational/v1",
        environment_identity="environment:scicert-language-v1-exact-rational/v1",
    ),
    _contract(
        "science.stats.mean.pairwise", "1", _SHARED_MEAN, _pairwise_mean,
        code_identity="code:exact-pairwise-accumulation/v1",
        build_identity="build:scicert-host-python-exact-rational/v1",
        environment_identity="environment:scicert-language-v1-exact-rational/v1",
    ),
)

PRODUCERS: Mapping[str, ProducerContract] = MappingProxyType({contract.name: contract for contract in _CONTRACTS})
PRODUCER_BINDINGS: Mapping[str, ForeignBinding] = MappingProxyType({
    name: contract.binding for name, contract in PRODUCERS.items()
})
PRODUCER_NAMES = tuple(PRODUCERS)
ENVIRONMENT_IDENTITY = _CONTRACTS[0].environment_identity


def get_producer_contract(name: str, *, contract_identity: str | None = None) -> ProducerContract:
    """Resolve only an exact admitted name and optional expected identity."""
    if type(name) is not str or name not in PRODUCERS:
        _fail("UNKNOWN_PRODUCER", f"No host-owned producer is admitted for {name!r}")
    contract = PRODUCERS[name]
    if contract_identity is not None and (
        type(contract_identity) is not str or contract_identity != contract.identity
    ):
        _fail("PRODUCER_CONTRACT_IDENTITY", "Expected producer contract identity differs from the admitted contract")
    return contract


def _contract_wire(contract: ProducerContract) -> dict[str, Any]:
    return {
        "format": CONTRACT_FORMAT,
        "name": contract.name,
        "version": contract.version,
        "identity": contract.identity,
        "shared_contract_identity": contract.shared_contract_identity,
        "signature": contract.signature.export(),
    }


def _base_receipt(contract: ProducerContract, environment: Any) -> dict[str, Any]:
    return {
        "format": RECEIPT_FORMAT,
        "status": "FAILED",
        "contract": _contract_wire(contract),
        "identities": {
            "code": contract.code_identity,
            "build": contract.build_identity,
            "model": contract.model_identity,
            "data": None,
            "data_contract": contract.data_identity,
            "environment": environment if type(environment) is str and environment.isascii()
                and 0 < len(environment) <= MAX_IDENTITY_CHARS else None,
        },
        "effects": list(contract.effects),
        "randomness": {
            "declaration": contract.randomness,
            "deterministic": contract.randomness == "none",
            "caller_entropy_accepted": False,
        },
        "arguments": None,
        "result": None,
        "witness": None,
        "failure": None,
        "authority": dict(_AUTHORITY),
    }


def _safe_message(message: str) -> str:
    return message.encode("ascii", "backslashreplace").decode("ascii")[:512]


def _finish_receipt(payload: dict[str, Any]) -> dict[str, Any]:
    return {**payload, "receipt_identity": raw_digest(canonical(payload))}


def execute_producer(
    name: str,
    arguments: _Arguments,
    *,
    environment_identity: str,
    expected_data_identity: str | None = None,
    contract_identity: str | None = None,
) -> ProducerExecution:
    """Execute one fixed producer and retain a success or failure receipt.

    Known-contract validation, stale environment, domain, witness and host
    failures do not trigger another implementation or a fallback result.  An
    unknown name or mismatched expected contract identity fails before a
    receipt can be attributed to a producer.
    """
    contract = get_producer_contract(name, contract_identity=contract_identity)
    payload = _base_receipt(contract, environment_identity)
    result = None
    try:
        if payload["identities"]["environment"] is None:
            _fail("PRODUCER_ENVIRONMENT_IDENTITY", "Execution environment identity must be bounded nonempty ASCII")
        if expected_data_identity is not None and (
            type(expected_data_identity) is not str or not expected_data_identity.isascii()
            or not expected_data_identity or len(expected_data_identity) > MAX_IDENTITY_CHARS
        ):
            _fail("PRODUCER_DATA_IDENTITY", "Expected input-data identity must be bounded nonempty ASCII")
        checked = _arguments(contract.signature, arguments)
        arguments_wire = _arguments_wire(checked)
        data_identity = _data_identity(arguments_wire)
        payload["arguments"] = arguments_wire
        payload["identities"]["data"] = data_identity
        if expected_data_identity is not None and expected_data_identity != data_identity:
            _fail("PRODUCER_DATA_IDENTITY", "Execution input differs from the expected data identity")
        if environment_identity != contract.environment_identity:
            _fail("PRODUCER_ENVIRONMENT_STALE", "Execution environment differs from the producer-pinned environment")
        try:
            produced = contract._run(checked)
        except LanguageError:
            raise
        except Exception as error:
            raise LanguageError(
                "PRODUCER_EXECUTION_FAILED",
                f"Admitted producer failed closed: {type(error).__name__}",
            ) from error
        result = produced.result
        payload.update(
            status="EXECUTED",
            result=_object_wire(result),
            witness=produced.witness,
            failure=None,
        )
    except LanguageError as error:
        payload.update(
            status="FAILED",
            result=None,
            witness=None,
            failure={"code": error.code, "message": _safe_message(error.message)},
        )
    return ProducerExecution(result, _finish_receipt(payload))


def _decode_number(wire: Any) -> Fraction:
    if type(wire) is not dict or set(wire) != {"kind", "value"} or wire["kind"] != "number":
        _fail("PRODUCER_RECEIPT_VALUE", "Expected an encoded exact number")
    return _parse_number(wire["value"])


def _decode_value(expected: Type, wire: Any) -> Any:
    if expected.name in {"Integer", "Rational", "Real"}:
        value = _decode_number(wire)
        if expected.name == "Integer" and value.denominator != 1:
            _fail("PRODUCER_RECEIPT_VALUE", "Encoded Integer is not integral")
        return value
    if expected.name == "Quantity":
        if type(wire) is not dict or set(wire) != {"kind", "value", "dimension"} or wire["kind"] != "quantity":
            _fail("PRODUCER_RECEIPT_VALUE", "Expected an encoded quantity")
        if type(wire["dimension"]) is not list or tuple(wire["dimension"]) != expected.args[0]:
            _fail("PRODUCER_RECEIPT_VALUE", "Encoded quantity has the wrong unit dimension")
        return Quantity(_parse_number(wire["value"]), expected.args[0])
    if expected.name == "Array":
        if type(wire) is not dict or set(wire) != {"kind", "items"} or wire["kind"] != "array":
            _fail("PRODUCER_RECEIPT_VALUE", "Expected an encoded array")
        if type(wire["items"]) is not list:
            _fail("PRODUCER_RECEIPT_VALUE", "Encoded array items must be a list")
        return tuple(_decode_value(expected.args[0], item) for item in wire["items"])
    _fail("PRODUCER_RECEIPT_VALUE", "Receipt decoder does not admit this producer value type")


def _decode_object(expected: Type, wire: Any) -> MathematicalObject:
    if type(wire) is not dict or set(wire) != {"type", "value"} or wire["type"] != expected.export():
        _fail("PRODUCER_RECEIPT_TYPE", "Receipt object has the wrong exact type envelope")
    value = _decode_value(expected, wire["value"])
    candidate = MathematicalObject(expected, value)
    if not matches_value(expected, value):
        _fail("PRODUCER_RECEIPT_TYPE", "Receipt value has the wrong exact type, shape, or unit")
    _resource(value)
    if _object_wire(candidate) != wire:
        _fail("PRODUCER_RECEIPT_VALUE", "Receipt value encoding is not canonical")
    return candidate


def _decode_arguments(contract: ProducerContract, wire: Any) -> _Arguments:
    if type(wire) is not dict:
        _fail("PRODUCER_RECEIPT_ARGUMENTS", "Receipt arguments must be an object")
    names = contract.signature.args[3]
    if set(wire) != set(names):
        _fail("PRODUCER_RECEIPT_ARGUMENTS", "Receipt argument names differ from the producer signature")
    decoded = {
        name: _decode_object(expected, wire[name])
        for name, expected in zip(names, contract.signature.args[0])
    }
    if _arguments_wire(decoded) != wire:
        _fail("PRODUCER_RECEIPT_ARGUMENTS", "Receipt arguments are not canonically ordered and encoded")
    return _arguments(contract.signature, decoded)


def _check_receipt(receipt: Any) -> tuple[ProducerContract, _Arguments | None, MathematicalObject | None]:
    if type(receipt) is not dict or set(receipt) != _RECEIPT_FIELDS:
        _fail("PRODUCER_RECEIPT_FIELDS", "Producer receipt has incorrect fields")
    payload = {key: value for key, value in receipt.items() if key != "receipt_identity"}
    try:
        expected_identity = raw_digest(canonical(payload))
    except VerificationError as error:
        raise LanguageError("PRODUCER_RECEIPT_CANONICAL", "Producer receipt is not bounded canonical JSON") from error
    if receipt["receipt_identity"] != expected_identity:
        _fail("PRODUCER_RECEIPT_IDENTITY", "Producer receipt identity does not match its contents")
    if receipt["format"] != RECEIPT_FORMAT or receipt["status"] not in {"EXECUTED", "FAILED"}:
        _fail("PRODUCER_RECEIPT_FORMAT", "Unknown producer receipt format or status")
    contract_wire = receipt["contract"]
    if type(contract_wire) is not dict:
        _fail("PRODUCER_RECEIPT_CONTRACT", "Receipt contract must be an object")
    contract = get_producer_contract(
        contract_wire.get("name"), contract_identity=contract_wire.get("identity"),
    )
    if contract_wire != _contract_wire(contract):
        _fail("PRODUCER_RECEIPT_CONTRACT", "Receipt contract differs from the admitted versioned signature")
    if receipt["effects"] != list(contract.effects) or receipt["randomness"] != {
        "declaration": contract.randomness,
        "deterministic": contract.randomness == "none",
        "caller_entropy_accepted": False,
    }:
        _fail("PRODUCER_RECEIPT_DECLARATIONS", "Receipt effects or randomness declaration changed")
    if receipt["authority"] != _AUTHORITY:
        _fail("PRODUCER_RECEIPT_AUTHORITY", "Receipt authority cannot be promoted or altered")
    identities = receipt["identities"]
    if type(identities) is not dict or set(identities) != {
        "code", "build", "model", "data", "data_contract", "environment",
    }:
        _fail("PRODUCER_RECEIPT_IDENTITIES", "Receipt identity fields are incomplete")
    static = {
        "code": contract.code_identity,
        "build": contract.build_identity,
        "model": contract.model_identity,
        "data_contract": contract.data_identity,
    }
    if any(identities[key] != value for key, value in static.items()):
        _fail("PRODUCER_RECEIPT_IDENTITIES", "Receipt producer identities differ from the admitted contract")
    if type(identities["environment"]) is not str:
        _fail("PRODUCER_RECEIPT_IDENTITIES", "Receipt environment identity is missing")
    checked = None
    if receipt["arguments"] is not None:
        checked = _decode_arguments(contract, receipt["arguments"])
        if identities["data"] != _data_identity(receipt["arguments"]):
            _fail("PRODUCER_RECEIPT_IDENTITIES", "Receipt input-data identity differs from its arguments")
    elif identities["data"] is not None:
        _fail("PRODUCER_RECEIPT_IDENTITIES", "Data identity cannot exist without retained arguments")
    if receipt["status"] == "EXECUTED":
        if checked is None or receipt["failure"] is not None or receipt["witness"] is None:
            _fail("PRODUCER_RECEIPT_STATUS", "Executed receipt requires arguments, result and witness without failure")
        if identities["environment"] != contract.environment_identity:
            _fail("PRODUCER_ENVIRONMENT_STALE", "Executed receipt has a stale environment")
        result = _decode_object(contract.signature.args[1], receipt["result"])
        witness = _json_witness(receipt["witness"])
        if witness != receipt["witness"]:
            _fail("PRODUCER_WITNESS", "Receipt witness is not canonical JSON data")
        _check_mean_witness(checked, result, witness)
        return contract, checked, result
    failure = receipt["failure"]
    if type(failure) is not dict or set(failure) != {"code", "message"} or any(
        type(failure[key]) is not str or not failure[key] or not failure[key].isascii()
        for key in ("code", "message")
    ):
        _fail("PRODUCER_RECEIPT_FAILURE", "Failure receipt requires a bounded explicit code and message")
    if receipt["result"] is not None or receipt["witness"] is not None:
        _fail("PRODUCER_RECEIPT_STATUS", "Failed receipt cannot retain a successful result or witness")
    return contract, checked, None


def verify_receipt(receipt: dict[str, Any]) -> dict[str, Any]:
    """Check retained computational correspondence without fresh execution."""
    contract, _, _ = _check_receipt(receipt)
    return {
        "format": RECEIPT_VERIFICATION_FORMAT,
        "status": "RETAINED_COMPUTATION_CHECKED",
        "receipt_identity": receipt["receipt_identity"],
        "contract_identity": contract.identity,
        "execution_status": receipt["status"],
        "fresh_execution_established": False,
        "independent_scientific_validation_established": False,
        "external_producer_qualification_established": False,
        "qualification_status": "NOT_QUALIFIED",
    }


def canonical_receipt(receipt: dict[str, Any]) -> bytes:
    """Validate and serialize a receipt with deterministic canonical JSON."""
    _check_receipt(receipt)
    return canonical(receipt)


def replay_receipt(
    receipt: dict[str, Any],
    arguments: _Arguments,
    *,
    environment_identity: str,
) -> ProducerExecution:
    """Freshly execute and byte-compare; changed inputs are never accepted."""
    _check_receipt(receipt)
    fresh = execute_producer(
        receipt["contract"]["name"], arguments,
        environment_identity=environment_identity,
        expected_data_identity=receipt["identities"]["data"],
        contract_identity=receipt["contract"]["identity"],
    )
    if receipt["arguments"] != fresh.receipt["arguments"]:
        _fail("PRODUCER_INPUT_CHANGED", "Replay arguments differ from the retained input-data identity")
    if canonical(receipt) != canonical(fresh.receipt):
        _fail("PRODUCER_REPLAY_MISMATCH", "Fresh producer execution differs from the retained receipt")
    return fresh


_COMPARISON_SCOPE = {
    "independent_scientific_validation_established": False,
    "empirical_validation_established": False,
    "physical_qualification_established": False,
    "external_producer_qualification_established": False,
    "qualification_status": "NOT_QUALIFIED",
}


def compare_producers(left: dict[str, Any], right: dict[str, Any]) -> dict[str, Any]:
    """Compare two successful executions of distinct producers on shared input.

    Agreement means exact equality of the encoded typed results only.  Distinct
    code identities and independent witnesses do not establish implementation
    independence in the supply chain or any scientific validation.
    """
    left_contract, _, _ = _check_receipt(left)
    right_contract, _, _ = _check_receipt(right)
    if left["status"] != "EXECUTED" or right["status"] != "EXECUTED":
        _fail("PRODUCER_COMPARISON_EXECUTION", "Comparison requires two successful producer receipts")
    if left_contract.identity == right_contract.identity:
        _fail("PRODUCER_COMPARISON_PRODUCERS", "Comparison requires two distinct producer contracts")
    if left_contract.shared_contract_identity != right_contract.shared_contract_identity or (
        left_contract.signature != right_contract.signature
    ):
        _fail("PRODUCER_COMPARISON_CONTRACT", "Producers do not share the admitted typed scientific contract")
    if left["arguments"] != right["arguments"] or left["identities"]["data"] != right["identities"]["data"]:
        _fail("PRODUCER_COMPARISON_INPUT", "Producers were not executed on identical typed input data")
    if left["identities"]["environment"] != right["identities"]["environment"]:
        _fail("PRODUCER_COMPARISON_ENVIRONMENT", "Producers were not executed in the same pinned environment")
    agreement = left["result"] == right["result"]
    payload = {
        "format": COMPARISON_FORMAT,
        "status": "AGREE" if agreement else "DISAGREE",
        "shared_contract_identity": left_contract.shared_contract_identity,
        "input_data_identity": left["identities"]["data"],
        "left": {
            "receipt_identity": left["receipt_identity"],
            "contract_identity": left_contract.identity,
            "code_identity": left_contract.code_identity,
        },
        "right": {
            "receipt_identity": right["receipt_identity"],
            "contract_identity": right_contract.identity,
            "code_identity": right_contract.code_identity,
        },
        "comparison_semantics": "EXACT_TYPED_COMPUTATIONAL_EQUALITY",
        "computational_agreement": agreement,
        "producer_code_identities_distinct": left_contract.code_identity != right_contract.code_identity,
        **_COMPARISON_SCOPE,
    }
    return {**payload, "comparison_identity": raw_digest(canonical(payload))}


def canonical_comparison(comparison: dict[str, Any]) -> bytes:
    """Serialize a scoped report. Use verify_comparison to check the data and witnesses."""
    fields = {"format", "status", "shared_contract_identity", "input_data_identity", "left", "right",
              "comparison_semantics", "computational_agreement", "producer_code_identities_distinct",
              "comparison_identity", *_COMPARISON_SCOPE}
    if type(comparison) is not dict or set(comparison) != fields:
        _fail("PRODUCER_COMPARISON_FORMAT", "Expected comparison fields")
    if (any(type(comparison[key]) is not type(value) or comparison[key] != value for key, value in _COMPARISON_SCOPE.items())
            or comparison["comparison_semantics"] != "EXACT_TYPED_COMPUTATIONAL_EQUALITY"):
        _fail("PRODUCER_COMPARISON_SCOPE", "Producer comparison authority exceeds computational equality")
    if (type(comparison["computational_agreement"]) is not bool
            or comparison["status"] != ("AGREE" if comparison["computational_agreement"] else "DISAGREE")):
        _fail("PRODUCER_COMPARISON_STATUS", "Producer agreement and status differ")
    if comparison["format"] != COMPARISON_FORMAT:
        _fail("PRODUCER_COMPARISON_FORMAT", "Unknown producer comparison format")
    identity = comparison.get("comparison_identity")
    payload = {key: value for key, value in comparison.items() if key != "comparison_identity"}
    if identity != raw_digest(canonical(payload)):
        _fail("PRODUCER_COMPARISON_IDENTITY", "Producer comparison identity does not match its contents")
    return canonical(comparison)


def verify_comparison(comparison: dict[str, Any], left: dict[str, Any], right: dict[str, Any]) -> bytes:
    """Reconstruct the comparison from both typed receipts and their original arithmetic witnesses."""
    candidate = canonical_comparison(comparison)
    if candidate != canonical(compare_producers(left, right)):
        _fail("PRODUCER_COMPARISON_MISMATCH", "Report differs from the results and witnesses of the supplied producers")
    return candidate


__all__ = [
    "COMPARISON_FORMAT",
    "CONTRACT_FORMAT",
    "ENVIRONMENT_IDENTITY",
    "MAX_ELEMENTS",
    "MAX_EXACT_BITS",
    "PRODUCERS",
    "PRODUCER_BINDINGS",
    "PRODUCER_NAMES",
    "ProducerContract",
    "ProducerExecution",
    "RECEIPT_FORMAT",
    "RECEIPT_VERIFICATION_FORMAT",
    "REGISTRY_FORMAT",
    "canonical_comparison",
    "canonical_receipt",
    "compare_producers",
    "execute_producer",
    "get_producer_contract",
    "replay_receipt",
    "verify_comparison",
    "verify_receipt",
]
