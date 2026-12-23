"""Bounded exact-discrete laws and deterministic sequential host sampling.

The sampler uses SHA-256 as a deterministic counter-function, never as a claim
of true randomness, independence, or empirical adequacy.  Integer rejection
sampling over the law's common denominator avoids both floating point and
inverse-CDF grid rounding.  Rejected attempts are retained, and all loops have
explicit finite bounds.  A seed is only one input to a named stream.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import hashlib
from math import gcd
import re
from typing import Any, Mapping

from ...core.codec import canonical, digest, ingress
from ...core.errors import VerificationError, require
from ...numerics.rational import format_q, rational


RESULT_FORMAT = "scicert-language-v1-stochastic-result/1"
LAW_FORMAT = "scicert-language-v1-finite-law/1"
STREAM_FORMAT = "scicert-language-v1-stream/1"
REQUEST_FORMAT = "scicert-language-v1-sampling-request/1"
STREAM_ALGORITHM = "sha256-counter-exact-rejection-categorical/v1"
STREAM_DOMAIN = b"scicert-language-v1-stochastic-stream/1\0"
MAX_SUPPORT = 256
MAX_SAMPLES = 1024
MAX_ATTEMPTS = 4096
MAX_TRACE_EVENTS = 8192
MAX_SCALAR_BITS = 256
MAX_VALUE_DEPTH = 32
MAX_VALUE_NODES = 256
MAX_VALUE_WIRE_BYTES = 8192


def _text(value: Any, code: str, *, maximum: int = 128) -> str:
    require(
        type(value) is str and 0 < len(value) <= maximum
        and all(32 <= ord(character) <= 126 for character in value),
        code,
    )
    return value


def _exact(value: Any, code: str = "EXACT_VALUE_REQUIRED") -> Fraction:
    require(type(value) in (int, Fraction), code)
    result = Fraction(value)
    require(
        max(abs(result.numerator).bit_length(), result.denominator.bit_length())
        <= MAX_SCALAR_BITS,
        "EXACT_VALUE_LIMIT",
    )
    return result


def encode_value(value: Any, _depth: int = 0, _remaining=None) -> dict[str, Any]:
    """Encode the small immutable value universe without host-number coercion."""
    require(_depth <= MAX_VALUE_DEPTH, "SUPPORT_VALUE_LIMIT")
    if _remaining is None:
        _remaining = [MAX_VALUE_NODES]
    _remaining[0] -= 1
    require(_remaining[0] >= 0, "SUPPORT_VALUE_LIMIT")
    if type(value) is bool:
        return {"kind": "bool", "value": value}
    if type(value) is int:
        require(abs(value).bit_length() <= MAX_SCALAR_BITS, "SUPPORT_VALUE_LIMIT")
        return {"kind": "integer", "value": str(value)}
    if type(value) is Fraction:
        _exact(value)
        return {"kind": "rational", "value": format_q(value)}
    if type(value) is str:
        _text(value, "SUPPORT_VALUE_TYPE", maximum=1024)
        return {"kind": "string", "value": value}
    if type(value) is tuple:
        require(len(value) <= MAX_SUPPORT, "SUPPORT_VALUE_LIMIT")
        result = {
            "kind": "tuple",
            "items": [encode_value(item, _depth + 1, _remaining) for item in value],
        }
        if _depth == 0:
            require(len(canonical(result)) <= MAX_VALUE_WIRE_BYTES, "SUPPORT_VALUE_LIMIT")
        return result
    raise VerificationError("SUPPORT_VALUE_TYPE")


def decode_value(document: Any, _depth: int = 0, _remaining=None) -> Any:
    require(_depth <= MAX_VALUE_DEPTH, "SUPPORT_VALUE_LIMIT")
    if _remaining is None:
        _remaining = [MAX_VALUE_NODES]
    _remaining[0] -= 1
    require(_remaining[0] >= 0, "SUPPORT_VALUE_LIMIT")
    require(type(document) is dict and "kind" in document, "SUPPORT_VALUE_FIELDS")
    kind = document["kind"]
    if kind == "bool":
        require(set(document) == {"kind", "value"} and type(document["value"]) is bool,
                "SUPPORT_VALUE_FIELDS")
        return document["value"]
    if kind == "integer":
        require(set(document) == {"kind", "value"} and type(document["value"]) is str,
                "SUPPORT_VALUE_FIELDS")
        token = document["value"]
        require(len(token) <= 79 and re.fullmatch(r"0|-?[1-9][0-9]*", token), "SUPPORT_VALUE_SYNTAX")
        value = int(token)
        require(abs(value).bit_length() <= MAX_SCALAR_BITS, "SUPPORT_VALUE_LIMIT")
        return value
    if kind == "rational":
        require(set(document) == {"kind", "value"} and type(document["value"]) is str,
                "SUPPORT_VALUE_FIELDS")
        return rational(document["value"], MAX_SCALAR_BITS)
    if kind == "string":
        require(set(document) == {"kind", "value"}, "SUPPORT_VALUE_FIELDS")
        return _text(document["value"], "SUPPORT_VALUE_TYPE", maximum=1024)
    if kind == "tuple":
        require(set(document) == {"kind", "items"} and type(document["items"]) is list
                and len(document["items"]) <= MAX_SUPPORT, "SUPPORT_VALUE_FIELDS")
        result = tuple(decode_value(item, _depth + 1, _remaining) for item in document["items"])
        if _depth == 0:
            require(len(canonical(document)) <= MAX_VALUE_WIRE_BYTES, "SUPPORT_VALUE_LIMIT")
        return result
    raise VerificationError("SUPPORT_VALUE_TYPE")


def _key(value: Any) -> bytes:
    return canonical(encode_value(value))


@dataclass(frozen=True)
class ProbabilityAtom:
    value: Any
    mass: Fraction

    def __post_init__(self):
        object.__setattr__(self, "mass", _exact(self.mass, "PROBABILITY_MASS_TYPE"))
        require(Fraction(0) < self.mass <= Fraction(1), "PROBABILITY_MASS_RANGE")
        encode_value(self.value)


@dataclass(frozen=True)
class FiniteLaw:
    """A normalized finite support law with strictly positive rational masses."""

    name: str
    atoms: tuple[ProbabilityAtom, ...]

    def __post_init__(self):
        _text(self.name, "LAW_NAME")
        require(type(self.atoms) is tuple and 0 < len(self.atoms) <= MAX_SUPPORT,
                "LAW_SUPPORT_LIMIT")
        seen = set()
        denominator = 1
        for atom in self.atoms:
            require(type(atom) is ProbabilityAtom, "PROBABILITY_ATOM_TYPE")
            key = _key(atom.value)
            require(key not in seen, "DUPLICATE_SUPPORT_VALUE")
            seen.add(key)
            denominator = denominator * atom.mass.denominator // gcd(
                denominator, atom.mass.denominator,
            )
            require(denominator.bit_length() <= MAX_SCALAR_BITS, "LAW_RESOURCE_LIMIT")
        require(sum((atom.mass for atom in self.atoms), Fraction(0)) == 1,
                "PROBABILITY_NORMALIZATION")
        weights = tuple(atom.mass * denominator for atom in self.atoms)
        require(all(weight.denominator == 1 for weight in weights), "LAW_INTERNAL_ERROR")
        object.__setattr__(self, "_denominator", denominator)
        object.__setattr__(self, "_weights", tuple(weight.numerator for weight in weights))

    @property
    def support(self) -> tuple[Any, ...]:
        return tuple(atom.value for atom in self.atoms)

    @property
    def denominator(self) -> int:
        return self._denominator

    @property
    def integer_weights(self) -> tuple[int, ...]:
        return self._weights

    @property
    def identity(self) -> str:
        return digest(self.to_document())

    def probability(self, value: Any) -> Fraction:
        key = _key(value)
        return sum((atom.mass for atom in self.atoms if _key(atom.value) == key), Fraction(0))

    def event_probability(self, values: tuple[Any, ...]) -> Fraction:
        require(type(values) is tuple and len(values) <= MAX_SUPPORT, "PROBABILITY_EVENT")
        keys = {_key(value) for value in values}
        return sum((atom.mass for atom in self.atoms if _key(atom.value) in keys), Fraction(0))

    def to_document(self) -> dict[str, Any]:
        return {
            "format": LAW_FORMAT,
            "name": self.name,
            "atoms": [
                {"value": encode_value(atom.value), "mass": format_q(atom.mass)}
                for atom in self.atoms
            ],
        }

    @staticmethod
    def from_document(document: Any) -> "FiniteLaw":
        require(type(document) is dict and set(document) == {"format", "name", "atoms"},
                "LAW_FIELDS")
        require(document["format"] == LAW_FORMAT, "LAW_FORMAT")
        require(type(document["atoms"]) is list
                and 0 < len(document["atoms"]) <= MAX_SUPPORT, "LAW_ATOMS")
        atoms = []
        for atom in document["atoms"]:
            require(type(atom) is dict and set(atom) == {"value", "mass"},
                    "PROBABILITY_ATOM_FIELDS")
            mass = decode_value({"kind": "rational", "value": atom["mass"]})
            atoms.append(ProbabilityAtom(decode_value(atom["value"]), mass))
        return FiniteLaw(document["name"], tuple(atoms))


@dataclass(frozen=True)
class StreamIdentity:
    """All fields are stream inputs; none establishes statistical independence."""

    stream_id: str
    dependence_group: str
    seed: str

    def __post_init__(self):
        _text(self.stream_id, "STREAM_ID")
        _text(self.dependence_group, "DEPENDENCE_GROUP")
        _text(self.seed, "STREAM_SEED", maximum=1024)

    def to_document(self) -> dict[str, Any]:
        return {
            "format": STREAM_FORMAT,
            "algorithm": STREAM_ALGORITHM,
            "stream_id": self.stream_id,
            "dependence_group": self.dependence_group,
            "seed": self.seed,
        }

    @staticmethod
    def from_document(document: Any) -> "StreamIdentity":
        require(type(document) is dict and set(document) == {
            "format", "algorithm", "stream_id", "dependence_group", "seed",
        }, "STREAM_FIELDS")
        require(document["format"] == STREAM_FORMAT, "STREAM_FORMAT")
        require(document["algorithm"] == STREAM_ALGORITHM, "STREAM_ALGORITHM")
        return StreamIdentity(document["stream_id"], document["dependence_group"], document["seed"])


@dataclass(frozen=True)
class StochasticLimits:
    max_attempts: int = 1024
    max_samples: int = 256
    max_trace_events: int = 4096

    def __post_init__(self):
        bounds = {
            "max_attempts": MAX_ATTEMPTS,
            "max_samples": MAX_SAMPLES,
            "max_trace_events": MAX_TRACE_EVENTS,
        }
        for name, upper in bounds.items():
            value = getattr(self, name)
            minimum = 1 if name == "max_trace_events" else 0
            require(type(value) is int and minimum <= value <= upper, "STOCHASTIC_LIMITS")

    def to_document(self) -> dict[str, int]:
        return {
            "max_attempts": self.max_attempts,
            "max_samples": self.max_samples,
            "max_trace_events": self.max_trace_events,
        }

    @staticmethod
    def from_document(document: Any) -> "StochasticLimits":
        require(type(document) is dict and set(document) == {
            "max_attempts", "max_samples", "max_trace_events",
        }, "STOCHASTIC_LIMIT_FIELDS")
        return StochasticLimits(**document)


@dataclass(frozen=True)
class MatchCountStop:
    """Stop before the next draw once ``count`` accepted values equal ``value``."""

    value: Any
    count: int = 1

    def __post_init__(self):
        encode_value(self.value)
        require(type(self.count) is int and 1 <= self.count <= MAX_SAMPLES, "STOP_RULE")

    def reached(self, samples: tuple[Any, ...]) -> bool:
        key = _key(self.value)
        return sum(_key(sample) == key for sample in samples) >= self.count

    def to_document(self) -> dict[str, Any]:
        return {"kind": "match_count", "value": encode_value(self.value), "count": self.count}

    @staticmethod
    def from_document(document: Any) -> "MatchCountStop | None":
        if document is None:
            return None
        require(type(document) is dict and set(document) == {"kind", "value", "count"}
                and document["kind"] == "match_count", "STOP_RULE_FIELDS")
        return MatchCountStop(decode_value(document["value"]), document["count"])


@dataclass(frozen=True)
class SamplingRequest:
    law: FiniteLaw
    stream: StreamIdentity
    sample_count: int
    stop: MatchCountStop | None = None
    limits: StochasticLimits = StochasticLimits()

    def __post_init__(self):
        require(type(self.law) is FiniteLaw and type(self.stream) is StreamIdentity,
                "SAMPLING_REQUEST")
        require(type(self.limits) is StochasticLimits, "STOCHASTIC_LIMITS")
        require(type(self.sample_count) is int and 0 <= self.sample_count <= self.limits.max_samples,
                "SAMPLE_LIMIT")
        require(self.stop is None or type(self.stop) is MatchCountStop, "STOP_RULE")

    def to_document(self) -> dict[str, Any]:
        return {
            "format": REQUEST_FORMAT,
            "law": self.law.to_document(),
            "stream": self.stream.to_document(),
            "sample_count": self.sample_count,
            "stop": None if self.stop is None else self.stop.to_document(),
            "limits": self.limits.to_document(),
        }

    @staticmethod
    def from_document(document: Any) -> "SamplingRequest":
        require(type(document) is dict and set(document) == {
            "format", "law", "stream", "sample_count", "stop", "limits",
        }, "SAMPLING_REQUEST_FIELDS")
        require(document["format"] == REQUEST_FORMAT, "SAMPLING_REQUEST_FORMAT")
        return SamplingRequest(
            FiniteLaw.from_document(document["law"]),
            StreamIdentity.from_document(document["stream"]),
            document["sample_count"],
            MatchCountStop.from_document(document["stop"]),
            StochasticLimits.from_document(document["limits"]),
        )


@dataclass(frozen=True)
class DrawAttempt:
    sample_index: int
    attempt_index: int
    counter: int
    bits: int
    word: str
    candidate: int
    denominator: int
    accepted: bool
    selected_index: int | None

    def to_document(self) -> dict[str, Any]:
        return {
            "sample_index": self.sample_index,
            "attempt_index": self.attempt_index,
            "counter": self.counter,
            "bits": self.bits,
            "word": self.word,
            "candidate": str(self.candidate),
            "uniform": format_q(Fraction(self.candidate, 1 << self.bits)),
            "denominator": str(self.denominator),
            "accepted": self.accepted,
            "selected_index": self.selected_index,
            "rejection": None if self.accepted else "candidate_outside_rank_space",
        }


@dataclass(frozen=True)
class SamplingResult:
    request: SamplingRequest
    status: str
    stop_reason: str
    samples: tuple[Any, ...]
    attempts: tuple[DrawAttempt, ...]
    trace: tuple[Mapping[str, Any], ...]

    @property
    def partial(self) -> bool:
        return self.status == "PARTIAL"

    def to_document(self) -> dict[str, Any]:
        return {
            "format": RESULT_FORMAT,
            "request": self.request.to_document(),
            "status": self.status,
            "stop_reason": self.stop_reason,
            "samples": [encode_value(sample) for sample in self.samples],
            "attempts": [attempt.to_document() for attempt in self.attempts],
            "trace": [dict(event) for event in self.trace],
        }

    def canonical_bytes(self) -> bytes:
        return canonical(self.to_document())

    @property
    def identity(self) -> str:
        return digest(self.to_document())


def _counter_word(stream: StreamIdentity, counter: int) -> bytes:
    preimage = canonical({
        "algorithm": STREAM_ALGORITHM,
        "stream_id": stream.stream_id,
        "dependence_group": stream.dependence_group,
        "seed": stream.seed,
        "counter": counter,
    })
    return hashlib.sha256(STREAM_DOMAIN + preimage).digest()


def _select_integer(law: FiniteLaw, rank: int) -> tuple[int, int, int]:
    lower = 0
    for index, weight in enumerate(law.integer_weights):
        upper = lower + weight
        if rank < upper:
            return index, lower, upper
        lower = upper
    raise VerificationError("LAW_INTERNAL_ERROR")


def categorical_inverse_cdf_reference(law: FiniteLaw, uniform: Any) -> Any:
    """Independent rational inverse-CDF route, separate from integer selection."""
    require(type(law) is FiniteLaw, "LAW_REQUIRED")
    value = _exact(uniform, "UNIFORM_TYPE")
    require(Fraction(0) <= value < Fraction(1), "UNIFORM_RANGE")
    cumulative = Fraction(0)
    for atom in law.atoms:
        cumulative += atom.mass
        if value < cumulative:
            return atom.value
    raise VerificationError("LAW_INTERNAL_ERROR")


def execute(request: SamplingRequest, *, tick=None) -> SamplingResult:
    """Run a fully traced, counter-bounded sequential sampling request."""
    require(type(request) is SamplingRequest, "SAMPLING_REQUEST")
    law, stream, limits = request.law, request.stream, request.limits
    samples: list[Any] = []
    attempts: list[DrawAttempt] = []
    trace: list[Mapping[str, Any]] = []
    match_key = _key(request.stop.value) if request.stop else None
    matches = 0

    # The extra iteration is solely for a terminal stop after the last attempt.
    for _ in range(limits.max_attempts + 1):
        if request.stop is not None and matches >= request.stop.count:
            status, reason = "STOPPED", "match_count"
            break
        if len(samples) >= request.sample_count:
            status, reason = "COMPLETE", "requested_samples"
            break
        if len(attempts) >= limits.max_attempts:
            status, reason = "PARTIAL", "attempt_limit"
            break
        # An accepted attempt needs attempt + selection events.  Reserve one
        # further slot for the mandatory terminal stopping event.
        if len(trace) + 3 > limits.max_trace_events:
            status, reason = "PARTIAL", "trace_limit"
            break

        if tick is not None:
            tick()
        attempt_index = len(attempts)
        counter = attempt_index
        bits = max(1, (law.denominator - 1).bit_length())
        word = _counter_word(stream, counter)
        candidate = int.from_bytes(word, "big") >> (256 - bits)
        accepted = candidate < law.denominator
        selected_index = None
        if accepted:
            selected_index, lower, upper = _select_integer(law, candidate)
        attempt = DrawAttempt(
            len(samples), attempt_index, counter, bits, word.hex(), candidate,
            law.denominator, accepted, selected_index,
        )
        attempts.append(attempt)
        trace.append({
            "event": "draw_attempt",
            "sample_index": attempt.sample_index,
            "attempt_index": attempt_index,
            "counter": counter,
            "candidate": str(candidate),
            "denominator": str(law.denominator),
            "accepted": accepted,
            "rejection": None if accepted else "candidate_outside_rank_space",
        })
        if accepted:
            if tick is not None:
                tick()
            value = law.atoms[selected_index].value
            samples.append(value)
            if match_key is not None and _key(value) == match_key:
                matches += 1
            trace.append({
                "event": "selection",
                "sample_index": attempt.sample_index,
                "attempt_index": attempt_index,
                "counter": counter,
                "support_index": selected_index,
                "rank": str(candidate),
                "cdf_lower": format_q(Fraction(lower, law.denominator)),
                "cdf_upper": format_q(Fraction(upper, law.denominator)),
                "value": encode_value(value),
            })

    if tick is not None:
        tick()
    trace.append({
        "event": "stop",
        "reason": reason,
        "sample_count": len(samples),
        "attempt_count": len(attempts),
        "next_counter": len(attempts),
    })
    require(len(trace) <= limits.max_trace_events, "TRACE_INTERNAL_ERROR")
    return SamplingResult(
        request, status, reason, tuple(samples), tuple(attempts), tuple(trace),
    )


def sample_sequential(
    law: FiniteLaw,
    stream: StreamIdentity,
    sample_count: int,
    *,
    stop: MatchCountStop | None = None,
    limits: StochasticLimits = StochasticLimits(),
) -> SamplingResult:
    return execute(SamplingRequest(law, stream, sample_count, stop, limits))


def replay(document: Any) -> SamplingResult:
    """Recompute a result request and reject every semantic result mutation."""
    supplied = ingress(document)
    require(type(supplied) is dict and set(supplied) == {
        "format", "request", "status", "stop_reason", "samples", "attempts", "trace",
    }, "STOCHASTIC_RESULT_FIELDS")
    require(supplied["format"] == RESULT_FORMAT, "STOCHASTIC_RESULT_FORMAT")
    fresh = execute(SamplingRequest.from_document(supplied["request"]))
    require(canonical(supplied) == fresh.canonical_bytes(), "STOCHASTIC_REPLAY_MISMATCH")
    return fresh


@dataclass(frozen=True)
class FrequencyReport:
    counts: tuple[int, ...]
    frequencies: tuple[Fraction, ...]
    absolute_errors: tuple[Fraction, ...]
    total_variation_error: Fraction

    def to_document(self) -> dict[str, Any]:
        return {
            "counts": list(self.counts),
            "frequencies": [format_q(value) for value in self.frequencies],
            "absolute_errors": [format_q(value) for value in self.absolute_errors],
            "total_variation_error": format_q(self.total_variation_error),
        }


def empirical_frequencies(law: FiniteLaw, samples: tuple[Any, ...]) -> FrequencyReport:
    """Exact descriptive frequencies, not a qualification of the sampled law."""
    require(type(law) is FiniteLaw and type(samples) is tuple
            and 0 < len(samples) <= MAX_SAMPLES, "EMPIRICAL_SAMPLE_COUNT")
    keys = [_key(sample) for sample in samples]
    support_keys = [_key(value) for value in law.support]
    require(all(key in support_keys for key in keys), "EMPIRICAL_SUPPORT")
    counts = tuple(keys.count(key) for key in support_keys)
    frequencies = tuple(Fraction(count, len(samples)) for count in counts)
    errors = tuple(abs(frequency - atom.mass)
                   for frequency, atom in zip(frequencies, law.atoms, strict=True))
    return FrequencyReport(
        counts, frequencies, errors, sum(errors, Fraction(0)) / 2,
    )


def empirical_risk(samples: tuple[Any, ...], loss) -> Fraction:
    """Exact mean loss over a nonempty finite realized tuple."""
    require(type(samples) is tuple and 0 < len(samples) <= MAX_SAMPLES
            and callable(loss), "EMPIRICAL_SAMPLE_COUNT")
    total = Fraction(0)
    for sample in samples:
        total += _exact(loss(sample), "LOSS_TYPE")
    return total / len(samples)


def expected_risk(law: FiniteLaw, losses: tuple[Any, ...]) -> Fraction:
    """Exact law-weighted risk for losses aligned with ``law.support``."""
    require(type(law) is FiniteLaw and type(losses) is tuple
            and len(losses) == len(law.atoms), "RISK_LOSS_SUPPORT")
    return sum(
        (atom.mass * _exact(loss, "LOSS_TYPE")
         for atom, loss in zip(law.atoms, losses, strict=True)),
        Fraction(0),
    )
