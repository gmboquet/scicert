"""Lower a scientist's finite sampling experiment and replay its independently adopted request.

A stream and all its limits are explicit source data. The independent host request
fixes the same law (including its ordering), stream, stop and limits. The language
produces a reproducible deterministic realization of that request. A partial result
retains its trace and elapsed draws; it carries no claim of independence or coverage.
"""
from ...core.budget import Limits
from ...core.codec import canonical, decode, raw_digest
from ...core.errors import require
from ...numerics.rational import rational
from . import stochastic as sampling


FORMAT = "scicert-language-finite-sampling/1"
REQUEST_LIMITS = Limits(bytes=128_000, nodes=16_384, depth=16, string_chars=1024)
SOURCE_LIMITS = {"max_attempts":512, "max_samples":256, "max_trace_events":1025}


def _fields(value, keys, code):
    require(type(value) is dict and set(value) == set(keys), code)


def _count(value):
    if type(value) is int:
        return value
    number = rational(value, 64)
    require(number.denominator == 1, "STOCHASTIC_SOURCE_INTEGER")
    return number.numerator


def lower(value):
    """Return the admitted immutable request. This step consumes no stream words."""
    _fields(value, ("format","law","stream","sample_count","stop","limits"), "STOCHASTIC_SOURCE")
    require(value["format"] == FORMAT, "STOCHASTIC_SOURCE")
    law = value["law"]
    _fields(law, ("name","outcomes","masses"), "STOCHASTIC_SOURCE_LAW")
    outcomes, masses = law["outcomes"], law["masses"]
    require(type(outcomes) is list and type(masses) is list and 0 < len(outcomes) == len(masses) <= sampling.MAX_SUPPORT
            and all(type(outcome) is str and 0 < len(outcome) <= 128 for outcome in outcomes), "STOCHASTIC_SOURCE_LAW")
    atoms = tuple(sampling.ProbabilityAtom(v, rational(p, sampling.MAX_SCALAR_BITS)) for v,p in zip(outcomes,masses,strict=True))
    law = sampling.FiniteLaw(law["name"], atoms)
    stream = value["stream"]
    _fields(stream, ("algorithm","stream_id","dependence_group","seed"), "STOCHASTIC_SOURCE_STREAM")
    stream = sampling.StreamIdentity.from_document({"format":sampling.STREAM_FORMAT,**stream})
    stop = value["stop"]
    require(type(stop) is dict, "STOCHASTIC_SOURCE_STOP")
    if stop.get("kind") == "fixed_count":
        _fields(stop, ("kind",), "STOCHASTIC_SOURCE_STOP")
        stop = None
    else:
        _fields(stop, ("kind","value","count"), "STOCHASTIC_SOURCE_STOP")
        require(stop["kind"] == "match_count" and stop["value"] in outcomes, "STOCHASTIC_SOURCE_STOP")
        stop = sampling.MatchCountStop(stop["value"], _count(stop["count"]))
    limits = value["limits"]
    _fields(limits, SOURCE_LIMITS, "STOCHASTIC_SOURCE_LIMITS")
    limits = {field:_count(limits[field]) for field in SOURCE_LIMITS}
    require(all(limits[k] <= maximum for k,maximum in SOURCE_LIMITS.items()), "STOCHASTIC_SOURCE_LIMITS")
    return sampling.SamplingRequest(law, stream, _count(value["sample_count"]), stop, sampling.StochasticLimits(**limits))


def evaluate(value, request):
    """Execute only after the original external request agrees with every source parameter."""
    require(type(request) is bytes, "SCIENTIFIC_INDEPENDENT_REQUEST_REQUIRED")
    declared = lower(value)
    adopted = decode(request, REQUEST_LIMITS)
    require(canonical(adopted,REQUEST_LIMITS) == canonical(declared.to_document(),REQUEST_LIMITS),
            "STOCHASTIC_SOURCE_REQUEST_MISMATCH")
    result = sampling.execute(declared)
    return {"status":result.status, "request_digest":raw_digest(request), "stream_algorithm":sampling.STREAM_ALGORITHM,
            "attempt_count":len(result.attempts), "sample_count":len(result.samples), "result":result.to_document(),
            "frequency_diagnostic":sampling.empirical_frequencies(declared.law,result.samples).to_document() if result.samples else None,
            "scope":"deterministic-replay-of-one-adopted-finite-discrete-experiment",
            "physical_randomness_established":False,"statistical_independence_established":False,
            "unbiased_stopped_estimation_established":False,"population_coverage_established":False,
            "native_verification_established":False,"scientific_qualification_established":False}
