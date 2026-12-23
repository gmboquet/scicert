"""Replay a fixed first-stop rule on an independently adopted data prefix.

The probability statement uses the existing geometric predictable confidence
sequence. Its conditional MGF and uniform numerical accuracy premises apply
to the entire registered procedure. The record cannot establish those
premises, the completeness of acquisition, or the time of protocol adoption.
"""
from collections.abc import Mapping
from fractions import Fraction

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.measures import measure_type, reading
from ..numerics.rational import format_q
from . import sequential
from .vector_observations import _digest, _fields, _label


PROTOCOL = "scicert-predictable-sequential-study/1"
REQUEST = "scicert-predictable-sequential-study-request/1"
RECORD = "scicert-predictable-sequential-record/1"
RESULT = "scicert-predictable-sequential-study-result/1"
ARGUMENTS = ("protocol_digest", "stream_digest", "quantity", "output_type", "risk")
THEOREM = "SciCert.Statistics.SequentialPredictable.stopped_coverage"


def check_arguments(value, budget=None):
    budget = budget or Budget()
    _digest(value["protocol_digest"])
    _digest(value["stream_digest"])
    _label(value["quantity"])
    measure_type(value["output_type"])
    require(0 < sequential.q(value["risk"], budget) <= 1, "SEQUENTIAL_PREDICTABLE_RISK")


def _protocol(doc, request, budget):
    _fields(doc, ("format", "stream_digest", "quantity", "claim", "stop"), "PREDICTABLE_STUDY_PROTOCOL")
    require(doc["format"] == PROTOCOL
            and all(doc[key] == request[key] for key in ("quantity", "stream_digest")),
            "PREDICTABLE_STUDY_PROTOCOL")
    claim = doc["claim"]
    sequential.check_predictable(claim, budget)
    require(all(canonical(claim[key]) == canonical(request[key]) for key in ("output_type", "risk")),
            "PREDICTABLE_STUDY_CLAIM")
    stop = doc["stop"]
    _fields(stop, ("maximum_count", "maximum_radius", "threshold"), "PREDICTABLE_STUDY_STOP")
    maximum_count = stop["maximum_count"]
    maximum_radius = sequential.q(stop["maximum_radius"], budget)
    require(type(maximum_count) is int and maximum_count > 0 and maximum_radius >= 0,
            "PREDICTABLE_STUDY_STOP")
    threshold = None if stop["threshold"] is None else sequential.q(stop["threshold"], budget)
    return claim, maximum_count, maximum_radius, threshold


def _records(doc, request, maximum_count):
    _fields(doc, ("format", "protocol_digest", "stream_digest", "observations"), "PREDICTABLE_STUDY_RECORD")
    require(doc["format"] == RECORD
            and all(doc[key] == request[key] for key in ("protocol_digest", "stream_digest")),
            "PREDICTABLE_STUDY_RECORD")
    rows = doc["observations"]
    require(type(rows) is list and len(rows) <= maximum_count, "PREDICTABLE_STUDY_COUNT")
    return rows


def _first_stop(rows, claim, maximum_count, maximum_radius, threshold, budget):
    expected_type = measure_type(claim["output_type"])
    total = Fraction(0)
    seen = set()
    for row, bound in zip(rows, sequential.predictable_prefixes(claim, len(rows), budget), strict=True):
        count = bound["count"]
        _fields(row, ("index", "sample_digest", "reading"), "PREDICTABLE_STUDY_OBSERVATION")
        require(type(row["index"]) is int and row["index"] == count, "PREDICTABLE_STUDY_SEQUENCE")
        sample = row["sample_digest"]
        _digest(sample)
        require(sample not in seen, "PREDICTABLE_STUDY_DUPLICATE_SAMPLE")
        seen.add(sample)
        output_type, value = reading(row["reading"], budget)
        require(output_type == expected_type, "PREDICTABLE_STUDY_OUTPUT_TYPE")
        total = budget.fraction(total + value)
        center = budget.fraction(total / count)
        radius = bound["radius"]
        lower = budget.fraction(center - radius)
        upper = budget.fraction(center + radius)
        relation = None
        if threshold is not None:
            if lower >= threshold:
                relation = "AT_OR_ABOVE"
            elif upper < threshold:
                relation = "STRICTLY_BELOW"
        reason = None
        if radius <= maximum_radius:
            reason = "PRECISION_MET"
        elif relation is not None:
            reason = "THRESHOLD_DECISIVE"
        elif count == maximum_count:
            reason = "OBSERVATION_LIMIT"
        if reason is not None:
            require(count == len(rows), "PREDICTABLE_STUDY_AFTER_STOP")
            return {
                "reason": reason, "count": count, "estimate": format_q(center),
                "interval": [format_q(lower), format_q(upper)], "radius": format_q(radius),
                "statistical_radius": format_q(bound["statistical_radius"]),
                "numerical_error": claim["numerical_error"],
                "cumulative_variance": format_q(bound["cumulative_variance"]),
                "threshold_relation": relation,
            }
    return None


def evaluate(request_raw, *, adopted_digest, attachments, limits=None):
    """Recompute the only report allowed by the frozen protocol and prefix."""
    budget = Budget(limits)
    limits = budget.limits
    require(type(request_raw) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(request_raw) <= limits.bytes, "BYTE_LIMIT")
    require(isinstance(attachments, Mapping), "PREDICTABLE_STUDY_ORIGINAL")
    require(raw_digest(request_raw) == adopted_digest, "PREDICTABLE_STUDY_REQUEST_PIN")
    request = decode(request_raw, limits)
    _fields(request, ("format", *ARGUMENTS, "record_digest"), "PREDICTABLE_STUDY_REQUEST")
    require(request["format"] == REQUEST, "PREDICTABLE_STUDY_REQUEST")
    check_arguments(request, budget)
    _digest(request["record_digest"])
    protocol_raw = attachments.get(request["protocol_digest"])
    record_raw = attachments.get(request["record_digest"])
    require(type(protocol_raw) is bytes and type(record_raw) is bytes, "PREDICTABLE_STUDY_ORIGINAL")
    require(len(request_raw) + len(protocol_raw) + len(record_raw) <= limits.bytes, "BYTE_LIMIT")
    require(raw_digest(protocol_raw) == request["protocol_digest"]
            and raw_digest(record_raw) == request["record_digest"], "PREDICTABLE_STUDY_ORIGINAL")
    claim, maximum_count, maximum_radius, threshold = _protocol(decode(protocol_raw, limits), request, budget)
    observations = _records(decode(record_raw, limits), request, maximum_count)
    stopped = _first_stop(observations, claim, maximum_count, maximum_radius, threshold, budget)
    return {
        "format": RESULT, "request_digest": adopted_digest,
        **{key: request[key] for key in (*ARGUMENTS, "record_digest")},
        "status": "STOPPED" if stopped is not None else "INCOMPLETE_PREFIX",
        "observed_count": len(observations), "stopped_report": stopped,
        "coverage_scope": "time-uniform-for-one-registered-mean",
        "coverage_theorem": THEOREM, "coverage_assumptions": list(sequential.PREDICTABLE_ASSUMPTIONS),
        "realized_target_membership": None, "actual_study_sampling_established": False,
        "native_record_replay_established": False,
    }


def evaluate_source(value, store, request_raw):
    request = decode(request_raw)
    require(type(request) is dict and all(canonical(request.get(key)) == canonical(value[key]) for key in ARGUMENTS),
            "SCIENTIFIC_PREDICTABLE_STUDY_TARGET")
    return evaluate(request_raw, adopted_digest=raw_digest(request_raw), attachments=store)
