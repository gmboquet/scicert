"""Bind admitted source sampling and its bounded counter history to a governed campaign."""

import re

from ...core.codec import canonical, decode, raw_digest
from ...core.errors import require
from . import stochastic
from .stochastic_source import REQUEST_LIMITS, SOURCE_LIMITS


IDENTITY_ROLE = "finite_sampling_requests"
MAX_BINDINGS = 8
MAX_TOTAL_ATTEMPTS = SOURCE_LIMITS["max_attempts"]
_CODE = "CAMPAIGN_SOURCE_SAMPLING"
_BINDING = re.compile(r"[A-Za-z_][A-Za-z_0-9]{0,127}")


def valid_binding(name):
    return type(name) is str and _BINDING.fullmatch(name) is not None


def selected_requests(originals, execution):
    """Reopen all independent requests before protected access or generator evaluation."""
    require(type(originals) is dict and 0 < len(originals) <= MAX_BINDINGS
            and all(valid_binding(name) and type(raw) is bytes for name, raw in originals.items()), _CODE)
    requests, pins = {}, {}
    for name, raw in sorted(originals.items()):
        request = stochastic.SamplingRequest.from_document(decode(raw, REQUEST_LIMITS))
        require(all(getattr(request.limits, key) <= value for key, value in SOURCE_LIMITS.items()), _CODE)
        requests[name] = request
        pins[name] = raw_digest(raw)
    require(sum(item.limits.max_attempts for item in requests.values()) <= MAX_TOTAL_ATTEMPTS
            and dict(execution.data).get(IDENTITY_ROLE) == raw_digest(canonical(pins)), _CODE)
    return requests, pins


def retained_draws(report, originals, execution, expected_pins):
    """Check the exact source result and retain every generated attempt in stream order."""
    requests, pins = selected_requests(originals, execution)
    require(pins == expected_pins == report["request"]["verification_requests_sha256"], _CODE)
    verification = report["evidence"]["verification"]
    if verification is None:
        require(report["layers"]["verify"]["status"] != "VERIFICATION_COMPLETED", _CODE)
        return ()
    results = verification["results"]
    observed = {name for name, finding in results.items() if type(finding) is dict and "finite_sampling" in finding}
    require(observed == pins.keys(), _CODE)
    records = []
    for name, request in requests.items():
        selected = results[name]["finite_sampling"]
        require(selected["request_digest"] == pins[name], _CODE)
        result = stochastic.replay(selected["result"])
        require(result.request.to_document() == request.to_document()
                and selected["status"] == result.status
                and selected["attempt_count"] == len(result.attempts)
                and selected["sample_count"] == len(result.samples), _CODE)
        records.append({
            "binding": name, "request_sha256": pins[name], "result_sha256": raw_digest(result.canonical_bytes()),
            "law_sha256": raw_digest(canonical(request.law.to_document())),
            "stream_sha256": raw_digest(canonical(request.stream.to_document())),
            "status": result.status, "stop_reason": result.stop_reason,
            "sample_count": len(result.samples), "attempts": [
                {"counter": row.counter, "accepted": row.accepted,
                 "sha256": raw_digest(canonical(row.to_document()))}
                for row in result.attempts
            ],
            "physical_randomness_established": False, "statistical_independence_established": False,
        })
    return tuple(records)
