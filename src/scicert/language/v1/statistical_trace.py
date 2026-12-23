"""Bind an adopted statistical trace to an executed finite-law source program."""

import re

from ...core.budget import Budget
from ...core.codec import canonical, decode, raw_digest
from ...core.errors import require
from ...core.measures import measure_type
from ...evidence.geolean_handoff_common import fields
from ...evidence.language_statistics import prepare_original_language_statistics
from ...numerics.rational import rational
from . import api, stochastic
from .stochastic_source import REQUEST_LIMITS

METHOD = "scicert-language-weighted-counter-method/1"
RESULT = "scicert-language-executed-statistical-preparation/1"
_IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z_0-9]{0,511}")


def source_index(raw):
    return {"bytes": len(raw), "sha256": raw_digest(raw)}


def counter_state(origin, counter):
    """A deterministic counter coordinate, distinct from an independence warrant."""
    return {"format": "scicert-language-counter-state/1", "origin": origin, "next_counter": counter}


def attempt_capture(execution, attempt, before, after, draw, *, opened_at, available_at):
    """Describe the exact output of one attempt at its externally supplied times."""
    return {"format": "scicert-language-counter-capture/1", "execution": execution,
            "attempt": attempt, "opened_at": opened_at, "available_at": available_at,
            "before_state": before, "after_state": after, "draw": draw}


def stopping_record(request):
    return {"format": "scicert-language-counter-stopping/1", "sample_count": request["sample_count"],
            "limit": request["limits"], "rule": request["stop"]}


def score_estimand(score_binding, law):
    """Describe the dimensionless weighted estimand evaluated by the source."""
    return {"format": "scicert-language-counter-score-estimand/1", "score_binding": score_binding,
            "law": law, "target": "weighted-source-score"}


def _check_method(raw, sampling_request, budget):
    code = "LANGUAGE_STATISTICS_SOURCE_METHOD"
    method = fields(decode(raw, budget.limits), ("format", "sampling_binding", "score_binding", "sampling_request"),
                    code)
    require(method["format"] == METHOD and method["sampling_request"] == source_index(sampling_request), code)
    require(all(type(method[role]) is str and _IDENTIFIER.fullmatch(method[role])
                for role in ("sampling_binding", "score_binding")), code)
    return method


def capture_finite_statistical_source(source, sampling_request, *, sampling_binding, score_binding, dependencies=()):
    """Execute a source-authored finite sampler and an exact score table through the public workflow."""
    workflow = api.run_workflow(source, dependencies=dependencies, binding=score_binding,
                                requests={sampling_binding: sampling_request})
    evidence = workflow["evidence"]
    execution, verification = evidence.get("execution"), evidence.get("verification")
    code = "LANGUAGE_STATISTICS_SOURCE_EXECUTION"
    require(type(execution) is dict and execution.get("outcome") == "SUCCESS"
            and type(verification) is dict and evidence.get("compilation") is not None
            and workflow["layers"]["replay"]["status"] == "REPLAYED", code)
    binding = verification["results"].get(sampling_binding)
    experiment = binding.get("finite_sampling") if type(binding) is dict else None
    require(type(experiment) is dict and experiment.get("request_digest") == raw_digest(sampling_request)
            and experiment.get("status") in ("COMPLETE", "STOPPED", "PARTIAL"), code)
    adopted = decode(sampling_request, REQUEST_LIMITS)
    result = experiment["result"]
    require(result["request"] == adopted, "LANGUAGE_STATISTICS_SOURCE_EXECUTION")
    law = stochastic.FiniteLaw.from_document(adopted["law"])
    labels = [atom.value for atom in law.atoms]
    value = execution["value"]
    require(type(value) is dict and value.get("kind") == "record" and all(type(label) is str for label in labels),
            "LANGUAGE_STATISTICS_SOURCE_SCORES")
    scores = fields(value["fields"], labels, "LANGUAGE_STATISTICS_SOURCE_SCORES")
    for score in scores.values():
        fields(score, ("kind", "value"), "LANGUAGE_STATISTICS_SOURCE_SCORES")
        require(score["kind"] == "number", "LANGUAGE_STATISTICS_SOURCE_SCORES")
        rational(score["value"], 256)
    return {"compilation": evidence["compilation"], "execution": execution, "request": adopted,
            "result": result, "scores": {label: score["value"] for label, score in scores.items()}}


def _scope_originals(scope, capture, source, budget):
    """Distinguish source, compilation artifact, typed law and execution identities."""
    limits = budget.limits
    require(scope["program"] == source_index(source)
            and scope["candidate"] == source_index(canonical(capture["compilation"], limits))
            and scope["law"] == source_index(canonical(capture["request"]["law"], limits))
            and measure_type(scope["output_type"]) == ("difference", (0,) * 7, None),
            "LANGUAGE_STATISTICS_SOURCE_SCOPE")
    return source_index(canonical(capture["execution"], limits))


def _stream(declaration, capture, budget):
    limits = budget.limits
    native = capture["request"]["stream"]
    origin = source_index(canonical(native, limits))
    generator = source_index(canonical({"algorithm": native["algorithm"]}, limits))
    initial = source_index(canonical(counter_state(origin, 0), limits))
    streams = declaration["streams"]
    require(len(streams) == 1 and streams[0]["origin"] == origin and streams[0]["generator"] == generator
            and streams[0]["initial_state"] == initial, "LANGUAGE_STATISTICS_SOURCE_STREAM")
    return origin


def _match_attempts(declaration, trace, capture, origin, execution, budget):
    limits = budget.limits
    requested, result = capture["request"], capture["result"]
    attempts = result["attempts"]
    slots, stopping = declaration["slots"], declaration["stopping"]
    stop_original = source_index(canonical(stopping_record(requested), limits))
    fixed = stopping["kind"] == "fixed"
    require(len(slots) == requested["limits"]["max_attempts"]
            and (requested["stop"] is None) == fixed
            and (not fixed or requested["sample_count"] >= len(slots))
            and stopping["original" if fixed else "rule"] == stop_original,
            "LANGUAGE_STATISTICS_SOURCE_STOPPING")
    require(trace["attempted"] == len(attempts), "LANGUAGE_STATISTICS_SOURCE_ATTEMPTS")
    scores = [rational(value, 256) for value in capture["scores"].values()]
    minimum, maximum = min(scores), max(scores)
    for position, (row, slot) in enumerate(zip(trace["rows"], slots, strict=True)):
        budget.tick()
        require(slot["draw_ordinal"] == position, "LANGUAGE_STATISTICS_SOURCE_ORDINAL")
        fallback = slot["fallback"]
        require(rational(fallback["lower"], 256) <= minimum <= maximum <= rational(fallback["upper"], 256),
                "LANGUAGE_STATISTICS_SOURCE_FALLBACK")
        outcome = row["outcome"]
        if position >= len(attempts):
            require(outcome["kind"] == "pending", "LANGUAGE_STATISTICS_SOURCE_ATTEMPTS")
            continue
        attempt = attempts[position]
        before = source_index(canonical(counter_state(origin, position), limits))
        after = source_index(canonical(counter_state(origin, position + 1), limits))
        draw = source_index(canonical(attempt, limits))
        actual = outcome["capture"]
        require(actual["before_state"] == before and actual["after_state"] == after and actual["draw"] == draw,
                "LANGUAGE_STATISTICS_SOURCE_DRAW")
        original = attempt_capture(execution, position, before, after, draw,
                                   opened_at=actual["opened_at"], available_at=actual["available_at"])
        require(actual["original"] == source_index(canonical(original, limits)),
                "LANGUAGE_STATISTICS_SOURCE_CAPTURE")
        if attempt["accepted"]:
            sample = result["samples"][attempt["sample_index"]]["value"]
            score = capture["scores"][sample]
            require(outcome["kind"] == "completed" and outcome["band"] == {"lower": score, "upper": score},
                    "LANGUAGE_STATISTICS_SOURCE_SCORE")
        else:
            require(outcome["kind"] == "failed" and outcome["reason"] == "unavailable_input",
                    "LANGUAGE_STATISTICS_SOURCE_REJECTION")


def prepare_executed_language_statistics(source, sampling_request, request, trace, report, *,
                                         adopted_request_sha256, originals, dependencies=(), budget=None):
    """Check each retained slot against the actual compiler, score and sampling execution."""
    budget = budget or Budget()
    require(type(source) is bytes and type(sampling_request) is bytes, "LANGUAGE_STATISTICS_SOURCE_ORIGINALS")
    require(len(source) + len(sampling_request) <= budget.limits.bytes, "BYTE_LIMIT")
    prepared = prepare_original_language_statistics(
        request, trace, report, adopted_request_sha256=adopted_request_sha256, originals=originals, budget=budget,
    )
    # This source profile defines a stopping rule, but no issuance operation.
    require(prepared["issued_slot"] is None, "LANGUAGE_STATISTICS_SOURCE_ISSUANCE")
    declaration = prepared["declaration"]
    scope = declaration["originals"]
    require(scope["program"] == source_index(source), "LANGUAGE_STATISTICS_SOURCE_SCOPE")
    method_raw = originals[scope["method"]["sha256"]]
    require(type(method_raw) is bytes and source_index(method_raw) == scope["method"],
            "LANGUAGE_STATISTICS_SOURCE_METHOD")
    method = _check_method(method_raw, sampling_request, budget)
    estimand = score_estimand(method["score_binding"], scope["law"])
    require(scope["estimand"] == source_index(canonical(estimand, budget.limits)),
            "LANGUAGE_STATISTICS_SOURCE_ESTIMAND")
    capture = capture_finite_statistical_source(
        source, sampling_request, sampling_binding=method["sampling_binding"], score_binding=method["score_binding"],
        dependencies=dependencies,
    )
    execution = _scope_originals(scope, capture, source, budget)
    origin = _stream(declaration, capture, budget)
    _match_attempts(declaration, decode(trace, budget.limits), capture, origin, execution, budget)
    return {
        **prepared, "format": RESULT, "execution_original": execution,
        "sampling_request": source_index(sampling_request),
        "sampler_result_sha256": raw_digest(canonical(capture["result"], budget.limits)),
        "counter_execution_correspondence_checked": True,
        "verified_compilation_established": False, "statistical_independence_established": False,
    }
