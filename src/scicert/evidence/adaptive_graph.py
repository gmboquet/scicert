"""Review the first decision of a finite two-experiment adaptive graph."""

from ..core.budget import Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from .geolean_handoff_common import fields


REQUEST = "scicert-adaptive-graph-request/1"
REVIEW = "scicert-adaptive-graph-review/1"
POLICY = "best-observed-score-with-lexical-ties/1"
REALIZATION = "scicert-adaptive-graph-realization/1"


def review_adaptive_graph(request_raw, events_raw, *, adopted_request_sha256, limits=None):
    """Reconstruct one authorized refinement from separately selected originals."""
    limits = limits or Limits()
    request = fields(
        decode(request_raw, limits),
        ("format", "policy", "initial_tasks", "events_sha256", "max_requests", "max_events"),
        "ADAPTIVE_GRAPH_REQUEST",
    )
    request_pin = raw_digest(request_raw)
    require(request_pin == adopted_request_sha256, "ADAPTIVE_GRAPH_REQUEST_SELECTION")
    require(request["format"] == REQUEST and request["policy"] == POLICY, "ADAPTIVE_GRAPH_POLICY")
    initial = request["initial_tasks"]
    require(type(initial) is list and len(initial) == 2
            and all(type(task) is str and task.isidentifier() for task in initial)
            and len(set(initial)) == 2, "ADAPTIVE_GRAPH_TASKS")
    max_requests, max_events = request["max_requests"], request["max_events"]
    require(type(max_requests) is int and 2 <= max_requests <= 3
            and type(max_events) is int and 3 <= max_events <= 4, "ADAPTIVE_GRAPH_LIMITS")
    events = decode(events_raw, limits)
    events_pin = raw_digest(events_raw)
    require(events_pin == request["events_sha256"], "ADAPTIVE_GRAPH_EVENTS_SELECTION")
    require(type(events) is list and 3 <= len(events) <= max_events, "ADAPTIVE_GRAPH_EVENT_LIMIT")

    for sequence, task in enumerate(initial, 1):
        launch = fields(events[sequence - 1], ("sequence", "kind", "task"), "ADAPTIVE_GRAPH_LAUNCH")
        require(type(launch["sequence"]) is int and launch["sequence"] == sequence
                and launch["kind"] == "launch" and launch["task"] == task, "ADAPTIVE_GRAPH_LAUNCH")

    finished = set()
    for sequence, value in enumerate(events[2:], 3):
        completion = fields(value, ("sequence", "kind", "task", "score")
                            if type(value) is dict and value.get("kind") == "success"
                            else ("sequence", "kind", "task"), "ADAPTIVE_GRAPH_COMPLETION")
        task = completion["task"]
        require(type(completion["sequence"]) is int and completion["sequence"] == sequence
                and task in initial and task not in finished, "ADAPTIVE_GRAPH_COMPLETION")
        require(completion["kind"] == "failure"
                or (completion["kind"] == "success" and type(completion["score"]) is int),
                "ADAPTIVE_GRAPH_COMPLETION")
        finished.add(task)

    # All completions bind to the original history. The decision at sequence
    # three observes exactly one completion, even if the other score arrives later.
    first = events[2]
    winner = first["task"] if first["kind"] == "success" else None
    action = "explore" if winner is None else f"refine:{winner}"
    decision = {
        "policy": POLICY,
        "cutoff_sequence": 3,
        "prefix_sha256": raw_digest(canonical(events[:3], limits)),
        "used_result_sequences": [3] if winner is not None else [],
        "pending": [task for task in initial if task != first["task"]],
        "failed": [first["task"]] if winner is None else [],
        "next_action": action,
    }
    remaining = max_requests - len(initial)
    selection = {"request": action, "depends_on": winner} if winner is not None and remaining else None
    status = "PREPARED"
    if winner is None:
        status = "OPEN"
    elif selection is None:
        status = "RESOURCE_LIMIT"
    return {
        "format": REVIEW,
        "status": status,
        "request_sha256": request_pin,
        "events_sha256": events_pin,
        "decision": decision,
        "observed_events": len(events),
        "max_events": max_events,
        "max_requests": max_requests,
        "requests_remaining": remaining,
        "selected_request": selection,
        "authority": {"refinement_executed": False, "statistical_independence": False,
                      "scientific_qualification": False},
    }


def review_adaptive_realization(review, selected_events_raw, realization_raw, *, limits):
    """Check a retained history against the already validated first decision."""
    code = "ADAPTIVE_GRAPH_REALIZATION"
    selected_events = decode(selected_events_raw, limits)
    observed = fields(decode(realization_raw, limits),
                      ("format", "request_sha256", "initial_events_sha256", "max_total_events", "events"), code)
    require(observed["format"] == REALIZATION and observed["request_sha256"] == review["request_sha256"]
            and observed["initial_events_sha256"] == review["events_sha256"]
            and raw_digest(selected_events_raw) == review["events_sha256"], code + "_SELECTION")
    events, max_events = observed["events"], observed["max_total_events"]
    length = len(selected_events)
    # The original max_events bounds the two initial jobs' history. The
    # installed selection separately caps the complete three-instance history.
    require(type(events) is list and type(max_events) is int and length <= len(events) <= max_events <= 6,
            code + "_EVENTS")
    require(canonical(events[:length], limits) == canonical(selected_events, limits), code + "_PREFIX")
    instances = {
        event["task"]: {"launch_sequence": event["sequence"], "depends_on": None,
                        "completion_sequence": None, "status": "PENDING"}
        for event in selected_events[:2]
    }
    selected = review["selected_request"]
    refinement = None
    initial_event_count = len(instances)
    for sequence, event in enumerate(events[2:], 3):
        require(type(event) is dict and type(event.get("sequence")) is int and event["sequence"] == sequence,
                code + "_SEQUENCE")
        kind = event.get("kind")
        if kind == "launch":
            fields(event, ("sequence", "kind", "task", "depends_on", "decision_prefix_sha256"), code + "_LAUNCH")
            require(refinement is None and selected is not None and review["requests_remaining"] == 1
                    and event["task"] == selected["request"] and event["depends_on"] == selected["depends_on"]
                    and event["decision_prefix_sha256"] == review["decision"]["prefix_sha256"],
                    code + "_LAUNCH")
            refinement = selected["request"]
            instances[refinement] = {"launch_sequence": sequence, "depends_on": selected["depends_on"],
                                     "completion_sequence": None, "status": "PENDING"}
            continue
        success = kind == "success"
        fields(event, ("sequence", "kind", "task", "score") if success else ("sequence", "kind", "task"),
               code + "_COMPLETION")
        task = event["task"]
        require((kind == "failure" or (success and type(event["score"]) is int))
                and type(task) is str and task in instances and instances[task]["status"] == "PENDING",
                code + "_COMPLETION")
        if task != refinement:
            initial_event_count += 1
            require(initial_event_count <= review["max_events"], code + "_EVENTS")
        instances[task]["status"] = "SUCCEEDED" if success else "FAILED"
        instances[task]["completion_sequence"] = sequence
    return {
        "realization_sha256": raw_digest(realization_raw),
        "decision_prefix_sha256": review["decision"]["prefix_sha256"],
        "max_total_events": max_events,
        "events": events,
        "instances": instances,
        "pending": [task for task, instance in instances.items() if instance["status"] == "PENDING"],
        "failed": [task for task, instance in instances.items() if instance["status"] == "FAILED"],
        "selected_refinement": selected,
        "observed_refinement": refinement,
        "requests_remaining": review["max_requests"] - len(instances),
    }
