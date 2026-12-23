"""Time-labelled linear output and earliest inclusive threshold enclosures."""

from scicert.numerics.threshold_time import _first_nonnegative

from .exact_wire import format_rational as wire, parse_rational as read


def _at(step, t):
    start, end = read(step["from_s"]), read(step["to_s"])
    a, b = read(step["start_value_si"]), read(step["candidate_si"])
    if t == start:
        return a, read(step["start_error_si"])
    if t == end:
        return b, read(step["end_error_si"])
    return a + (b-a)*(t-start)/(end-start), read(step["linear_error_si"])


def _first(event, steps, output):
    sign = 1 if event["direction"] == "at_or_above" else -1
    level = read(event["threshold_si"])
    earliest, certain, dependencies = None, None, []
    if event["kind"] == "sampled":
        for label in event["samples_s"]:
            row = output[label]
            dependencies.append(row["step"])
            margin = sign*(read(row["value_si"])-level)
            error = read(row["radius_si"])
            if earliest is None and margin + error >= 0:
                earliest = read(label)
            if margin - error >= 0:
                certain = read(label)
                break
    else:
        for step in steps:
            dependencies.append(step["identity"])
            start, end = read(step["from_s"]), read(step["to_s"])
            first, last = (sign*(read(step[key])-level) for key in ("start_value_si", "candidate_si"))
            error = read(step["linear_error_si"])
            if earliest is None:
                earliest = _first_nonnegative(first+error, last+error, start, end)
            if first >= read(step["start_error_si"]):
                certain = start
            else:
                certain = _first_nonnegative(first-error, last-error, start, end)
                if certain is None and last >= read(step["end_error_si"]):
                    certain = end
            if certain is not None:
                break
    result = {"id": event["id"], "kind": event["kind"], "steps": list(dict.fromkeys(dependencies)),
              "first_possible_lower_s": None if earliest is None else wire(earliest),
              "first_certain_upper_s": None if certain is None else wire(certain)}
    if earliest is None:
        result["status"] = "CONDITIONAL_NO_ATTAINMENT_ON_REQUESTED_SUPPORT"
    elif certain is None:
        result["status"] = "OPEN_ATTAINMENT"
    else:
        result["width_s"] = wire(certain - earliest)
        result["status"] = ("CONDITIONAL_TIME_BRACKET" if certain - earliest <= read(event["maximum_width_s"])
                            else "OPEN_TIME_WIDTH")
    return result


def projections(plan, labels, events):
    if plan["status"] != "CONDITIONAL_COMPLETE_GRID":
        return {"status": "OPEN_GRID", "samples": [], "events": [
            {"id": e["id"], "kind": e["kind"], "status": "OPEN_GRID"} for e in events]}
    steps = [plan["attempts"][i] for i in plan["accepted"]]
    samples = {}
    for label in labels:
        t = read(label)
        step = next(s for s in steps if read(s["from_s"]) <= t <= read(s["to_s"]))
        value, error = _at(step, t)
        samples[label] = {"time_s": label, "step": step["identity"], "value_si": wire(value),
                          "radius_si": wire(error), "method": "endpoint" if label in {
                              step["from_s"], step["to_s"]} else "linear_with_curvature"}
    return {"status": "CONDITIONAL_PROJECTION", "samples": list(samples.values()),
            "events": [_first(event, steps, samples) for event in events]}
