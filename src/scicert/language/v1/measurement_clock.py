"""Time support and publication semantics for an investigation, in integer UTC seconds.

This profile does not parse an archive policy or confer access to originals.
Author-declared times are necessary conditions. Host custody remains independent.
"""
from __future__ import annotations

from fractions import Fraction

from .ast import LanguageError, export
from .investigation_forms import insist

FORMAT = "scicert-measurement-clock/1"
MAX_INTERVALS = 4096
MAX_TIME = 2**63
PRIVATE = frozenset({"score", "confirm"})
BASE = frozenset({"origin", "sampling", "start", "stop", "lag", "missing"})
OPTIONAL = {"widths", "issued", "fit_at"}


def time_literal(kind, node):
    if kind == "widths":
        insist(node.kind == "array" and 0 < len(node["items"]) <= MAX_INTERVALS, "SUPPORT",
               f"List 1 to {MAX_INTERVALS} successive native interval widths", node)
        return [time_literal("width", n) for n in node["items"]]
    insist(node.kind == "quantity" and node["unit"] == "s" and node["text"].isdigit()
           and len(node["text"]) <= 19, "CLOCK", "Use whole, nonnegative seconds with unit [s]", node)
    value = int(node["text"])
    insist(value < MAX_TIME and (kind != "width" or value > 0), "CLOCK",
           "A timestamp must fit the clock and each interval must have positive width", node)
    return value


def _both(ok, code, message, site, other, field, pin, *, comparison=None):
    if not ok:
        error = LanguageError("INVESTIGATION_" + code, message, site.span)
        error.source_sha256 = pin
        if comparison:
            error.time_comparison = comparison
        error.related = [{"source_sha256": other["source_sha256"],
                          "span": other["source_map"]["arguments"].get(field, other["span"])}]
        raise error


def _joint(ok, code, message, args, field, related, pin):
    if not ok:
        error = LanguageError("INVESTIGATION_" + code, message, args[field].span)
        error.source_sha256 = pin
        error.related = [{"source_sha256": pin, "span": export(args[name].span)} for name in related]
        raise error


def _clock(fields, member):
    if not {"issue", "origin"}.intersection(fields):
        return None
    insist({"issue", "origin"} <= fields.keys() and fields["epoch"] == "UTC", "CLOCK",
           "Supply a UTC Unix origin and the issue offset together", member)
    issue = fields["origin"] + fields["issue"]
    reserve = Fraction(fields["reserve"])
    insist(issue < MAX_TIME and reserve.denominator == 1 and issue + reserve < MAX_TIME, "CLOCK",
           "Use a representable issue time and whole-second publication reserve", member)
    return {"format": FORMAT, "origin_utc_s": fields["origin"], "issue_utc_s": issue,
            "reserve_s": int(reserve), "schedule_slot": fields["schedule"]}


def _reading(fields, args, member, clock, pin):
    declared = (BASE | OPTIONAL).intersection(fields)
    timing = clock.get("measurement")
    if not declared and (timing is None or fields["role"] in {"fixed", "fit"}):
        return None
    _both(timing is not None and BASE <= declared, "CLOCK",
          "Pair a timed original with origin, sampling, start, stop, lag and missing policy on an explicit clock",
          member, clock, "issue", pin)
    origin, issue = timing["origin_utc_s"], timing["issue_utc_s"]
    _both(origin == fields["origin"], "ORIGIN", "Reading and timeline must share a UTC origin",
          args["origin"], clock, "origin", pin)
    kind = fields["sampling"]
    start, end = origin + fields["start"], origin + fields["stop"]
    insist(start <= end < MAX_TIME and (start == end) == (kind == "instant"), "SUPPORT",
           "Use equal endpoints only for an instantaneous reading", args["stop"])
    insist(("widths" in fields) == (kind == "mean") and ("issued" in fields) == (kind == "forecast"),
           "SUPPORT", "Specify native widths only for a mean and issuance only for a forecast", member)
    if kind == "mean":
        _joint(sum(fields["widths"]) == end - start, "SUPPORT",
               "Native means must tile the complete reporting interval exactly once",
               args, "widths", ("start", "stop"), pin)
    event = origin + fields["issued"] if kind == "forecast" else end
    ready = event + fields["lag"]
    insist(ready < MAX_TIME, "CLOCK", "Reporting delay exceeds the representable time", args["lag"])
    role = fields["role"]
    if kind == "forecast":
        _both(role == "issue" and event <= issue <= start, "FORECAST",
              "Select a forecast issued by decision time with validity beginning at or after issue",
              args["issued"], clock, "issue", pin)
    if role == "initial":
        _both(kind == "instant" and end == issue, "INITIAL", "Bind the opening state at issue",
              args["stop"], clock, "issue", pin)
    fit = {}
    if "fit_at" in fields:
        # The retrospective timestamp is a separate signed selection deadline.
        # It never moves the information cutoff used to produce the forecast.
        insist(role == "fit" and fields.get("use") == "develop", "EFFECT",
               "Reserve fit_at for development measurements with role fit", args["fit_at"])
        cutoff = origin + fields["fit_at"]
        _both(kind in {"instant", "mean"} and issue <= start <= end and issue < end, "SUPPORT",
              "A retrospective instrument must measure a post-issue point or interval",
              args["start"], clock, "issue", pin)
        _joint(ready <= cutoff < MAX_TIME, "LAG",
               "Allow for the complete observation and reporting delay by fit_at",
               args, "fit_at", ("lag", "stop"), pin)
        fit = {"fit_utc_s": cutoff}
    elif role not in PRIVATE:
        _both(event <= issue, "FUTURE", "An observation after issue cannot feed the prediction",
              args["stop"], clock, "issue", pin,
              comparison={"quantity": "event time", "observed": event, "issue": issue})
        _both(ready <= issue, "LAG", "This original cannot arrive by issue after the declared lag",
              args["lag"], clock, "issue", pin,
              comparison={"quantity": "earliest arrival", "observed": ready, "issue": issue})
    return {"format": FORMAT, **fit, "origin_utc_s": origin, "issue_utc_s": issue, "start_utc_s": start,
            "stop_utc_s": end, "event_utc_s": event, "available_utc_s": ready,
            "sampling": kind, "missing": fields["missing"], "widths_s": fields.get("widths", []),
            "phase": ("assessment" if role in PRIVATE else
                      "development" if fields.get("use") == "develop" else "prediction"),
            "decision_information": "withheld" if role in PRIVATE else
            "development_only" if fields.get("use") == "develop" else "requires_receipt",
            "read_authorized": False}


def response_spec(fields, args, payload, types, site):
    """The signed quadratic has the original dimension after division by its scale."""
    response = fields.get("response", "identity")
    insist(("scale" in args) == (response == "quadratic"), "RESPONSE",
           "Supply a positive physical scale precisely for a quadratic response", site)
    scale = None
    if response == "quadratic":
        term = args["scale"]
        insist(term.kind in {"quantity", "number"} and types["scale"] == payload
               and Fraction(term["text"]) > 0, "RESPONSE",
               "Use a positive literal in the measurement units", term)
        exact = Fraction(term["text"])
        insist(max(exact.numerator.bit_length(), exact.denominator.bit_length()) <= 4096, "LIMIT",
               "The physical scale exceeds the exact response budget", term)
        scale = str(exact)
    return {"response": response, "scale": scale, "order": "native_response_then_duration_mean"}


def lower(graph, name, fields, types, support, payload):
    op, args, member = graph.ops[name], graph.args[name], graph.members[name]
    pin, rows = graph.module.source_sha256, graph.rows
    if op == "timeline":
        return _clock(fields, member)
    if op not in {"source", "summary", "sensor", "observe"}:
        return None
    if op == "sensor":
        reading = rows[fields["readings"]]
        timing = reading.get("measurement")
        if timing is None and not {"response", "scale"}.intersection(fields):
            return None
        _both(timing is not None and timing["sampling"] != "forecast", "SUPPORT",
              "A sensor needs an explicitly timed reading", member, reading, "sampling", pin)
        spec = response_spec(fields, args, payload, types, member)
        binding = graph.applications.get(name)
        if binding:
            _both(timing["missing"] == binding.definition.report["missing"], "MISSING",
                  "The instrument and original specify different missing-value policies",
                  member, reading, "missing", pin)
        return {**timing, **spec, "reading": reading["identity"]}
    if op == "observe":
        prediction, instrument = rows[fields["prediction"]], rows[fields["sensor"]]
        left, right = prediction.get("measurement"), instrument.get("measurement")
        point = fields["operator"].endswith("_instant")
        if not left and not right and not point:
            return None
        reading = rows[instrument["fields"]["readings"]]
        _both(bool(left and right), "SUPPORT", "Give both prediction and observation a clock",
              member, reading, "sampling", pin)
        _both(left["sampling"] == right["sampling"] == ("instant" if point else "mean"), "SUPPORT",
              "Match point to point or interval mean to interval mean", member, reading, "sampling", pin)
        for field in ("origin", "start", "stop"):
            _both(left[field + "_utc_s"] == right[field + "_utc_s"], "SUPPORT",
                  f"Prediction and instrument disagree on {field}", graph.args[fields["prediction"]]["window"],
                  reading, field, pin)
        return {**right, "prediction": prediction["identity"], "instrument": instrument["identity"]}
    region = rows.get(support["region"])
    clock = rows[region["fields"]["clock"]] if region else None
    if op == "source":
        return _reading(fields, args, member, clock, pin)
    timing = clock.get("measurement") if clock else None
    mode = fields["mode"]
    if not timing:
        insist(mode != "instant", "CLOCK", "A point prediction needs an explicit issue clock", member)
        return None
    insist(fields["window"] != "horizon", "CLOCK",
           "Specify a forecast lead in seconds on an explicit clock", args["window"])
    duration = Fraction(fields["window"])
    start = timing["issue_utc_s"]
    _both(duration.denominator == 1 and timing["reserve_s"] < duration < MAX_TIME - start, "CLOCK",
          "Use a whole-second forecast window longer than the publication reserve",
          args["window"], clock, "reserve", pin)
    end = start + int(duration)
    # A future-valid forecast may already be in hand. Using it outside
    # its period of validity would silently invent the rest of the forcing.
    upstream = graph._ancestors([fields["solution"], *graph.parents[name]["value"]])
    graph.footprint += len(upstream)
    for key in sorted(upstream):
        original = rows[key]
        data = original.get("measurement", {})
        if original["operation"] == "source" and data.get("sampling") == "forecast":
            _both(data["start_utc_s"] <= start and data["stop_utc_s"] >= end,
                  "FORECAST", "The issued forcing must cover the entire simulated window",
                  args["window"], original, "start" if data["start_utc_s"] > start else "stop", pin)
    return {**timing, "sampling": mode, "start_utc_s": end if mode == "instant" else start,
            "stop_utc_s": end, "read_authorized": False}

def information(nodes):
    """An issue-time inventory of required evidence. No data or custody is inferred."""
    if not any(n["operation"] == "timeline" and "measurement" in n for n in nodes):
        return None
    result = {"prediction": [], "development": [], "assessment": [], "authorized_reads": []}
    for row in nodes:
        for read in row["reads"]:
            phase = ("assessment" if read["use"] in {"validate", "confirm"} else
                     "development" if read["use"] == "develop" else "prediction")
            timing = row.get("measurement", {}) if row["operation"] == "source" else {}
            result[phase].append({"name": row["name"], "slot": read["slot"], "role": read["role"],
                                  "earliest_utc_s": timing.get("available_utc_s"),
                                  "issue_utc_s": timing.get("issue_utc_s"),
                                  **({"fit_utc_s": timing["fit_utc_s"]} if "fit_utc_s" in timing else {}),
                                  "requires_custody": True})
    return result


def description(row):
    timing = row.get("measurement")
    if not timing:
        return ""
    stamp = "Issue " + str(timing["issue_utc_s"]) + " UTC seconds"
    if "sampling" in timing:
        stamp += f"  {timing['sampling']} {timing['start_utc_s']} to {timing['stop_utc_s']}"
    if "decision_information" in timing:
        stamp += f"  earliest {timing['available_utc_s']}  {timing['decision_information']}"
    if "fit_utc_s" in timing:
        stamp += f"  development cutoff {timing['fit_utc_s']}"
    if "response" in timing:
        stamp += "  " + timing["response"] + " response"
    return stamp
