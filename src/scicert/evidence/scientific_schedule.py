"""Replay the typed DF04 static and temporal host arithmetic over selected originals."""

from collections.abc import Mapping

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.coupled_exchange import PACKET, REQUEST, produce_coupled_exchange_packet, verify_coupled_exchange
from ..numerics.rational import format_q, rational
from .geolean_handoff_common import LIMITS, fields, original_reader, verify_source_index


SELECTION = "geolean-scientific-schedule-selection/1"
REPORT = "geolean-scientific-schedule-report/1"
OBSERVED_TRACE = "scicert-temporal-schedule-observed-trace/1"
PREFIX = "SCIENTIFIC_SCHEDULE"
_HEADER = {"format", "kind", "method"}
_WORK = ("draw_calls", "solver_steps")
_TEMPORAL_SELECTION = _HEADER | {"horizon", "planned_stages", "initial_reference", "maximum_error", "procedure"}
_OBSERVED_FIELDS = ("initial_field", "observed_stages", "attempts")


def _natural(value, code):
    require(type(value) is int and 0 <= value <= 65535, code)
    return value


def _pair(value, code):
    require(type(value) is list and len(value) == 2, code)
    return value


def _q(value, budget):
    return budget.fraction(rational(value, budget.limits.input_integer_bits))


def _static_result(system, budget):
    fields(system, ("total", "difference", "fixed_left"), "SCIENTIFIC_SCHEDULE_STATIC")
    total, difference = (_q(system[key], budget) for key in ("total", "difference"))
    left = budget.fraction((total + difference) / 2)
    right = budget.fraction((total - difference) / 2)
    fixed = system["fixed_left"]
    result = {"kind": "solution", "left": format_q(left), "right": format_q(right)}
    if fixed is not None and _q(fixed, budget) != left:
        result = {"kind": "infeasible"}
    return result


def _static(selection, report, budget):
    code = "SCIENTIFIC_SCHEDULE_STATIC"
    fields(selection, _HEADER | {"system"}, code)
    fields(report, _HEADER | {"system", "result"}, code)
    system = selection["system"]
    result = _static_result(system, budget)
    require(report["system"] == system and report["result"] == result, code)
    return {"system": system, "result": result}


def produce_static_scientific_schedule(selection_raw, method_raw, *, adopted_digest, method_digest):
    """Generate the static report from the exact selected system and method without a clock."""
    code = "SCIENTIFIC_SCHEDULE_STATIC"
    require(raw_digest(selection_raw) == adopted_digest, code + "_SELECTION")
    selection = fields(decode(selection_raw, LIMITS), _HEADER | {"system"}, code)
    require(selection["format"] == SELECTION and selection["kind"] == "static", code)
    require(0 < len(method_raw) <= LIMITS.bytes and raw_digest(method_raw) == method_digest
            and selection["method"] == {"sha256": method_digest, "bytes": len(method_raw)}, code + "_METHOD")
    system = selection["system"]
    report = {"format": REPORT, "kind": "static", "method": selection["method"],
              "system": system, "result": _static_result(system, Budget(LIMITS))}
    return canonical(report, LIMITS) + b"\n"


def _port(value, index):
    code = "SCIENTIFIC_SCHEDULE_PORT"
    fields(value, ("original", "signal"), code)
    index(value["original"])
    signal = fields(value["signal"], ("observable", "unit", "chart"), code)
    for ref in signal.values():
        index(ref)


def _links(planned, observed, index):
    code = "SCIENTIFIC_SCHEDULE_LINKS"
    components = _pair(planned["components"], code)
    incoming = _pair(planned["incoming"], code)
    for component in components:
        fields(component, ("model", "input", "output"), code)
        index(component["model"])
        _port(component["input"], index)
        _port(component["output"], index)
        require(component["input"]["original"] != component["output"]["original"], code)
    require(components[0]["model"] != components[1]["model"], code)
    for number, link in enumerate(incoming):
        fields(link, ("original", "sender", "receiver"), code)
        index(link["original"])
        require(link["sender"] == components[1 - number]["output"]
                and link["receiver"] == components[number]["input"]
                and link["sender"]["signal"] == link["receiver"]["signal"], code)
    require(incoming[0]["original"] != incoming[1]["original"]
            and observed["incoming"] == [link["original"] for link in incoming], code)


def _exchange(selection, report, index, budget, *, produce=False):
    code = "SCIENTIFIC_SCHEDULE_HORIZON"
    horizon = fields(selection["horizon"],
                     ("clock", "initial", "opening", "closing", "stages", "maximum_stages"), code)
    require(horizon == report["horizon"], code)
    index(horizon["clock"])
    index(horizon["initial"])
    rows, planned, observed = horizon["stages"], selection["planned_stages"], report["observed_stages"]
    maximum = _natural(horizon["maximum_stages"], code)
    require(all(type(items) is list for items in (rows, planned, observed))
            and 0 < len(rows) == len(planned) == len(observed) <= maximum, code)

    attachments = {}

    def projection(document_format, **data):
        raw = canonical({"format": document_format, **data}, budget.limits)
        digest = raw_digest(raw)
        attachments[digest] = raw
        return {"digest": digest, "bytes": len(raw)}

    # The original schedule carries exact signal/port identities. The existing
    # arithmetic checker receives a dimensionless, derived coordinate encoding.
    scope = {"components": ["left", "right"], "frame": "schedule-coordinates", "unit": [0] * 7}
    clock = projection("scicert-affine-exchange-clock/1", start=horizon["opening"], finish=horizon["closing"])
    initial = projection("scicert-affine-exchange-initial/1", **scope,
                         clock_digest=clock["digest"], values=report["initial_field"])
    requested, recorded = [], []
    for key, plan, observation in zip(rows, planned, observed, strict=True):
        fields(key, ("model", "exchange", "start", "finish"), code)
        index(key["model"])
        index(key["exchange"])
        fields(plan, ("key", "components", "incoming", "operator"), code)
        fields(observation, ("key", "incoming", "received", "after"), code)
        require(plan["key"] == observation["key"] == key, code)
        _links(plan, observation, index)
        operator = fields(plan["operator"], ("matrix", "offset"), "SCIENTIFIC_SCHEDULE_OPERATOR")
        a, b = [_pair(row, code) for row in _pair(operator["matrix"], code)]
        model = projection("scicert-affine-exchange-model/1", **scope,
                           own=[a[0], b[1]], cross=[a[1], b[0]], forcing=operator["offset"])
        times = {"start": key["start"], "finish": key["finish"]}
        values = {"received": observation["received"], "after": observation["after"]}
        exchange = projection("scicert-affine-exchange-observation/1", clock_digest=clock["digest"],
                              model_digest=model["digest"], **times, **values)
        requested.append({"model_digest": model["digest"], "exchange_digest": exchange["digest"], **times})
        recorded.append({"model": model, "exchange": exchange, **times, **values})

    request = canonical({
        "format": REQUEST, "clock_digest": clock["digest"], "initial_source_digest": initial["digest"],
        "initial_reference": selection["initial_reference"], "maximum_stages": maximum,
        "maximum_error": selection["maximum_error"], "stages": requested,
    }, budget.limits)
    if produce:
        packet = produce_coupled_exchange_packet(
            request, adopted_digest=raw_digest(request), attachments=attachments, limits=budget.limits,
        )
        return decode(packet, budget.limits)["checkpoints"]
    packet = canonical({
        "format": PACKET, "clock": clock, "initial_source": initial, "initial_field": report["initial_field"],
        "stages": recorded, "checkpoints": report["checkpoints"],
    }, budget.limits)
    verified = verify_coupled_exchange(request, packet, adopted_digest=raw_digest(request),
                                       attachments=attachments, limits=budget.limits)
    return {"horizon": horizon, "planned_stages": planned,
            "initial_reference": selection["initial_reference"], "maximum_error": selection["maximum_error"],
            "observed_stages": observed, "initial_field": report["initial_field"],
            "checkpoints": verified["checkpoints"], "local_errors": verified["local_errors"]}


def _work(value):
    code = "SCIENTIFIC_SCHEDULE_WORK"
    fields(value, _WORK, code)
    return tuple(_natural(value[key], code) for key in _WORK)


def _attempt(entry, index):
    code = "SCIENTIFIC_SCHEDULE_ATTEMPT"
    fields(entry, ("slot", "original", "work", "outcome"), code)
    index(entry["slot"])
    original = index(entry["original"])
    work = _work(entry["work"])
    outcome = entry["outcome"]
    require(type(outcome) is dict, code)
    kind = outcome.get("kind")
    if kind == "draw_failed":
        fields(outcome, ("kind", "reason"), code)
        require((outcome["reason"], work) in (("cancelled_before_draw", (0, 0)),
                                              ("source_rejected", (1, 0))), code)
    elif kind == "solver_failed":
        fields(outcome, ("kind", "bit", "reason"), code)
        require(type(outcome["bit"]) is bool and work[0] == 1
                and outcome["reason"] in ("rejected", "timed_out", "interrupted"), code)
    else:
        fields(outcome, ("kind", "bit", "candidate", "error"), code)
        require(kind == "completed" and type(outcome["bit"]) is bool and work[0] == 1 and work[1] > 0, code)
    return original, work, outcome


def _statistics(procedure, trace, point, index, budget):
    code = "SCIENTIFIC_SCHEDULE_PROCEDURE"
    fields(procedure, ("plan", "component", "parameters"), code)
    plan = fields(procedure["plan"], ("law", "procedure", "slots", "maximum_attempts", "maximum_work"), code)
    fields(trace, ("law", "procedure", "entries"), code)
    for key in ("law", "procedure"):
        index(plan[key])
        require(trace[key] == plan[key], code)
    slots, entries = plan["slots"], trace["entries"]
    limit = _natural(plan["maximum_attempts"], code)
    require(type(slots) is list and type(entries) is list and 0 < len(slots) == len(entries) <= limit, code)
    require(len({index(slot) for slot in slots}) == len(slots), code)
    parameters = fields(procedure["parameters"], ("count", "lower", "upper", "numerical", "radius"), code)
    component = procedure["component"]
    require(type(component) is int and component in (0, 1)
            and _natural(parameters["count"], code) == len(slots), code)
    lower, upper, numerical, radius = (_q(parameters[key], budget)
                                        for key in ("lower", "upper", "numerical", "radius"))
    reference = _q(point["reference"][component], budget)
    candidate = _q(point["candidate"][component], budget)
    error = budget.fraction(sum(_q(channel[component], budget) for channel in point["channels"].values()))
    require(lower < upper and lower <= 0 <= upper and lower <= reference <= upper
            and numerical >= 0 and radius >= 0, code)

    cap = _work(plan["maximum_work"])
    originals = set()
    draw_calls, solver_steps = 0, 0
    low_sum, high_sum = 0, 0
    all_draws_known, completed_enclosed = True, True
    intervals = []
    for slot, entry in zip(slots, entries, strict=True):
        original, work, outcome = _attempt(entry, index)
        require(entry["slot"] == slot and original not in originals, "SCIENTIFIC_SCHEDULE_ATTEMPT_ORDER")
        originals.add(original)
        draw_calls += work[0]
        solver_steps += work[1]
        if outcome["kind"] == "draw_failed":
            all_draws_known = False
            continue
        low, high = lower, upper
        if outcome["kind"] == "completed":
            value, uncertainty = (_q(outcome[key], budget) for key in ("candidate", "error"))
            bit = outcome["bit"]
            require((value, uncertainty) == ((candidate, error) if bit else (0, 0)), code)
            expected = reference if bit else 0
            completed_enclosed &= 0 <= uncertainty <= numerical and abs(expected - value) <= uncertainty
            low = max(lower, budget.fraction(value - uncertainty))
            high = min(upper, budget.fraction(value + uncertainty))
        intervals.append({"lower": format_q(low), "upper": format_q(high), "bit": outcome["bit"]})
        low_sum = budget.fraction(low_sum + low)
        high_sum = budget.fraction(high_sum + high)
    require(draw_calls <= cap[0] and solver_steps <= cap[1], "SCIENTIFIC_SCHEDULE_WORK")
    summary = {"kind": "incomplete"}
    if all_draws_known:
        require(completed_enclosed, "SCIENTIFIC_SCHEDULE_DRAW_ENCLOSURE")
        summary = {"kind": "bounded", "lower": format_q(budget.fraction(low_sum / len(slots) - radius)),
                   "upper": format_q(budget.fraction(high_sum / len(slots) + radius))}
    return {"procedure": procedure, "entries": entries, "intervals": intervals if all_draws_known else None,
            "summary": summary,
            "work": {"draw_calls": draw_calls, "solver_steps": solver_steps}}


def produce_temporal_scientific_schedule(selection_raw, method_raw, observed_raw, *, adopted_digest,
                                         method_digest, observed_digest, attachments):
    """Generate a conditional report without using precomputed checkpoints or a summary."""
    code = PREFIX + "_TRACE"
    budget = Budget(LIMITS)
    require(all(type(raw) is bytes and raw and raw_digest(raw) == pin for raw, pin in (
        (selection_raw, adopted_digest), (method_raw, method_digest), (observed_raw, observed_digest),
    )), code)
    require(len(selection_raw) + len(observed_raw) <= LIMITS.bytes, "BYTE_LIMIT")
    selection = fields(decode(selection_raw, LIMITS), _TEMPORAL_SELECTION, code)
    require(selection["format"] == SELECTION and selection["kind"] == "temporal"
            and selection["method"] == {"sha256": method_digest, "bytes": len(method_raw)}, code)
    trace = fields(decode(observed_raw, LIMITS), ("format", "selection_sha256", *_OBSERVED_FIELDS), code)
    require(trace["format"] == OBSERVED_TRACE and trace["selection_sha256"] == adopted_digest, code)
    require(isinstance(attachments, Mapping) and method_digest not in attachments, code + "_ALIASES")
    originals = {**attachments, method_digest: method_raw}
    read = original_reader(originals.__getitem__, {adopted_digest, observed_digest}, prefix=PREFIX)
    used = set()

    def index(reference):
        pin = verify_source_index(reference, read, budget, prefix=PREFIX)
        used.add(pin)
        return pin

    require(index(selection["method"]) == method_digest, code)
    report = {"format": REPORT, "kind": "temporal", "method": selection["method"],
              "horizon": selection["horizon"], **{key: trace[key] for key in _OBSERVED_FIELDS}}
    checkpoints = _exchange(selection, report, index, budget, produce=True)
    attempts = _statistics(selection["procedure"], report["attempts"], checkpoints[-1], index, budget)
    require(used == originals.keys(), code + "_CONTEXT")
    report_raw = canonical({**report, "checkpoints": checkpoints, "summary": attempts["summary"]}, LIMITS) + b"\n"
    require(len(selection_raw) + len(report_raw) <= LIMITS.bytes, "BYTE_LIMIT")
    return report_raw


def verify_scientific_schedule(selection_raw, report_raw, *, adopted_digest, adopted_kind,
                               method_digest, attachments):
    """Check the exact selection/report and retain their scoped conditional result."""
    code = "SCIENTIFIC_SCHEDULE_SELECTION"
    budget = Budget(LIMITS)
    require(raw_digest(selection_raw) == adopted_digest, code)
    require(len(selection_raw) + len(report_raw) <= budget.limits.bytes, "BYTE_LIMIT")
    selection, report = (decode(raw, budget.limits) for raw in (selection_raw, report_raw))
    require(type(selection) is dict and type(report) is dict
            and selection.get("format") == SELECTION and report.get("format") == REPORT
            and selection.get("kind") == report.get("kind") == adopted_kind
            and adopted_kind in ("static", "temporal"), code)
    read = original_reader(attachments.__getitem__, {adopted_digest, raw_digest(report_raw)}, prefix=PREFIX)

    def index(reference):
        return verify_source_index(reference, read, budget, prefix=PREFIX)

    method = selection.get("method")
    require(index(method) == method_digest and method == report.get("method"), code)
    if adopted_kind == "static":
        checked = _static(selection, report, budget)
    else:
        fields(selection, _TEMPORAL_SELECTION, code)
        fields(report, _HEADER | {"horizon", "checkpoints", "summary", *_OBSERVED_FIELDS}, code)
        checked = _exchange(selection, report, index, budget)
        checked["attempts"] = _statistics(selection["procedure"], report["attempts"],
                                          checked["checkpoints"][-1], index, budget)
        require(report["summary"] == checked["attempts"]["summary"], "SCIENTIFIC_SCHEDULE_SUMMARY")
    return {
        "format": "scicert-scientific-schedule-source-result/1", "kind": adopted_kind,
        "selection_sha256": adopted_digest, "report_sha256": raw_digest(report_raw), "method": method,
        "native_kernel_checked": False, "physical_qualification_established": False,
        "sampling_law_established": False, "checked": checked,
    }
