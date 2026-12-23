"""Heat delivered before the first possible loss of joint operating limits.

The decision still applies to the whole horizon. This conditional diagnostic
integrates continuous trajectory enclosures, without assuming monotonic heat,
linear interpolation, or an observed witness of a possible breach.
"""
from fractions import Fraction as Q

from .exact_wire import format_rational as wire
from .graph_arithmetic import Box, _absolute, _compare
from .graph_dynamics import need
from .investigation_forms import insist
from .types import unit_info


_REVERSE = {"<": ">", ">": "<", "<=": ">=", ">=": "<="}
_MAX_LIMITS = 16


def lower_prefix(graph, row):
    """Bind the integral and every limit to the existing question assignments."""
    fields = row["fields"]
    goal = graph.rows[fields["goal"]]
    conditions = goal["requirements"]["conditions"]
    site = graph.args[row["name"]]["safe_prefix"]
    energy = fields["safe_prefix"]
    insist(graph.rows[energy]["dimension"] == list(unit_info("J")[0]), "UNIT",
           "Credit a heat integral in joules", site)
    insist(2 <= len(conditions) <= _MAX_LIMITS + 1 and all(c["necessary"] for c in conditions.values()),
           "PREFIX", "Use one heat minimum and a conjunction of up to sixteen operating limits", site)

    limits, target = [], None
    for key, condition in sorted(conditions.items()):
        comparison = condition["limit"]
        insist(comparison is not None and len(condition["assignments"]) == 2, "PREFIX",
               f"{key} needs a direct comparison of an observable and a source limit", site)
        assigned = {graph.rows[a]["fields"]["target"]: a for a in condition["assignments"]}
        pair = []
        for side in ("left", "right"):
            expr = comparison[side]
            unknown = expr["fields"]["name"] if expr.get("kind") == "name" else None
            insist(unknown in assigned, "PREFIX", f"Bind both operands of {key} directly", site)
            node = graph.args[assigned[unknown]]["value"]
            insist(node.kind == "name" and node["name"] in graph.rows, "PREFIX",
                   f"Bind {unknown} directly to a summary or a limit source", node)
            pair.append(graph.rows[node["name"]])
        summary, bound = pair
        op = comparison["operator"]
        if summary["operation"] == "source":
            summary, bound, op = bound, summary, _REVERSE[op]
        insist(summary["operation"] == "summary" and bound["operation"] == "source", "PREFIX",
               f"{key} requires a summary and a pre-issue limit source", site)
        spec = summary["fields"]
        insist(spec["solution"] == fields["solution"] and spec["window"] == fields["horizon"], "PREFIX",
               f"{key} must cover the whole simulated trajectory in one window", site)
        item = {"condition": key, "summary": summary["name"], "mode": spec["mode"],
                "operator": op, "source": bound["name"], "dimension": summary["dimension"]}
        if summary["name"] == energy:
            insist(target is None and spec["mode"] == "integral" and op in (">", ">="), "PREFIX",
                   "Choose a single minimum on the heat integral", site)
            target = item
        else:
            insist((spec["mode"] in ("maximum", "max_abs") and op in ("<", "<="))
                   or (spec["mode"] == "minimum" and op in (">", ">=")), "PREFIX",
                   f"{key} needs an upper bound on a maximum or a lower bound on a minimum", site)
            limits.append(item)
    insist(target is not None and limits, "PREFIX",
           "Bind the selected heat integral and operating limits to the simulation goal", site)
    row["simulation"]["safe_prefix"] = {"goal": goal["identity"], "target": target, "limits": limits}
    row["requires"].append("continuous_operating_limits")


def _breach(limits, values, inputs, kind, start, stop):
    """An overlapping interval is only a possible breach, even after recovery."""
    failed = []
    for item in limits:
        value = values[item["summary"]]
        if item["mode"] == "max_abs":
            value = _absolute(value)
        bound = inputs[item["source"]]
        holds = _compare(item["operator"], value, bound)
        if holds is not True:
            failed.append((item, value, bound, holds is False))
    if not failed:
        return None
    certain = any(entry[-1] for entry in failed)
    return {"support": kind, "start_s": wire(start), "stop_s": wire(stop), "certain": certain,
            "limits": [{**item, "observed_si": value.wire(), "limit_si": bound.wire(), "certain": loss}
                       for item, value, bound, loss in failed]}


def delivery(model, inputs, intervals, points, h):
    """Bound signed heat to loss or horizon, with times relative to forecast issue."""
    row = model.request
    fields = row["fields"]
    if "safe_prefix" not in fields:
        return None
    spec = row["simulation"].get("safe_prefix")
    need(row, spec is not None and spec["target"]["summary"] == fields["safe_prefix"],
         "PREFIX", "Bind the safe heat declaration to the checked goal")
    limits, target = spec["limits"], spec["target"]
    names = sorted({item["summary"] for item in [target, *limits]})
    heat = target["summary"]
    need(row, type(h) in (Q, int) and h > 0, "SUPPORT", "Use a positive exact delivery grid")
    h = Q(h)
    count = len(intervals.get(heat, ()))
    need(row, count and h * count == Q(fields["horizon"]), "SUPPORT",
         "Tile the complete forecast horizon with continuous heat enclosures")
    for item in [target, *limits]:
        model.charge(row)
        key = item["summary"]
        need(row, len(intervals.get(key, ())) == count and len(points.get(key, ())) == count + 1,
             "SUPPORT", f"Supply every interval and endpoint for {key}")
        need(row, isinstance(inputs.get(item["source"]), Box), "PREFIX",
             f"Supply the bounded source for {item['condition']}")
    clocks = [model.rows[n]["measurement"] for n in row["simulation"]["members"]
              if model.rows[n]["operation"] == "timeline" and "measurement" in model.rows[n]]
    need(row, len(clocks) == 1, "CLOCK", "Bind the operating limits to a single issue clock")

    def sample(data, index):
        model.charge(row, len(names))
        values = {key: data[key][index] for key in names}
        need(row, all(isinstance(x, Box) for x in values.values()), "SUPPORT",
             "Use continuous enclosures for every observable and time")
        return values

    def endpoint(index, left, right):
        # Endpoints belong to both adjacent tubes, even when propagation
        # gives a looser bound on one side of a step.
        values = sample(points, index)
        for tube in (left, right):
            if tube is not None:
                model.charge(row, len(names))
                for name in names:
                    values[name] = values[name].intersect(tube[name])
                    need(row, values[name] is not None, "SUPPORT",
                         f"Disjoint endpoint and continuous enclosure for {name}", index=index)
        return values

    total = safe = until = Box.point(0)
    safe_time = Q(0)
    tube = sample(intervals, 0)
    initial = endpoint(0, None, tube)
    possible = _breach(limits, initial, inputs, "opening", Q(0), Q(0))
    certain = possible if possible and possible["certain"] else None
    opening_safe = possible is None
    for i in range(count):
        model.charge(row, 5 + 2 * len(limits))
        start, end = i * h, (i + 1) * h
        following = sample(intervals, i + 1) if i + 1 < count else None
        point = endpoint(i + 1, tube, following)
        total = total + tube[heat] * h
        if certain is None:
            if possible is None:
                possible = _breach(limits, tube, inputs, "interval", start, end)
            if possible is None:
                safe, safe_time = total, end
                until = total
            else:
                # For any partial duration in [0,h], the signed integral lies
                # in the hull of the cumulative bounds at the two endpoints.
                # Keep previous possible stopping times even after recovery.
                until = until.hull(total)
                at_end = _breach(limits, point, inputs, "endpoint", end, end)
                if at_end and at_end["certain"]:
                    certain = at_end
        tube = following

    status = "CERTAIN_LOSS" if certain else "POSSIBLE_LOSS" if possible else "SAFE"
    threshold = inputs[target["source"]]
    return {
        "status": status, "goal": spec["goal"], "issue_utc_s": clocks[0]["issue_utc_s"],
        "step_s": wire(h), "horizon_s": wire(count * h), "opening_safe": opening_safe,
        "safe_prefix_s": wire(safe_time), "safe_prefix_j": safe.wire(),
        "first_possible_loss": possible, "first_certain_loss": certain,
        "first_loss_s": [possible["start_s"], certain["stop_s"] if certain else wire(count * h)]
                        if possible else None,
        "loss_may_be_absent": certain is None,
        "until_loss_j": until.wire(), "full_horizon_j": total.wire(),
        "heat_target": {**target, "limit_si": threshold.wire(),
                        "met_until_loss": _compare(target["operator"], until, threshold)},
        "time_basis": "seconds_after_issue", "conditional_on_model": True,
        "field_compliance_established": False,
    }
