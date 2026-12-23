"""Align trajectory supports, then evaluate the decision on both grid and time enclosures."""
from __future__ import annotations

from fractions import Fraction as Q
from types import SimpleNamespace

from . import error_budgets
from .ast import Span
from .exact_wire import format_rational as wire
from .graph_arithmetic import Box, evaluate
from .graph_dynamics import need
from .graph_observables import crossing, project_sensor, summarize


def _unit(row):
    axes = zip(("m", "kg", "s", "A", "K", "mol", "cd"), row["dimension"], strict=True)
    return "*".join(f"{symbol}^{n}" if n != 1 else symbol for symbol, n in axes if n) or "1"


def _enclosure(row, cells, points, h, charge):
    mode = row["fields"]["mode"]
    if mode == "instant":
        return summarize(row, points, h, "euler", charge)
    if mode in ("integral", "mean"):
        # A whole-cell bound integrated as a left rectangle covers every
        # admissible integrand. The last endpoint is never sampled.
        return summarize(row, [*cells, cells[-1]], h, "euler", charge)
    # A lower bound on a maximum can use any enclosed point. For the
    # opposite side use the full tubes over the window, never the next cell.
    extrema = summarize(row, points, h, "euler", charge)
    width = len(cells) // len(extrema)
    for i, sampled in enumerate(extrema):
        charge(row, width)
        group = cells[i * width:(i + 1) * width]
        if mode == "minimum":
            result = Box(min(x.lo for x in group), sampled.hi)
        else:
            upper = max(x.hi if mode == "maximum" else x.mag for x in group)
            result = Box(sampled.lo, upper)
        extrema[i] = result
    return extrema


def _projection(model, values, tubes, points, h, scheme):
    projections = {}
    for key in model.request["fields"].get("projections", ()):
        row = model.rows[key]
        match = row["fields"]
        sensor = model.rows[match["sensor"]]
        need(sensor, "calibration_si" in sensor, "CALIBRATION",
             "Declare the instrument's lower and upper response domain")
        support = sensor["fields"]["support"]
        series = match["prediction"]
        options = {"location": support, "unit": _unit(row),
                   "calibration": Box(*map(Q, sensor["calibration_si"]))}
        cell = tubes[series]
        physical = points[series] if row["measurement"]["sampling"] == "instant" else [*cell, cell[-1]]
        _, a = project_sensor(row, values[series], h, scheme, model.charge, **options)
        _, b = project_sensor(row, physical, h, "euler", model.charge, **options)
        projections[key] = {"grid": a, "continuous": b, "observations_read": False}
    return projections


def _paths(model, inputs, level, h, count, scheme, trace, selection):
    collected, opening = [], []
    for i, original in enumerate(inputs):
        model.charge.site = {"path": i, "level": level, "stage": "opening"}
        record, samples, cells, points = model.integrate(original, h, count, scheme, i, level, trace, selection)
        model.charge.site = {"path": i, "level": level, "stage": "observables"}
        opening.append({k: v[0] for k, v in samples.items()})
        grid, enclosed = {}, {}
        for row in model.summaries:
            key = row["name"]
            grid[key] = summarize(row, samples[key], h, scheme, model.charge)
            enclosed[key] = _enclosure(row, cells[key], points[key], h, model.charge)
        record["projections"] = _projection(model, samples, cells, points, h, scheme)
        if "safe_prefix" in model.request["fields"]:
            from .graph_delivery import delivery
            record["delivery"] = delivery(model, original, cells, points, h)
        collected.append((record, grid, enclosed))
    return collected, opening


def _masses(model, paths, inputs, opening, lag, side):
    fields = model.request["fields"]
    goal = model.rows[fields["goal"]]
    masses, details = {}, {}
    for name in sorted(model.members):
        row = model.rows[name]
        if row["operation"] != "crossing":
            continue
        f = row["fields"]
        group = f["series"]
        summary = model.rows[group]["fields"]
        window = summary["window"]
        spacing = Q(fields["horizon"] if window == "horizon" else window)
        need(row, summary["mode"] not in ("integral", "max_abs"), "OPENING",
             "Use a comparable physical opening and subsequent observations for first passage")
        thresholds = [evaluate(f["level"], model.static(p), row, model.charge) for p in inputs]
        need(row, all(t == thresholds[0] for t in thresholds), "LEVEL",
             "Use the same physical threshold across the joint ensemble")
        weights = [p[f["weights"]] for p in inputs]
        need(row, all(w.lo == w.hi for w in weights), "WEIGHTS", "Bind each path to a point weight")
        sequences = [[op[group], *path[side][group]] for op, path in zip(opening, paths, strict=True)]
        masses[name], details[name] = crossing(row, sequences, [w.lo for w in weights], thresholds[0],
                                                spacing, model.charge, lead=Q(goal["fields"].get("lead", 0)),
                                                lag=lag)
    from .graph_observables import warning_benefit
    for name in sorted(model.members):
        row = model.rows[name]
        if row["operation"] == "warning_benefit":
            event = details[row["fields"]["event"]]
            masses[name], report = warning_benefit(row, event, model.charge)
            event.setdefault("benefits", {})[name] = report
            if "margins_si" not in event:
                crossing_row = model.rows[row["fields"]["event"]]
                key = crossing_row["fields"]["series"]
                threshold = Box(*map(Q, event["level"]))
                sign = 1 if event["direction"] == "up" else -1
                margins = []
                for op, path in zip(opening, paths, strict=True):
                    sequence = [op[key], *path[side][key]]
                    model.charge(row, len(sequence))
                    margins.append([((x - threshold) * sign).wire() for x in sequence])
                event["margins_si"] = margins
    return masses, details


def _report(value):
    return value.wire() if isinstance(value, Box) else value


def _decision(model, original, series, masses):
    rows = model.rows
    goal = rows[model.request["fields"]["goal"]]
    env = {**model.static(original), **masses,
           **{k: values[0] for k, values in series.items() if len(values) == 1}}
    answers, assigned = {}, {}
    for row in rows.values():
        key = row["name"]
        if row["operation"] != "answer" or key not in model.members:
            continue
        for d in row["dependencies"]:
            if d["name"] in series:
                need(row, d["name"] in env, "SUPPORT",
                     "Use one horizon-wide summary for a scalar answer, or aggregate entire crossing paths")
        value = evaluate(row["fields"]["value"], env, row, model.charge)
        env[key] = answers[key] = value
        assigned[row["fields"]["target"]] = value
    predicates = model.request["simulation"]["predicates"]
    known = {**model.constants, **assigned}
    pending = set(predicates)
    while pending:
        ready = sorted(k for k in pending if not pending.intersection(predicates[k]["dependencies"]))
        need(goal, ready, "PREDICATE", "Use acyclic prediction-time conditions")
        for k in ready:
            known[k] = evaluate(predicates[k]["value"], known, goal, model.charge)
            pending.remove(k)
    unmet = sorted(k for k in predicates if predicates[k]["role"] in ("assume", "constraint")
                   and known[k] is not True)
    requirements = {k: known[rows[k]["fields"]["decision"]] for k in sorted(model.members)
                    if rows[k]["operation"] == "requirement"}
    verdict = None if unmet else False if False in requirements.values() else (
        None if None in requirements.values() else True)
    return {"answers_si": {k: _report(x) for k, x in answers.items()},
            "summaries_si": {k: [_report(x) for x in v] for k, v in series.items()},
            "predicates": {k: known[k] for k in predicates}, "unmet_premises": unmet,
            "requirements": requirements, "decision": verdict}


def _compare(model, before, after, tolerance):
    changes = {}
    for key, value in after.items():
        model.charge(model.rows[key], 4)
        a = before[key]
        if type(value) is not list or type(a) is not list:
            changes[key] = {"within": value is not None and value == a, "boolean": True}
            continue
        x, y = Box(*map(Q, a)), Box(*map(Q, value))
        gap = y - x
        scale = max(x.mag, y.mag)
        relative = (Box.point(gap.mag) / scale).hi if scale else Q()
        changes[key] = {"delta_si": gap.wire(), "scale_si": wire(scale),
                        "relative_upper": wire(relative), "within": relative <= tolerance}
    return {"answers": changes, "within": all(t["within"] for t in changes.values()),
            "tolerance": wire(tolerance), "error_bound_established": False}


def grid(model, inputs, lag, spec, trace, selection, previous, tolerance):
    level, scheme, h, count = spec
    paths, opening = _paths(model, inputs, level, h, count, scheme, trace, selection)
    model.charge.site = {"level": level, "stage": "crossings"}
    discrete, sampled = _masses(model, paths, inputs, opening, lag, 1)
    physical, bounded = _masses(model, paths, inputs, opening, lag, 2)
    results = []
    for i, (state, simulated, continuous) in enumerate(paths):
        model.charge.site = {"path": i, "level": level, "stage": "decision"}
        a = _decision(model, inputs[i], simulated, discrete)
        b = _decision(model, inputs[i], continuous, physical)
        state.update(grid=a, continuous=b, decision=b["decision"])
        if previous:
            prior = previous["paths"][i]
            state["refinement"] = {**_compare(model, prior["grid"]["answers_si"], a["answers_si"], tolerance),
                                   "decision_stable": a["decision"] is not None
                                   and a["decision"] == prior["grid"]["decision"]}
        results.append(state)
    return {"level": level, "scheme": scheme, "step_s": wire(h), "steps": count,
            "crossings": {"grid": sampled, "continuous": bounded}, "paths": results}


def audits(model, levels, selection):
    """Recenter each requested allocation without silently collapsing interval answers."""
    reports = []
    for key in model.request["fields"].get("budgets", ()):
        row = model.rows[key]
        design = model.rows[row["fields"]["design"]]
        keys = [model.rows[k]["fields"]["binding"] for k in design["fields"]["components"]]
        for i in range(len(levels[-1]["paths"])):
            model.charge.site = {"path": i, "stage": "error_budget", "budget": key}
            model.charge(row, len(keys) + len(row["fields"]["terms"]) + len(design["requirements"]["conditions"]))
            centers = {}
            ranges = {}
            for tag, level in zip(("coarse", "fine"), levels[-2:], strict=True):
                data = level["paths"][i]["grid"]["answers_si"]
                ranges[tag] = {k: data[k] for k in keys}
                centers[tag] = {k: Q(data[k][0]) for k in keys if type(data[k]) is list
                                and data[k][0] == data[k][1]}
            if any(len(c) < len(keys) for c in centers.values()):
                report = {"status": error_budgets.OPEN, "ranges_si": ranges,
                          "reason": "The computed center itself is an interval. Retain its width and refine the inputs."}
            else:
                report = error_budgets.calculate(model.rows, key, [selection] if selection else [],
                                                  SimpleNamespace(span=Span(**row["span"])), centers=centers)
            reports.append({"budget": key, "path": i, "report": report})
    return reports


def conclusion(levels, reports, selection):
    reasons = set()
    for level in levels:
        for p in level["paths"]:
            if p["open_ledgers"]:
                reasons.add("unresolved_inventory_residual")
    decisions = set()
    for p in levels[-1]["paths"]:
        decisions.add(p["decision"])
        if p["decision"] is None:
            reasons.add("unresolved_continuous_decision")
        if p["decision"] != p["grid"]["decision"] or not p["refinement"]["decision_stable"]:
            reasons.add("grid_decision_not_stable")
        if not selection and not p["refinement"]["within"]:
            reasons.add("empirical_tolerance_not_met")
    if len(decisions) > 1:
        reasons.add("paths_disagree")
    for entry in reports:
        r = entry["report"]
        if r["status"] not in (error_budgets.COVERED, error_budgets.OUTSIDE):
            reasons.add(r["status"])
        elif any(a["within_allocation"] is not True for a in r["fine"]["answers"].values()):
            reasons.add("allocation_exceeded")
        elif (r["status"] == error_budgets.COVERED) != levels[-1]["paths"][entry["path"]]["decision"]:
            reasons.add("budget_and_trajectory_disagree")
    return {"status": "INCONCLUSIVE" if reasons else "CONDITIONAL", "reasons": sorted(reasons),
            "decision": None if reasons else next(iter(decisions))}
