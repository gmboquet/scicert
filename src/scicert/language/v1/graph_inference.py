"""Run controlled parameter searches on the same evidence, preserving every unresolved cell."""
from __future__ import annotations

from fractions import Fraction as Q
from itertools import islice

from . import compiler, graph_fit_data, graph_inputs, graph_results, graph_search
from .ast import LanguageError, Span
from .graph_arithmetic import Box
from .graph_dynamics import Dynamics, need
from .graph_runtime import Work, _diagnostic, _layout, _seal
from .graph_trace import Trace
from .investigation_access import InvestigationInputs
from .modules import MAX_MODULES
from .scheduler import schedule_investigation

FORMAT = "scicert-investigation-inference/1"


def _rows(graph):
    return {n["name"]: n for n in graph["nodes"]}


def _controls(rows, run):
    return {name: rows[name]["identity"] for name in run["simulation"]["members"]
            if rows[name]["operation"] in ("timeline", "source", "frame", "region", "method")}


def _candidate(source, dependencies, plan, request, name):
    """Substitute one authored law in the original bytes and recompile every consumer."""
    graph = plan["graph"]
    rows = _rows(graph)
    f = request["fields"]
    run = rows[f["run"]]
    if name is None:
        return plan, run
    change = rows[name]
    target = change["fields"]["site"]
    dst = rows[target]["source_map"]["arguments"]["value"]
    src = change["source_map"]["arguments"]["value"]
    edited = source[:dst["start"]] + source[src["start"]:src["end"]] + source[dst["end"]:]
    result = schedule_investigation(edited, dependencies=dependencies)
    candidate = result["graph"]
    members = _rows(candidate)
    updated = members[f["run"]]
    need(change, members[target]["fields"]["value"] == change["fields"]["value"]
         and result["graph"]["comparison"] == graph["comparison"]
         and updated["fields"] == run["fields"]
         and _controls(rows, run) == _controls(members, updated)
         and all(members[rows[k]["fields"]["sensor"]]["identity"] ==
                 rows[rows[k]["fields"]["sensor"]]["identity"] for k in [*f["observations"], *f.get("held", [])]),
         "CONTRAST", "Preserve the issue, input roster, method, instruments and decision across competing laws")
    return result, updated


def _read_roster(journals):
    return [r for reader in journals for r in reader.receipts]


def _acquire(graph, rows, request, run, work, inventory, access, journals):
    work.site = {"stage": "forecast_inputs"}
    inputs, forecast = graph_inputs.acquire(graph, rows, run, work, inventory=inventory,
                                            access=access, journal=journals)
    work.site = {"stage": "development_observations"}
    if forecast["reads"]:
        access = {**access, "expected_head": forecast["reads"][-1]["custody"]["access_head"]}
    measured, fit = graph_fit_data.acquire(graph, rows, request, work, inventory=inventory,
                                          access=access, journal=journals)
    return inputs, measured, {name: {k: v for k, v in record.items() if k not in ("reads", "identity")}
                              for name, record in (("forecast", forecast), ("fit", fit))}


class _TrialWork(Work):
    """Apply the per-simulation limit and each model's equal share of remaining search work."""
    def __init__(self, run, shared, stop):
        super().__init__(run)
        self.shared, self.stop = shared, stop

    def __call__(self, row, amount=1):
        self.shared.site = self.site
        if self.shared.work + amount > self.stop:
            self.shared.denied = amount
            raise graph_search.Exhausted({"stage": self.site, "work": self.work,
                                          "operation": row["name"], "span": row["span"],
                                          "denied": amount, "unused_in_share": self.stop - self.shared.work})
        super().__call__(row, amount)
        self.shared(row, amount)


def _compare(paths, measured, effects, request, charge, masses):
    comparisons = []
    for path in paths:
        projections = {k: Box(*map(Q, path["projections"][k]["continuous"]["bounds"])) for k in measured}
        result = graph_search.compare(projections, measured, effects, charge=lambda n: charge(request, n))
        eligible = not masses or Q(masses[path["path"]]["weight"]) > 0
        comparisons.append({"path": path["path"], "eligible": eligible, "decision": path["decision"],
                            "answers_si": path["continuous"]["answers_si"],
                            "open_ledgers": path["open_ledgers"], **result})
    flags = {row["status"] for row in comparisons if row["eligible"]}
    status = ("ENCLOSED" if "ENCLOSED" in flags else "EXCLUDED" if flags == {"EXCLUDED"} else "UNRESOLVED")
    return {"status": status, "comparisons": comparisons}


def _evaluate(graph, run, request, inputs, box, data, measured, charge):
    """Never substitute a grid point for a continuous prediction when eliminating cells."""
    rows = _rows(graph)
    model = Dynamics(graph, rows, run, charge)
    specs, selection, tolerance = _layout(model, graph)
    forecasts = [{**original, **box} for original in inputs]
    seed = {"input": data["forecast"]["selection_identity"], "fit": data["fit"]["selection_identity"],
            "request": request["identity"], "graph": graph["identity"],
            "domain": {k: x.wire() for k, x in box.items()}}
    trace = Trace(compiler.digest(seed))
    lag = Q(data["forecast"]["clock"]["reserve_s"]) + Q(run["fields"]["delivery"])
    levels = []
    for spec in specs:
        prior = levels[-1] if levels else None
        computed = graph_results.grid(model, forecasts, lag, spec, trace, selection, prior, tolerance)
        levels.append(computed)
        trace.append({"operation": "level", "level": spec[0], "work": charge.work,
                      "result": compiler.digest(computed)})
    budgets = graph_results.audits(model, levels, selection)
    outcome = graph_results.conclusion(levels, budgets, selection)
    fine = levels[-1]["paths"]
    effects = {k: r["effects_si"] for k, r in data["fit"]["observations"].items()}
    crossings = list(levels[-1]["crossings"]["continuous"].values())
    masses = crossings[0]["paths"] if crossings else []
    need(request, all([p["weight"] for p in crossing["paths"]] == [p["weight"] for p in masses]
                      for crossing in crossings), "WEIGHTS", "Compare all instruments on the same joint paths")
    result = _compare(fine, measured, effects, request, charge, masses)
    if any(path["open_ledgers"] for grid in levels for path in grid["paths"]):
        result.update(status="UNRESOLVED", reason="inventory_residual_not_resolved")
    summary = {"trajectory": compiler.digest(levels), "decision": outcome,
               "budgets": [{"id": compiler.digest(b), "status": b["report"]["status"]} for b in budgets],
               "selection": selection["identity"] if selection else None, **result}
    trace.append({"operation": "comparison", "work": charge.work, "result": compiler.digest(summary)})
    finished = trace.finish(outcome["status"], compiler.digest(summary))
    return {**summary, "trace_sha256": finished["trace_sha256"], "events": finished["events"]}


def _consequences(record):
    """Report a conservative union on every retained cell, or preserve a missing range."""
    extrema, choices, missing = {}, {}, []
    for leaf in record["remaining"]:
        trial = leaf["trial"]
        if trial is None or leaf["status"] in ("REFUSED", "INTERRUPTED"):
            missing.append(leaf["cell"])
            continue
        result = record["trials"][trial]["result"]
        for path in result["comparisons"]:
            if not path["eligible"]:
                continue
            # Keep the entire joint trajectory of a possible cell, including
            # every forcing path, to avoid conditioning a later forecast on
            # a selected development storm.
            for name, value in path["answers_si"].items():
                if type(value) is list:
                    box = Box(*map(Q, value))
                    extrema[name] = box if name not in extrema else extrema[name].hull(box)
                else:
                    choices.setdefault(name, set()).add(value)
    complete = bool(record["remaining"]) and not missing
    return {"complete": complete, "missing_cells": missing,
            "answer_hulls_si": {k: v.wire() for k, v in extrema.items()} if complete else None,
            "logical_values": {k: [v for v in (False, True, None) if v in options]
                               for k, options in choices.items()} if complete else None,
            "scope": "all_retained_cells_and_eligible_forcing_paths", "field_prediction": False}


def _search(plan, run, model_name, request, inputs, data, measured, domains, work, share, room):
    f, graph = request["fields"], plan["graph"]
    start = work.work
    reserved = 0

    def trial(box):
        nonlocal reserved
        meter = _TrialWork(run, work, start + share)
        try:
            meter(request, 1 + len(box))
            report = _evaluate(graph, run, request, inputs, box, data, measured, meter)
        except LanguageError as error:
            report = {"status": "REFUSED", "failure": _diagnostic(error, meter)}
        report.update(work=meter.work, denied=meter.denied)
        # Each split can create two wider serialized leaves and a pending
        # queue. Reserve space before accepting another subdivision.
        size = len(compiler.canonical({k: v.wire() for k, v in box.items()}))
        try:
            encoded = compiler.canonical(report)
        except LanguageError as error:
            if error.code != "ARTIFACT_RESOURCE_LIMIT":
                raise
            from .execution_refusal import fingerprint
            raise graph_search.Exhausted({"reason": "RECORD_LIMIT", "work": meter.work,
                                          "partial_result": fingerprint(report)}) from None
        reserved += len(encoded) + 8 * size + 1800
        if reserved > room:
            raise graph_search.Exhausted({"reason": "RECORD_LIMIT", "work": meter.work,
                                          "partial_result": compiler.digest(report)})
        return report

    record = graph_search.search(domains, depth=f["depth"], budget=f["budget"], trial=trial)
    counts = record["counts"]
    status = ("EMPTY" if record["empty"] else "TRUNCATED" if record["truncated"] else
              "RETAINED" if counts["enclosed"] else "INCONCLUSIVE")
    decisions = []
    for leaf in record["remaining"]:
        result = record["trials"][leaf["trial"]]["result"] if leaf["trial"] is not None else {}
        decisions.append(result.get("decision", {}).get("decision"))
    members = _rows(graph)
    solve = members[run["fields"]["solution"]]
    return {"name": model_name, "status": status, "remaining": counts["remaining"],
            "excluded": counts["excluded"], "evaluations": counts["attempts"],
            "graph": graph["identity"], "source_sha256": graph["source_sha256"],
            "execution": run["identity"], "compilation": plan["compilation"],
            "method": members[solve["fields"]["method"]]["fields"],
            "work": work.work - start, "share": share, "search": record,
            "consequences": _consequences(record),
            "selection": next((s["identity"] for s in graph.get("method_selections", ())
                               if s["system"] == solve["identity"]), None),
            "decision_on_outer_set": decisions[0] if decisions and len(set(decisions)) == 1 else None}


def _compute(source, dependencies, plan, request, inventory, access, work, journals, body):
    graph, fields = plan["graph"], request["fields"]
    rows = _rows(graph)
    run = rows[fields["run"]]
    names = [None, *fields.get("rivals", [])]
    domains = {k: Box(*map(Q, spec["bounds_si"])) for k, spec in request["inversion"]["domains"].items()}
    # Re-elaboration precedes all acquisition. A failed contrast cannot
    # consume fit measurements to guide a second choice of instruments.
    candidates = []
    for name in names:
        work.site = {"stage": "plan", "model": name}
        work(request, len(rows))
        candidates.append(_candidate(source, dependencies, plan, request, name))
    inputs, measured, data = _acquire(graph, rows, request, run, work, inventory, access, journals)
    body.update(inputs=data, models=[], contract=request["inversion"])
    share = (work.limit - work.work) // len(names)
    space = compiler.MAX_WIRE_BYTES - len(compiler.canonical([body, _read_roster(journals)])) - 500_000
    need(request, space >= 100_000 * len(names), "RECORD_LIMIT", "Reduce the number of models or input records")
    for (candidate, execution), name in zip(candidates, names, strict=True):
        item = _search(candidate, execution, name or fields["run"], request, inputs, data, measured, domains,
                       work, share, space // len(names))
        body["models"].append(item)
    states = {item["status"] for item in body["models"]}
    remaining = [item for item in body["models"] if item["remaining"]]
    flags = {item["decision_on_outer_set"] for item in remaining}
    body.update(status=("EMPTY" if not remaining else "TRUNCATED" if "TRUNCATED" in states else
                        "RETAINED" if "RETAINED" in states else "INCONCLUSIVE"),
                remaining_models=[m["name"] for m in remaining],
                decision_on_outer_set=next(iter(flags)) if len(flags) == 1 else None,
                unresolved_models=[m["name"] for m in remaining if m["search"]["status"] != "ENCLOSED"],
                selected_model=None, held_results=[], fit_cutoff_utc_s=data["fit"]["fit_utc_s"])


def _record(receipt):
    if type(receipt) is not dict or receipt.get("identity") != compiler.digest(
            {k: v for k, v in receipt.items() if k != "identity"}):
        raise LanguageError("INFERENCE_REPLAY", "Provide an unchanged inference receipt")
    read = receipt.get("reads")
    if type(read) is not list or any(type(r) is not dict or type(r.get("custody")) is not dict for r in read):
        raise LanguageError("INFERENCE_REPLAY", "Invalid development read roster")
    # Never confer authority from prior host receipts. Every asset is reopened.
    roster = [{k: v for k, v in r.items() if k != "custody"} for r in read]
    return compiler.digest({**{k: v for k, v in receipt.items() if k != "identity"}, "reads": roster})


def estimate(source, *, dependencies=(), binding=None, inventory=None, access=None, receipt=None):
    """Reconstruct each model on a closed domain and retain all unexcluded parameter cells."""
    if type(source) is not bytes:
        raise LanguageError("INFERENCE_SOURCE", "Supply the original module bytes")
    if isinstance(dependencies, (str, bytes)):
        raise LanguageError("INFERENCE_MODULES", "Supply individual dependency modules")
    dependencies = tuple(islice(dependencies, MAX_MODULES))
    if len(dependencies) >= MAX_MODULES:
        raise LanguageError("INFERENCE_MODULES", "Too many dependencies for this source")
    plan = schedule_investigation(source, dependencies=dependencies)
    graph = plan["graph"]
    requests = [r for r in graph["nodes"] if "inversion" in r and binding in (None, r["name"])]
    if len(requests) != 1:
        raise LanguageError("INFERENCE_REQUEST", "Select an infer declaration with run, depth and work",
                            Span(**graph["span"]))
    request = requests[0]
    if inventory is not None:
        need(request, type(inventory) is InvestigationInputs and inventory._compilation == plan["compilation"],
             "CUSTODY", "Supply the inventory for this exact estimation and source")
    base = {"format": FORMAT, "source_sha256": graph["source_sha256"], "graph": graph["identity"],
            "compilation": plan["compilation"], "comparison": graph["comparison"],
            "inventory": inventory.identity if inventory is not None else None, "binding": request["name"],
            "request": request["identity"], "mode": request["inversion"]["mode"],
            "authority": {"held_read": False, "prediction_authorized": False, "model_selected": False,
                          "scientific_qualification": False, "rsi_eligibility": False}}
    if receipt is not None:
        expected = _record(receipt)
        if any(receipt.get(k) != v for k, v in base.items()):
            raise LanguageError("INFERENCE_REPLAY", "Use the original source, imports, fit and inventory")
    journals, work = [], Work(request)
    body = {**base, "models": []}
    try:
        _compute(source, dependencies, plan, request, inventory, access, work, journals, body)
    except LanguageError as error:
        if error.code == "CHECKER_SOURCE_CHANGED":
            raise
        body.update(status="REFUSED", failure=_diagnostic(error, work))
    compiler._unchanged_implementation()
    body.update(cost=work.report(), reads=_read_roster(journals))
    try:
        result = _seal(body)
    except LanguageError as error:
        if error.code != "ARTIFACT_RESOURCE_LIMIT":
            raise
        from .execution_refusal import fingerprint
        result = _seal({**base, "status": "REFUSED", "failure": _diagnostic(error, work),
                        "cost": work.report(), "partial_result": fingerprint(body),
                        "models": [], "reads": [], "read_count": len(body["reads"])})
    if receipt is not None and _record(result) != expected:
        raise LanguageError("INFERENCE_REPLAY", "Recomputed observations, alternatives, costs or result changed")
    return result
