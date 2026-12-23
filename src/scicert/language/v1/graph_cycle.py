"""Source-only paired changes. No protected measurement reaches the proposal procedure."""
from fractions import Fraction as Q
from itertools import islice

from . import compiler, graph_inputs, graph_results, graph_search
from .ast import LanguageError, Span
from .graph_arithmetic import Box, evaluate
from .graph_dynamics import Dynamics, need
from .graph_inference import _controls, _rows
from .graph_runtime import Work, _diagnostic, _layout, _seal
from .graph_trace import Trace
from .modules import MAX_MODULES
from .scheduler import schedule_investigation
from .source_review import diff_sources


def procedures():
    """Freeze the matched editing procedures independently of each problem's laws and names."""
    engine = compiler.digest(compiler.implementation_identity())
    return {arm: compiler.digest({"format": "scicert-paired-procedure/1", "engine": engine,
                                 "procedure": rule, "feedback": "no_assessment_input"})
            for arm, rule in (("baseline", "retain_declared_source"), ("revised", "apply_declared_change_once"))}


def prepare(source, dependencies, binding):
    if type(source) is not bytes or isinstance(dependencies, (str, bytes)):
        raise LanguageError("CYCLE_SOURCE", "Supply the source bytes and each library separately")
    dependencies = tuple(islice(dependencies, MAX_MODULES))
    if len(dependencies) == MAX_MODULES:
        raise LanguageError("CYCLE_SOURCE", "Too many proposal libraries")
    plan = schedule_investigation(source, dependencies=dependencies)
    rows = _rows(plan["graph"])
    choices = [row for name, row in rows.items() if row["operation"] == "cycle" and binding in (None, name)]
    if len(choices) != 1:
        raise LanguageError("CYCLE_SELECTION", "Select one declared cycle before issue",
                            Span(**plan["graph"]["span"]))
    return dependencies, plan, choices[0]


def _edit(source, deps, plan, cycle):
    """Change a single argument and re-elaborate the surrounding declarations and proof obligations."""
    graph = plan["graph"]
    before = _rows(graph)
    run = before[cycle["fields"]["run"]]
    proposal = before[cycle["fields"]["change"]]
    site = before[proposal["fields"]["site"]]
    field = "sensor" if proposal["operation"] == "remeasure" else "value"
    old = site["source_map"]["arguments"][field]
    new = proposal["source_map"]["arguments"][field]
    material = source[new["start"]:new["end"]]
    edited = source[:old["start"]] + material + source[old["end"]:]
    regenerated = schedule_investigation(edited, dependencies=deps)
    candidate = regenerated["graph"]
    after = _rows(candidate)
    target = after[site["name"]]
    revised = after[cycle["name"]]
    next_run = after[run["name"]]
    need(proposal, target["fields"][field] == proposal["fields"][field]
         and graph["comparison"] == candidate["comparison"]
         and revised["fields"] == cycle["fields"] and revised["cycle"] == cycle["cycle"]
         and next_run["fields"] == run["fields"]
         and _controls(before, run) == _controls(after, next_run)
         and all(before[k]["reads"] == after[k]["reads"] for k in before),
         "REVISION", "Keep the original input contracts, assessment, design and conjunction fixed")
    change = diff_sources(source, edited, before_dependencies=deps, after_dependencies=deps, preview=True)
    touched = sorted(k for k in before if before[k]["identity"] != after[k]["identity"])
    unchanged = target["fields"][field] == site["fields"][field]
    if field == "sensor":
        unchanged = before[site["fields"][field]]["fields"] == after[target["fields"][field]]["fields"]
    evidence = {"site": site["name"], "argument": field, "span": old, "replacement_span": new,
                "original": site["identity"], "replacement": target["identity"],
                "effect": "NO_CHANGE" if unchanged else "CHANGED",
                "changed_members": touched, "retire": [before[k]["identity"] for k in touched],
                "preview": compiler.digest(change), "claims": change["affected_claims"],
                "expect": proposal["fields"]["expect"], "contrary": proposal["fields"]["contrary"],
                "trigger": proposal["fields"]["trigger"], "trigger_observed": False,
                "revision": candidate["source_sha256"], "rollback": graph["source_sha256"]}
    return edited, regenerated, evidence


def _route(model, cycle, paths):
    """Check the preselected route only. Another successful disjunct cannot replace it."""
    rows = model.rows
    design = rows[cycle["fields"]["design"]]
    goal = rows[design["fields"]["goal"]]
    conditions = cycle["cycle"]["conditions"]
    specs = {k: goal["requirements"]["conditions"][k] for k in conditions}
    needed = {name for condition in specs.values() for name in condition["assignments"]}
    centers, effects = {}, {}
    for key in design["fields"]["components"]:
        item = rows[key]
        name = item["fields"]["binding"]
        if name in needed:
            req = item["requirements"]
            label = item["fields"].get("shared")
            errors = req["errors"]
            centers[name] = Box.point(Q(req["center"]))
            # p = center + b*z + e. compare uses center = p + bias*z + e.
            effects[name] = {"shared": label, "noise": Q(errors["local:" + name]),
                             "bias": -Q(errors["shared:" + label]) if label is not None else Q()}
    need(design, centers.keys() == needed and 0 < len(needed) <= 16, "ROUTE",
         "Supply a complete joint allocation for up to sixteen answers")
    reports = []
    for path in paths:
        data = path["continuous"]
        boxes = {k: Box(*map(Q, data["answers_si"][k])) for k in sorted(needed)}
        env = {**model.constants, **{rows[k]["fields"]["target"]: v for k, v in boxes.items()}}
        tests = {k: evaluate(spec["predicate"], env, goal, model.charge) for k, spec in specs.items()}
        joint = graph_search.compare(boxes, centers, effects, charge=lambda count: model.charge(design, count))
        reports.append({"conditions": tests, "allocation": joint,
                        "within": all(t is True for t in tests.values()) and not data["unmet_premises"]
                        and joint["status"] == "ENCLOSED"})
    return {"paths": reports, "within": all(t["within"] for t in reports), "established": False}


def _cost(cycle, work, memory, slots):
    return {"work": work.work, "limit": work.limit, "denied": work.denied,
            "memory": memory, "memory_limit": cycle["fields"]["memory"],
            "attempts": 1, "slots": slots, "by_operation": dict(work.by_operation)}


def _arm(source, deps, plan, cycle, paths, selection, procedure, work, slots):
    from .exact_wire import format_rational as wire

    rows = _rows(plan["graph"])
    run = rows[cycle["fields"]["run"]]
    work.limit = min(work.limit, run["fields"]["work"])
    memory = 0
    record = {"procedure": procedure, "compilation": plan["compilation"], "source": plan["graph"]["source_sha256"],
              "prediction_inputs": selection["selection_identity"], "predictions": {}, "decision": None}
    ceiling = cycle["fields"]["memory"]

    def retain(value):
        nonlocal memory
        size = len(compiler.canonical(value))
        need(cycle, memory + size <= ceiling, "MEMORY", "Retained evidence exceeds the arm's byte limit",
             retained=memory, requested=size, limit=ceiling)
        memory += size

    try:
        size = len(source) + sum(map(len, deps))
        need(cycle, size <= ceiling, "MEMORY", "The source and its libraries exceed the arm's byte limit",
             retained=0, requested=size, limit=ceiling)
        memory = size
        retain(plan)
        work(cycle, len(rows))
        model = Dynamics(plan["graph"], rows, run, work)
        specs, selected, tol = _layout(model, plan["graph"])
        lag = Q(selection["clock"]["reserve_s"]) + Q(run["fields"]["delivery"])
        trace = Trace(compiler.digest(record))
        levels = []
        for spec in specs:
            level = graph_results.grid(model, paths, lag, spec, trace, selected, levels[-1] if levels else None, tol)
            retain(level)
            levels.append(level)
        audits = graph_results.audits(model, levels, selected)
        retain(audits)
        outcome = graph_results.conclusion(levels, audits, selected)
        final = levels[-1]["paths"]
        route = _route(model, cycle, final)
        retain(route)
        forecast = {k: [Box(*map(Q, p["projections"][k]["continuous"]["bounds"])).wire() for p in final]
                    for k in run["fields"]["projections"]}
        summary = {"trajectory": compiler.digest(levels), "budgets": compiler.digest(audits),
                   "selection": selected["identity"] if selected else None, "route": route,
                   "delay_s": wire(lag), "predictions": forecast,
                   "answers_si": [p["continuous"]["answers_si"] for p in final], **outcome}
        trace.append({"operation": "issue", "work": work.work, "forecast": compiler.digest(summary)})
        result = trace.finish(outcome["status"], compiler.digest(summary))
        record.update(**summary, trace=result)
    except LanguageError as error:
        record.update(status="REFUSED", failure=_diagnostic(error, work))
    record["cost"] = _cost(cycle, work, memory, slots)
    return _seal(record)

def _failure(cycle, work, slots, procedure, plan, failure):
    return _seal({"procedure": procedure, "status": "REFUSED", "failure": failure,
                  "compilation": plan["compilation"], "source": plan["graph"]["source_sha256"],
                  "predictions": {}, "decision": None, "cost": _cost(cycle, work, 0, slots)})


def _contrast(edit, arms):
    a, b = arms["baseline"], arms["revised"]
    if a["status"] == "REFUSED" or b["status"] == "REFUSED":
        failed = [k for k, v in arms.items() if v["status"] == "REFUSED"]
        return "ROLLBACK", {"reason": "An arm could not issue a bounded trajectory.", "failed": failed,
                            "next": "Inspect the first refusal span, physical guards, ledger and resource account."}
    if edit["effect"] == "NO_CHANGE":
        return "NO_CHANGE", {"reason": "The selected operation has the same typed expression.",
                             "next": "Keep the original and identify a testable physical alternative."}
    forecasts = a["predictions"] == b["predictions"]
    answers = a["answers_si"] == b["answers_si"]
    if forecasts and answers:
        return "INDISTINGUISHABLE", {"reason": "Both alternatives give the same forecast and answer enclosures.",
                                     "next": "Change the forcing in a new development window where the laws differ, "
                                             "or measure an independent observable sensitive to the change."}
    disjoint = []
    for name in a["predictions"]:
        for index, (x, y) in enumerate(zip(a["predictions"][name], b["predictions"][name], strict=True)):
            if Box(*map(Q, x)).intersect(Box(*map(Q, y))) is None:
                disjoint.append({"observation": name, "path": index})
    return ("CONTRAST" if disjoint else "OPEN"), {
        "reason": ("At least one paired model response separates on this support." if disjoint else
                   "The proposed change leaves overlapping prediction enclosures."),
        "separated": disjoint, "answer_ranges_changed": not answers,
        "decision_changed": (None if None in (a["decision"], b["decision"]) else a["decision"] != b["decision"]),
        "next": "Resolve numerical and calibration limits on matched support. Use an independent observation "
                "to decide between hypotheses. Model separation alone provides no evidence of improvement."}


def issue_pair(source, deps, plan, cycle, *, inventory=None, access=None, registration=None, journal=None):
    """Build both forecast arms using exactly one immutable input selection, before any comparison."""
    graph = plan["graph"]
    rows = _rows(graph)
    fields = cycle["fields"]
    change, run = rows[fields["change"]], rows[fields["run"]]
    limit = min(fields["work"], run["fields"]["work"])
    slots = change["fields"]["rounds"] * change["fields"]["slots"]
    rules = procedures()
    mode = run["fields"]["mode"]
    if mode == "custody":
        from .investigation_access import InvestigationInputs
        need(cycle, type(inventory) is InvestigationInputs and inventory._compilation == plan["compilation"]
             and registration is not None and registration["binding"] == cycle["name"]
             and inventory.identity in registration["members"] and rules == registration["request"]["procedures"],
             "CUSTODY", "Issue only through a matched, registered evaluator population")
    else:
        need(cycle, inventory is None and access is None and registration is None,
             "CUSTODY", "A scenario cannot receive original access")
    costs = {k: Work(cycle) for k in rules}
    for work in costs.values():
        work.limit = limit
    edit, arms = None, {}
    try:
        costs["revised"](change, len(rows))
        proposed, revised, edit = _edit(source, deps, plan, cycle)
    except LanguageError as error:
        if error.code == "CHECKER_SOURCE_CHANGED":
            raise
        arms["revised"] = _failure(cycle, costs["revised"], slots, rules["revised"], plan,
                                    _diagnostic(error, costs["revised"]))
    meter = costs["baseline"]
    meter.site = {"stage": "inputs"}
    try:
        paths, inputs = graph_inputs.acquire(graph, rows, run, meter, inventory=inventory, access=access, journal=journal)
        shared_cost = meter.work
        arms["baseline"] = _arm(source, deps, plan, cycle, paths, inputs, rules["baseline"], meter, slots)
        if not arms.get("revised"):
            child = costs["revised"]
            child.site = {"stage": "shared_inputs"}
            # The prediction reader ran once. Charge both arms for all shared
            # input work, with no per-arm access to the calibration or score.
            child(run, shared_cost)
            arms["revised"] = _arm(proposed, deps, revised, _rows(revised["graph"])[cycle["name"]],
                                   paths, inputs, rules["revised"], child, slots)
    except LanguageError as error:
        for name in rules:
            if name not in arms:
                arms[name] = _failure(cycle, costs[name], slots, rules[name], plan,
                                      _diagnostic(error, costs[name]))
    status, diagnosis = _contrast(edit, arms)
    compiler._unchanged_implementation()
    member = inventory.identity if inventory is not None else None
    result = {"format": "scicert-graph-cycle/1", "graph": graph["identity"], "cycle": cycle["identity"],
              "source": graph["source_sha256"], "compilation": plan["compilation"], "binding": cycle["name"],
              "assessment": rows[cycle["cycle"]["assessment"]]["identity"], "stage": cycle["cycle"]["stage"],
              "mode": mode, "member": member, "inventory": member, "procedures": rules,
              "registration": None if registration is None else registration["identity"],
              "design": fields["design"], "route": fields["route"], "conditions": cycle["cycle"]["conditions"],
              "change": change["identity"], "edit": edit, "status": status, "diagnosis": diagnosis,
              "arms": arms, "rollback": graph["source_sha256"], "adopted": None,
              "cost": {"limit": 2 * limit, "work": sum(m.work for m in costs.values()),
                       "retained_bytes": sum(a["cost"]["memory"] for a in arms.values()),
                       "memory_per_arm": fields["memory"], "attempts": 2, "slots_per_arm": slots},
              "history": [{"arm": k, "record": arms[k]["identity"], "attempt": 1,
                           "result": arms[k]["status"], "parent": graph["source_sha256"]} for k in rules],
              "authority": {"observations_visible": False, "prediction_authorized": False,
                            "risk_established": False, "improvement": False, "promotion": False}}
    return _seal(result)


def cycle(source, *, dependencies=(), binding=None, receipt=None):
    """Execute an authored scenario pair. The separate host controls all protected operations."""
    deps, plan, row = prepare(source, dependencies, binding)
    need(row, row["cycle"]["mode"] == "scenario", "CUSTODY",
         "The host must register and seal custody cycles before independent assessment")
    result = issue_pair(source, deps, plan, row)
    if receipt is not None and compiler.canonical(receipt) != compiler.canonical(result):
        raise LanguageError("CYCLE_REPLAY", "Recomputed parent, alternative or paired history differs")
    return result
