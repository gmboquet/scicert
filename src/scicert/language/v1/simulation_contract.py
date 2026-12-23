"""Explicit source contracts for development simulations and host-controlled predictions."""
from fractions import Fraction as Q

from .exact_wire import format_rational as wire
from .investigation_forms import insist
from .investigation_requirements import _amount
from .question_identity import _References, _normalize
from .types import compatible, quantity_product

MAX_PATHS = 128
MAX_WORK = 20_000_000
MAX_SAMPLES = 4096


def samples(node):
    # Whether the axis is forecast paths or native sampling intervals is
    # known only after reading the complete source declaration.
    insist(node.kind == "array" and 0 < len(node["items"]) <= MAX_SAMPLES, "SIMULATION",
           "List a bounded nonempty series of exact sample literals", node)
    return [wire(_amount(item)) for item in node["items"]]


def _series(graph, row, typ):
    from .investigations import _check_expression

    key, fields = row["name"], row["fields"]
    args = graph.args[key]
    insist("samples" in fields and fields["role"] not in {"score", "confirm"}, "EFFECT",
           "Declare scenario predictions and development samples only", graph.members[key])
    if "representation" in fields:
        insist(fields["role"] == "fit" and fields.get("use") == "develop" and "fit_at" in fields
               and fields["sampling"] in ("instant", "mean"), "EFFECT",
               "Native samples require a timed development instrument and fit cutoff", args["representation"])
        count = 1 if fields["sampling"] == "instant" else len(fields["widths"])
        insist(len(fields["samples"]) == count, "SUPPORT",
               "Supply one physical sample per native interval or exactly one point", args["samples"])
        row["requires"].append("native_response_then_duration_mean")
    else:
        insist(len(fields["samples"]) <= MAX_PATHS, "SIMULATION",
               "List one literal per path, or a single common value", args["samples"])
    for field in ("samples", "highs"):
        if field in fields:
            for n in args[field]["items"]:
                actual = _check_expression(graph.checker, n, {}, "numeric")
                insist(compatible(actual, typ), "UNIT", f"Use the specified units for {key}", n)
    lo = fields["samples"]
    hi = fields.get("highs", lo)
    insist(len(lo) == len(hi) and all(Q(a) <= Q(b) for a, b in zip(lo, hi)), "SIMULATION",
           "Declare ordered bounds with matching path counts", args["samples"])
    row["requires"].append("scenario_only")


def _ledger(graph, row, typed):
    from .investigations import SECOND

    key, fields = row["name"], row["fields"]
    args = graph.args[key]
    site = graph.members[key]
    insist(fields["family"] == "ledger" and {"inventory", "residual"} <= fields.keys(),
           "BOUNDARY", "Specify an inventory and absolute residual limit together on a ledger", site)
    rate = quantity_product(typed["inventory"], SECOND, -1, site.span)
    insist(compatible(typed["value"], rate) and compatible(typed["inventory"], typed["residual"]),
           "UNIT", "Use an inventory, its rate and a tolerance in inventory units", site)
    bound = _amount(args["residual"])
    insist(bound >= 0, "BOUNDARY", "Use a nonnegative inventory residual bound", args["residual"])
    row["residual_limit_si"] = wire(bound)


def _calibration(graph, row, typed, typ):
    key, fields = row["name"], row["fields"]
    names = ("calibration_lower", "calibration_upper")
    insist(all(n in fields and compatible(typed[n], typ) for n in names), "UNIT",
           "Give both calibration endpoints in physical measurement units", graph.members[key])
    lo, hi = (_amount(graph.args[key][n]) for n in names)
    insist(lo <= hi, "RESPONSE", "Order calibration endpoints", graph.args[key][names[1]])
    row["calibration_si"] = [wire(lo), wire(hi)]


def lower(graph, row, typ, typed):
    key, fields = row["name"], row["fields"]
    op = row["operation"]
    if op == "source" and fields.keys() & {"samples", "highs", "representation"}:
        _series(graph, row, typ)
    elif op == "boundary" and fields.keys() & {"inventory", "residual"}:
        _ledger(graph, row, typed)
    elif op == "sensor" and fields.keys() & {"calibration_lower", "calibration_upper"}:
        _calibration(graph, row, typed, typ)
    elif op == "simulate":
        site, rows = graph.members[key], graph.rows
        solution = fields["solution"]
        insist(fields["paths"] <= MAX_PATHS and fields["work"] <= MAX_WORK,
               "LIMIT", "Reduce the path count or work allocation", site)
        insist(fields["mode"] in ("scenario", "custody"), "SIMULATION",
               "Select scenario or custody explicitly", graph.args[key]["mode"])
        goal = fields["goal"]
        roots = [goal, *fields.get("budgets", ())]
        for match in fields.get("projections", ()):
            device = rows[rows[match]["fields"]["sensor"]]
            original = rows[device["fields"]["readings"]]
            insist("representation" not in original["fields"] or fields["mode"] == "scenario", "EFFECT",
                   "Native scenario readings cannot enter custodial projections", graph.members[match])
            projected = rows[match]["fields"]["prediction"]
            roots.append(projected)
            insist("measurement" in rows[match], "CLOCK",
                   "Projection needs a registered forecast window and native measurement schedule", site)
        used = graph._ancestors(roots)
        insist({n for n in used if graph.ops[n] == "solve"} == {solution}, "SIMULATION",
               "Select a single trajectory used by the declared decision and summaries", site)
        for audit in fields.get("budgets", ()):
            design = rows[audit]["fields"]["design"]
            insist(rows[design]["fields"]["goal"] == goal, "SIMULATION",
                   "Bind each requested budget to the same decision", site)
        for n in sorted(used):
            original = rows[n]
            if original["operation"] != "source":
                continue
            data = original["fields"]
            authored = fields["mode"] == "scenario"
            insist((("samples" in data) == authored) and data.get("use", "predict") == "predict",
                   "SIMULATION", f"Select only {fields['mode']} prediction inputs for {n}", graph.members[n])
            if authored:
                insist(len(data["samples"]) in {1, fields["paths"]}, "SIMULATION",
                       "Declare a singleton or one sample per joint path", graph.args[n]["samples"])
        row["contract_only"] = ["projections"] if fields.get("projections") else []
        row["simulation"] = {"members": sorted(used), "authorized_reads": [], "prediction_only": True,
                             "comparison": graph.question["comparison_identity"]}
        from .investigations import _closure
        tests = {r["fields"]["decision"] for k, r in rows.items()
                 if k in used and r["operation"] == "requirement"}
        tests.update(k for k, r in graph.q.items() if r["role"] in ("constraint", "assume"))
        necessary = _closure(tests, graph.q)
        predicates = {}
        linker = _References(graph.context.module, graph.context.symbols)
        for name in sorted(necessary):
            item = graph.requirements.source[name]
            if item["role"] == "unknown":
                continue
            insist(item["role"] in ("decision", "constraint", "assume"), "SIMULATION",
                   "Bind a decision using prediction-time quantities only", item)
            predicates[name] = {"role": item["role"], "dependencies": graph.q[name]["dependencies"],
                                "value": _normalize(linker.expression(item["value"]))}
        row["simulation"]["predicates"] = predicates
        row["helpers"].update(graph.context.closure(linker.used))
        if "safe_prefix" in fields:
            from .graph_delivery import lower_prefix
            lower_prefix(graph, row)
        row["requires"].extend(("external_clock", "independent_comparison", "actual_delivery"))


def helper_expressions(graph):
    """Preserve closed pure constants in the same linked namespace as the equations."""
    needed = {h for r in graph.rows.values() for h in r["helpers"]}
    if not needed:
        return {}
    linker = _References(graph.context.module, graph.context.symbols)
    results = {}
    for decl in graph.context.module.declarations:
        if decl.kind == "let":
            linked = linker.declaration(decl)
            if linked["name"] in needed:
                results[linked["name"]] = _normalize(linked["value"])
    return results
