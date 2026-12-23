"""Elaborate an optional bounded parameter search without opening any observations."""
from fractions import Fraction as Q

from .error_terms import _amount, _label
from .exact_wire import format_rational as wire
from .investigation_forms import insist
from .simulation_contract import MAX_WORK
from .types import compatible


def _effects(graph, row, typ, typed):
    fields = row["fields"]
    if not {"noise", "shared", "bias"}.intersection(fields):
        return
    site, args = graph.members[row["name"]], graph.args[row["name"]]
    insist("noise" in fields and ("shared" in fields) == ("bias" in fields), "INFERENCE",
           "Declare an independent error radius and pair a common factor with its signed effect", site)
    for field in ("noise", "bias"):
        if field in fields:
            insist(compatible(typed[field], typ), "UNIT", "Use the measurement units", args[field])
    radius = _amount(args["noise"])
    insist(radius >= 0, "INFERENCE", "Use a nonnegative error radius", args["noise"])
    row["discrepancy"] = {"noise": wire(radius), "bias": wire(_amount(args["bias"]) if "bias" in fields else Q()),
                          "shared": _label(fields["shared"], args["shared"]) if "shared" in fields else None}


def _rival(graph, row, typed):
    key = row["name"]
    args = graph.args[key]
    target = row["fields"]["site"]
    site = graph.rows[target]
    insist(site["operation"] == "law" and "component" not in site, "INFERENCE",
           "Select a local constitutive law as the comparison site", args["site"])
    insist(typed["value"] == graph.types[target], "UNIT",
           "A rival mechanism must preserve the site's type", args["value"])
    ancestors = graph._ancestors(graph.parents[key]["value"])
    insist(target not in ancestors, "CYCLE", "The competing expression must be independent of the replaced law",
           args["value"])
    insist(all(graph.ops[n] in {"stock", "source", "law", "exponential", "region", "frame", "timeline"}
               for n in ancestors), "INFERENCE", "Use prediction-time states and inputs in a competing law", args["value"])
    row["contract_only"] = ["site"]


def lower(graph, row, typ, typed):
    if row["operation"] == "sensor":
        return _effects(graph, row, typ, typed)
    if row["operation"] == "rival":
        return _rival(graph, row, typed)
    fields, rows = row["fields"], graph.rows
    if not {"run", "work", "depth", "rivals", "held"}.intersection(fields):
        return  # Original feasible-set declarations remain planning requests.
    key = row["name"]
    site = graph.members[key]
    insist({"run", "depth", "work"} <= fields.keys(), "INFERENCE",
           "An executable search needs a simulation, subdivision depth and operation budget", site)
    projections, held = fields["observations"], fields.get("held", [])
    rivals, variables = fields.get("rivals", []), fields["variables"]
    limit = (1 + len(rivals)) * fields["budget"]
    insist(len(variables) <= 12 and len(projections) <= 16 and len(held) <= 16 and len(rivals) <= 7
           and limit <= 4096 and fields["depth"] <= 32 and fields["work"] <= MAX_WORK,
           "LIMIT", "Reduce dimensions, depth, models, evaluations or charged operations", site)
    run = rows[fields["run"]]
    active = set(run["simulation"]["members"])
    mode = run["fields"]["mode"]
    insist(set(projections) == set(run["fields"].get("projections", ())), "INFERENCE",
           "Select a simulation projecting precisely the fit instruments. Reserve held instruments separately",
           graph.args[key]["run"])
    domains = {}
    slots = set()
    for name in variables:
        source = rows[name]
        f = source["fields"]
        insist(name in active and "range_si" in source and f.get("use", "predict") == "predict"
               and f["asset"] not in slots and source["type"]["name"] != "Integer" and "measurement" not in source,
               "INFERENCE", "Supply a distinct, bounded, continuous invariant fit parameter in the simulation",
               graph.members[name])
        aliases = [k for k in active if rows[k]["operation"] == "source" and rows[k]["fields"]["asset"] == f["asset"]]
        insist(aliases == [name], "INFERENCE", "Vary one binding per original. Reuse its name directly",
               graph.members[name])
        slots.add(f["asset"])
        domains[name] = {"bounds_si": source["range_si"], "dimension": source["dimension"],
                         "source": source["identity"]}
    observations, cutoffs = {}, set()
    for name in [*projections, *held]:
        match = rows[name]
        sensor = rows[match["fields"]["sensor"]]
        original = rows[sensor["fields"]["readings"]]
        f = original["fields"]
        predicted = rows[match["fields"]["prediction"]]
        insist(predicted["fields"]["solution"] == run["fields"]["solution"] and "measurement" in match,
               "SUPPORT", "Use corresponding predictions and instruments on the same solve", graph.members[name])
        if name in held:
            insist(f["role"] in {"score", "confirm"}, "EFFECT", "Reserve only held comparisons", graph.members[name])
            continue
        native = f.get("representation") == "native"
        insist(f["role"] == "fit" and f.get("use") == "develop" and "fit_at" in f and f["asset"] not in slots
               and (("samples" in f) == (mode == "scenario"))
               and (mode == "scenario" if native else len(f.get("samples", [None])) == 1),
               "EFFECT", "Use one distinct development original per instrument at an explicit fit cutoff",
               graph.members[sensor["fields"]["readings"]])
        insist("discrepancy" in sensor and "calibration_si" in sensor, "INFERENCE",
               "Declare the instrument domain and a justified error radius, including any signed shared effect",
               graph.members[sensor["name"]])
        if native:
            lo, hi = map(Q, sensor["calibration_si"])
            bounds = zip(f["samples"], f.get("highs", f["samples"]), strict=True)
            insist(all(lo <= Q(a) <= Q(b) <= hi for a, b in bounds), "RESPONSE",
                   "Keep every native sample interval inside the raw calibration domain",
                   graph.args[original["name"]]["samples"])
        slots.add(f["asset"])
        cutoffs.add(original["measurement"]["fit_utc_s"])
        observations[name] = {"contract": match["identity"], "sensor": sensor["identity"],
                              "reading": original["identity"], "effects_si": sensor["discrepancy"]}
    insist(len(cutoffs) == 1, "CLOCK", "Fit all instruments under a common development cutoff", site)
    for name in rivals:
        change = rows[name]
        insist(change["fields"]["site"] in active, "INFERENCE", "Change a law used by the selected run",
               graph.members[name])
    row["contract_only"] = ["held"] if held else []
    row["inversion"] = {"domains": domains, "observations": observations,
                        "held": {k: rows[k]["identity"] for k in held}, "authorized_reads": [],
                        "predicted": run["identity"], "mode": mode, "model_budget": fields["budget"],
                        "path_rule": "at_least_one_complete_joint_path", "posterior_established": False}
