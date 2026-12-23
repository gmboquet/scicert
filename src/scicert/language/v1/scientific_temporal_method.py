"""Compile time integration and event requests against the selected physical system."""

from .ast import export
from .compiler import digest
from .exact_wire import format_rational as wire, parse_rational as read
from .modules import _expression_path
from .scientific_schedule import ExactInterval
from .scientific_support import _coordinate, budget, elements, fields, label, need
from .scientific_temporal_events import projections
from .scientific_temporal_scalar import scalar_plan
from .types import unit_info

_TIME = list(unit_info("s")[0])


def _nonnegative(node, dim):
    value = _coordinate(node, dim)
    need(value >= 0, "TIME_TOLERANCE", "use a nonnegative tolerance", node)
    return value


def _labels(node, span, required=False):
    values = [_coordinate(v, _TIME) for v in elements(node)]
    need((not required or values) and len(values) <= 128 and sorted(set(values)) == values
         and all(span.includes(t) for t in values), "TIME_LABELS",
         "use ordered unique samples on the declared clock, at most 128", node)
    return list(map(wire, values))


def _events(node, span, dim):
    seen, result = set(), []
    for item in elements(node):
        event = fields(item, {"id", "kind", "direction", "threshold", "maximum_width"}, {"samples"})
        name = label(event["id"])
        kind, direction = label(event["kind"]), label(event["direction"])
        need(name not in seen and len(seen) < 16 and direction in {"at_or_above", "at_or_below"}
             and kind in {"sampled", "continuous"} and (kind == "sampled") == ("samples" in event),
             "TIME_EVENT", "select one inclusive direction and specify samples only for sampled events", item)
        seen.add(name)
        labels = _labels(event["samples"], span, True) if "samples" in event else []
        result.append({"id": name, "kind": kind, "direction": direction, "samples_s": labels,
                       "threshold_si": wire(_coordinate(event["threshold"], dim)),
                       "maximum_width_s": wire(_nonnegative(event["maximum_width"], _TIME)), "at": export(item.span)})
    return result


def _split(contract, method, step, site):
    data = method.get("coupling_admissibility")
    need(data and type(data["order"]) is list and "continuum" in data,
         "TIME_SPLIT", "order the coupled continuum participants and declare their common slabs", site)
    continuum = data["continuum"]
    need(not continuum["algebraic"] and not continuum["receiver_to_producer"] and data["iteration"] is None,
         "TIME_SPLIT", "this ordered explicit split needs a one-way differential exchange", site)
    slabs, cost = [], 0
    for slab in data["slabs"]:
        span = ExactInterval.read(slab["time"])
        need(span.end - span.start <= step, "TIME_SPLIT",
             "the communication slab exceeds the selected time step", site)
        members = {s["model"]: s for s in slab["steps"]}
        stages = []
        for participant in contract["participant_order"]:
            substep = members[participant]
            cost += substep["count"]
            incoming = [edge["edge"] for edge in data["interfaces"]
                        if contract["ordered_ids"][edge["residual"]["terms"][1]["endpoint"][0]] == participant]
            outgoing = [edge["edge"] for edge in data["interfaces"]
                        if contract["ordered_ids"][edge["residual"]["terms"][0]["endpoint"][0]] == participant]
            stages.append({"model": participant, "count": substep["count"], "duration_s": substep["duration_s"],
                           "consume_opposite_integral": incoming, "publish_outward_integral": outgoing,
                           "operation": "forward_euler_with_conservative_subinterval_transfer"})
        slabs.append({"time": slab["time"], "stages": stages})
    return {"status": "OPEN_SPLIT_TRAJECTORY" if cost <= method["budget"] else "OPEN_SPLIT_BUDGET",
            "coupling": data["identity"], "system": continuum["identity"], "slabs": slabs, "work": cost,
            "split_error": digest(data["splitting"]), "independent_residuals": digest(data["interfaces"]),
            "transport_limit": continuum["forward_euler_transport"],
            "requires": ["common_cut_ownership", "sum_subinterval_transfers_to_shared_integral",
                         "independent_trace_mismatch", "joint_solution_difference", "dense_splitting_error"]}


def lower(node, step_node, name, rows, method, mesh):
    control = {"pin", "precision", "iterations"}
    raw = fields(node, {"scheme", "state", "samples", "events"}, {"nonlinear", "state_error", "halvings"} | control)
    scheme = label(raw["scheme"])
    need(scheme == "automatic" or not control & raw.keys(), "TIME_SELECTION",
         "use selection controls only with the automatic storage solver", node)
    step = _coordinate(step_node, _TIME)
    need(step > 0 and scheme in {"forward_euler", "backward_euler", "ordered_split", "automatic"},
         "TIME_SCHEME", "select a supported time update and positive step", step_node)
    solve = rows[name].get("solve")
    split = scheme == "ordered_split"
    need(split == (solve is not None), "TIME_SPLIT", "a coupled model needs the ordered split route", node)
    models = solve["models"] if solve else [name]
    path = _expression_path(raw["state"])
    need(path and len(path) == 2 and path[0] in models, "TIME_STATE", "select one system inventory", raw["state"])
    model = rows[path[0]]["model"]
    law = next((q for q in model.get("conservation", ()) if q["storage_name"] == path[1]), None)
    need(law is not None, "TIME_STATE", "time integration needs a declared balance", raw["state"])
    request = next(r for r in model["variations"]["requests"]
                   if r["kind"] == "balance" and r["source_identity"] == law["identity"])
    clock, dim = law["support"]["time"], law["storage_unit"]["dimension"]
    span = ExactInterval.read(clock)
    samples = _labels(raw["samples"], span)
    events = _events(raw["events"], span, dim)
    labels = sorted(set(samples).union(*(e["samples_s"] for e in events)), key=read)
    need(len(labels) <= 128, "TIME_LABELS", "at most 128 distinct sample labels per method", node)
    result = {"scheme": scheme, "maximum_step_s": wire(step), "clock": clock, "budget": method["budget"],
              "model": rows[path[0]]["identity"], "state": law["storage"], "law": law["identity"],
              "request": request["identity"], "events": events, "samples_s": samples, "all_labels_s": labels,
              "execution_authorized": False, "at": export(node.span)}
    if split:
        need(not raw.keys() & {"nonlinear", "state_error", "halvings"},
             "TIME_SPLIT", "the common slabs own subcycling and splitting allowances", node)
        need(type(solve["order"]) is list, "TIME_SPLIT", "declare an explicit order", node)
        result["ordered_ids"] = {m: rows[m]["identity"] for m in models}
        result["participant_order"] = [rows[m]["identity"] for m in solve["order"]]
        plan = _split(result, method, step, node)
    else:
        need({"state_error", "halvings"} <= raw.keys() and
             ("nonlinear" in raw) == (scheme == "backward_euler"), "TIME_OPTIONS",
             "supply state error, refinement limit and implicit-only stopping options", node)
        options = {"scheme": scheme, "state_error": _nonnegative(raw["state_error"], dim),
                   "halvings": budget(raw["halvings"], maximum=12)}
        if scheme == "automatic":
            from .scientific_method_selection import choose

            return choose(raw, result, rows[path[0]], law, request, span, step, options, mesh)
        result.update(state_error_si=wire(options["state_error"]), halvings=options["halvings"])
        if "nonlinear" in raw:
            settings = fields(raw["nonlinear"], {"solver", "limit", "residual", "algebraic_error"})
            solver = label(settings["solver"])
            need(solver in {"picard", "newton"}, "TIME_SOLVER", "choose Picard or Newton", settings["solver"])
            limits = {"solver": solver, "limit": budget(settings["limit"], positive=True, maximum=32),
                      "residual": _nonnegative(settings["residual"], dim),
                      "algebraic_error": _nonnegative(settings["algebraic_error"], dim)}
            options["nonlinear"] = limits
            result["nonlinear"] = {"solver": solver, "limit": limits["limit"],
                                   "residual_si": wire(limits["residual"]),
                                   "algebraic_error_si": wire(limits["algebraic_error"])}
        result["update_identity"] = digest({key: value for key, value in result.items()
                                            if key not in {"events", "samples_s", "all_labels_s", "at"}})
        plan = scalar_plan(model, law, request, span, step, options, method["budget"], result["update_identity"])
    result.update(plan=plan, projection=projections(plan, labels, events))
    return {**result, "identity": digest(result)}
