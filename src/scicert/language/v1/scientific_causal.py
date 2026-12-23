"""Compile a binary intervention separately from a conditional association."""

from collections import deque
from graphlib import CycleError, TopologicalSorter

from .exact_wire import format_rational, parse_rational
from .modules import _expression_path
from .scientific_support import _coordinate, _pair, elements, fields, label, need, unit
from .source_review import _reachable
from .types import unit_info

_SECONDS = list(unit_info("s")[0])


METHOD = "stratified_contrast/1"


def backdoor_path(parents, treatment, outcome, controls):
    """Find an open path in the ancestral moral graph after deleting outgoing arrows.

    Moral edges connect parents of a common child in the ancestral
    subgraph. A returned witness is a path in this graph, not a claim
    that every step is a direct causal link.
    """
    graph = {key: set(sources) - {treatment} for key, sources in parents.items()}
    ancestors = _reachable({treatment, outcome, *controls}, graph)
    adjacent = {key: set() for key in ancestors}
    for child in ancestors:
        family = {child, *graph[child]}
        for key in family:
            adjacent[key].update(family - {key})
    queue, paths = deque([treatment]), {treatment: [treatment]}
    while queue:
        current = queue.popleft()
        if current == outcome:
            return paths[current]
        for other in sorted(adjacent[current] - set(controls) - paths.keys()):
            paths[other] = [*paths[current], other]
            queue.append(other)
    return []


def _variables(node, arrows):
    variables, parents = {}, {}
    need(2 <= len(elements(node)) <= 64, "CAUSAL", "declare two through 64 causal variables", node)
    for item in elements(node):
        spec = fields(item, {"variable", "at", "visibility"})
        name, visible = label(spec["variable"]), label(spec["visibility"])
        t = _coordinate(spec["at"], _SECONDS)
        need(name not in parents and visible in {"observed", "latent"} and t >= 0,
             "CAUSAL", "choose distinct timed variables and observed or latent status", item)
        variables[name] = {"time_s": format_rational(t), "visibility": visible}
        parents[name] = set()
    for pair in elements(arrows):
        values = elements(pair)
        need(len(values) == 2, "CAUSAL", "an arrow needs a cause and effect", pair)
        left, right = map(label, values)
        need(left in parents and right in parents and left not in parents[right]
             and parse_rational(variables[left]["time_s"]) <= parse_rational(variables[right]["time_s"]),
             "CAUSAL", "arrows require declared variables, temporal order and no duplicates", pair)
        parents[right].add(left)
    try:
        TopologicalSorter(parents).prepare()
    except CycleError:
        need(False, "CAUSAL", "causal arrows must form a directed acyclic graph", arrows)
    return variables, parents


def lower(props, rows):
    """Compile the protocol even if the stated adjustment cannot identify its target."""
    need("prior" not in props and "diagnostics" in props, "CAUSAL",
         "the stratified comparison needs diagnostic controls and no prior", props["method"])
    tables = elements(props["data"])
    need(len(tables) == 1 and 1 <= int(props["budget"]["text"]) <= 65536,
         "CAUSAL", "bind one finite panel with at most 65536 units", props["data"])
    panel = rows[_expression_path(tables[0])[0]]
    source = panel.get("source_contract")
    need(source is not None and source["kind"] == "observation" and panel["data_role"] in {"issue", "training"},
         "CAUSAL", "use a versioned, pre-issue observation panel", props["data"])
    p = fields(props["parameters"], {"variables", "arrows", "treatment", "outcome", "active", "control",
                                     "adjust", "unit", "range", "support", "clock", "enrolled"})
    variables, parents = _variables(p["variables"], p["arrows"])
    t, y, active, control = (label(p[k]) for k in ("treatment", "outcome", "active", "control"))
    adjust = [label(x) for x in elements(p["adjust"])]
    observed = {k for k, row in variables.items() if row["visibility"] == "observed"}
    times = {k: parse_rational(row["time_s"]) for k, row in variables.items()}
    need({t, y, *adjust} <= observed and len({t, y, *adjust}) == 2 + len(adjust)
         and times[t] < times[y] and active != control, "CAUSAL",
         "require distinct observed treatment, later outcome, measured controls and different arms", props["parameters"])
    clock = label(p["clock"])
    stamp = panel["dataset"]["time"]
    need(clock == stamp["clock"] == "utc" and source.get("event")
         and source["event"][0] <= min(times.values()) and max(times.values()) <= source["event"][1],
         "CAUSAL", "UTC seconds must fall inside the panel event clock", p["clock"])
    if stamp["kind"] != "nominal":
        from .scientific_sensor import _contains

        need(stamp.get("epoch") == "unix" and stamp["kind"] == "interval"
             and _contains(stamp, min(times.values()), max(times.values()), (True, True)),
             "CAUSAL", "declared event times must match the original UTC support", p["clock"])
    chart = unit(p["unit"])
    observed_layout = panel["dataset"]["measurement"]
    need(observed_layout is None or observed_layout["unit"] == chart, "CAUSAL",
         "the outcome unit must match the panel", p["unit"])
    def measured(item):
        return _coordinate(item, chart["dimension"])
    support = _pair(p["range"], measured)
    roster = [label(x) for x in elements(p["enrolled"])]
    need(len(roster) == len(set(roster)) == int(props["budget"]["text"]), "CAUSAL",
         "enumerate each original unit once and match the budget", p["enrolled"])

    goal = fields(props["criterion"], {"operation", "estimand", "population", "target_population",
                                       "regime", "target_regime", "assumptions", "bias"})
    operation, estimand = label(goal["operation"]), label(goal["estimand"])
    need((operation, estimand) in {("condition", "standardized_mean_difference"),
                                  ("intervene", "average_treatment_effect")}, "CAUSAL",
         "conditioning and intervention have different estimands", props["criterion"])
    assumptions = {k: label(value) for k, value in fields(goal["assumptions"],
                   {"consistency", "exchangeability", "no_interference", "selection"}).items()}
    need(set(assumptions.values()) <= {"assumed", "unknown"}, "CAUSAL",
         "state each assumption as assumed or unknown", goal["assumptions"])
    origin = [label(goal[k]) for k in ("population", "regime")]
    destination = [label(goal[k]) for k in ("target_population", "target_regime")]
    diag = fields(props["diagnostics"], {"negative", "early", "late", "negative_limit", "trend_limit"})
    negative, early, late = (label(diag[k]) for k in ("negative", "early", "late"))
    need({negative, early, late} <= observed and len({t, y, *adjust, negative, early, late}) == 5 + len(adjust)
         and times[early] < times[late] < times[t] and times[negative] < times[t], "CAUSAL",
         "use a separate negative control and two ordered pre-treatment outcomes", props["diagnostics"])
    radii = {"bias": measured(goal["bias"]), **{k: measured(diag[k]) for k in ("negative_limit", "trend_limit")}}
    need(min(radii.values()) >= 0, "CAUSAL", "bias and diagnostic limits must be nonnegative", props["diagnostics"])
    path = backdoor_path(parents, t, y, adjust)
    post = [name for name in adjust if times[name] >= times[t] or t in _reachable([name], parents)]
    blockers = ["ASSUMPTION_" + key.upper() for key in sorted(assumptions) if assumptions[key] != "assumed"]
    if path:
        blockers.append("OPEN_BACKDOOR")
    if post:
        blockers.append("POST_TREATMENT_ADJUSTMENT")
    return {"format": METHOD, "dataset": panel["identity"], "original": source["original"],
            "variables": variables, "parents": {k: sorted(v) for k, v in parents.items()},
            "operation": operation, "estimand": estimand, "adjust": adjust,
            "treatment": t, "active": active, "control": control, "outcome": y,
            "negative": negative, "early": early, "late": late, "unit": chart, "support": label(p["support"]),
            "frame": panel["dataset"]["frame"], "time": stamp, "enrolled": roster, "population": origin, "transport_to": destination,
            "assumptions": assumptions, "backdoor_witness": path, "post_treatment": post,
            "source_blockers": blockers, "transport_blockers": [] if origin == destination else ["TARGET_SHIFT"],
            "bounds_si": list(map(format_rational, support)),
            "radii_si": {k: format_rational(x) for k, x in radii.items()},
            "causal_effect_established": False}
