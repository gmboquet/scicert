"""Typed model premises and scope checks, without establishing their truth."""

from .ast import export
from .compiler import digest
from .exact_wire import parse_rational
from .modules import _expression_path
from .scientific_schedule import ExactInterval, quantity_bounds, same_interval_clock, segment_interval, wire_bounds
from .scientific_support import elements, fields, label, need


def _overlap(*intervals):
    start = max(interval.start for interval in intervals)
    end = min(interval.end for interval in intervals)
    return start < end or (start == end and all(interval.includes(start) for interval in intervals))


def _exact_use(node, scope, code):
    clock = scope["time"]
    need(clock["kind"] == "interval", code, "the premise requires an exact interval on its source clock", node)
    _, declared = segment_interval(node, clock, ExactInterval.read(clock), code)
    return {**scope, "time": declared}


def lower_model_assumptions(node, scope, ports, members):
    """Retain a scoped quantity range or an already typed Boolean model constraint."""
    constraints = {member["name"]: member for member in members if member["kind"] == "constraint"}
    assumptions = {}
    for term in elements(node):
        possible = fields(term, {"id", "kind", "interval"}, {"port", "bounds", "constraint", "basis"})
        name, kind = label(possible["id"]), label(possible["kind"])
        need(name not in assumptions and kind in {"range", "predicate"}, "MODEL_ASSUMPTION",
             "declare one uniquely named range or Boolean premise", term)
        required = {"port", "bounds"} if kind == "range" else {"constraint"}
        spec = fields(term, {"id", "kind", "interval", *required}, {"basis"})
        basis = label(spec["basis"]) if "basis" in spec else None
        if kind == "range":
            path = _expression_path(spec["port"])
            port = ports.get(path[0]) if path and len(path) == 1 else None
            need(port is not None and port["unit"] is not None, "MODEL_ASSUMPTION_PORT",
                 "a range premise needs a typed local quantity", spec["port"])
            bounds = quantity_bounds(spec["bounds"], port["unit"]["dimension"], "MODEL_ASSUMPTION_RANGE")
            subject = {"port": port["contract_identity"], "port_name": port["name"], "unit": port["unit"],
                       "bounds_si": wire_bounds(bounds)}
            support = _exact_use(spec["interval"], port["support"], "MODEL_ASSUMPTION_SUPPORT")
        else:
            name_constraint = label(spec["constraint"])
            constraint = constraints.get(name_constraint)
            need(constraint is not None, "MODEL_ASSUMPTION_PREDICATE",
                 "select a named typed Boolean constraint of this model", spec["constraint"])
            premise = {"term": constraint["term"], "binding": constraint.get("component_use", {}).get("identity")}
            subject = {"constraint": name_constraint, "predicate": digest(premise),
                       "predicate_at": constraint["span"]}
            support = _exact_use(spec["interval"], scope, "MODEL_ASSUMPTION_SUPPORT")
        body = {"id": name, "kind": kind, "basis": basis, "support": support, "status": "OPEN_ASSUMPTION_EVIDENCE",
                "subject": subject, "at": export(term.span)}
        assumptions[name] = {**body, "identity": digest(body)}
    return list(assumptions.values())


def check_range_compatibility(assumptions, target, node, *, extra=()):
    """Reject contradictory bounds only when their exact uses overlap."""
    ranges = [*assumptions, *extra]
    target_interval = ExactInterval.read(target["time"])
    previous = {}
    for record in ranges:
        if record["kind"] != "range":
            continue
        subject = record["subject"]
        interval = ExactInterval.read(record["support"]["time"])
        low, high = map(parse_rational, subject["bounds_si"])
        seen = previous.setdefault(subject["port"], [])
        for old_interval, old_low, old_high in seen:
            need(not _overlap(interval, old_interval, target_interval) or max(low, old_low) <= min(high, old_high),
                 "MODEL_ASSUMPTION_CONFLICT", "jointly selected range premises cannot hold on their shared support", node)
        seen.append((interval, low, high))


def bind_assumptions(node, registered, target, fallback, inherited=()):
    """Bind sourced premises to one law or closure and describe their coverage."""
    at = fallback if node is None else node
    indexed = {record["id"]: record for record in registered}
    selected = {}
    explicit = set()
    for item in elements(node) if node is not None else ():
        name = label(item)
        need(name in indexed and name not in explicit, "MODEL_ASSUMPTION_REFERENCE",
             "select each registered assumption at most once", item)
        explicit.add(name)
        selected[name] = (indexed[name], item)
    for record in inherited:
        selected.setdefault(record["id"], (indexed[record["id"]], None))
    if not selected:
        return []
    interval = ExactInterval.read(target["time"])
    result = []
    for record, item in selected.values():
        support = record["support"]
        on_scope = (all(support[key] == target[key] for key in ("frame", "space"))
                    and same_interval_clock(support["time"], target["time"]))
        on_interval = on_scope and _overlap(ExactInterval.read(support["time"]), interval)
        if item is None and not on_interval:
            continue
        need(on_interval, "MODEL_ASSUMPTION_SUPPORT", "the premise must overlap this exact law or closure support", item or at)
        covers = ExactInterval.read(support["time"]).covers(interval)
        result.append({**record, "coverage": "DECLARED_FULL_SUPPORT" if covers else "OPEN_ASSUMPTION_COVERAGE",
                       "use_at": export((item or at).span)})
    check_range_compatibility(result, target, at)
    return result


def assumed_range(port, bounds, support):
    """Use declared model or closure limits in the same compatibility check."""
    return {"kind": "range", "support": support, "subject": {"port": port, "bounds_si": bounds}}


def lower_closure_validity(node, term, operator, operator_support, inventory, dimension, opening, scope, registered, inherited):
    """Track where an authored closure is declared applicable and what remains open."""
    if node.kind == "record_value":
        spec = fields(node, {"inventory", "interval"}, {"assumptions"})
        range_node = spec["inventory"]
        use = _exact_use(spec["interval"], scope, "CONSERVATION_CLOSURE_SUPPORT")
        closure_assumptions = spec.get("assumptions")
    else:
        range_node = node
        use = scope
        closure_assumptions = None
    validity = quantity_bounds(range_node, dimension, "CONSERVATION_CLOSURE")
    admissible = tuple(map(parse_rational, opening["admissible_si"]))
    need(max(validity[0], admissible[0]) <= min(validity[1], admissible[1]), "CONSERVATION_CLOSURE_DOMAIN",
         "a closure validity band must intersect the modeled admissible inventory", range_node)
    assumptions = bind_assumptions(closure_assumptions, registered, use, term, inherited)
    check_range_compatibility(assumptions, use, range_node, extra=(
        assumed_range(inventory, wire_bounds(validity), use), assumed_range(inventory, opening["admissible_si"], scope),
    ))
    time_covers = ExactInterval.read(use["time"]).covers(ExactInterval.read(scope["time"]))
    inventory_covers = validity[0] <= admissible[0] <= admissible[1] <= validity[1]
    body = {"operator": operator, "operator_support": operator_support, "inventory": inventory,
            "inventory_si": wire_bounds(validity), "support": use,
            "assumptions": assumptions, "time_coverage": "DECLARED_FULL_SUPPORT" if time_covers else "OPEN_CLOSURE_TIME_COVERAGE",
            "inventory_coverage": "DECLARED_FULL_RANGE" if inventory_covers else "OPEN_CLOSURE_INVENTORY_COVERAGE",
            "status": "OPEN_CONSTITUTIVE_VALIDITY_EVIDENCE", "at": export(node.span)}
    return {**body, "identity": digest(body)}
