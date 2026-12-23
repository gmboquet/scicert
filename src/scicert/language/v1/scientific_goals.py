"""Backward exact error and risk allocations on a fixed scientific decision."""

from fractions import Fraction

from scicert.campaign.scientific_provenance import is_pin

from .ast import export
from .compiler import digest
from .exact_wire import format_rational, parse_rational
from .scientific_requirements import _roster
from .scientific_support import _coordinate, _factor, budget, elements, fields, label, need, unit
from .types import unit_info


FORMAT = "scicert-scientific-goal-budgets/1"
_SECONDS = list(unit_info("s")[0])


def _pin(node):
    value = label(node)
    need(is_pin(value), "GOAL_ORIGINAL", "name the exact original digest", node)
    return value


def _probability(node):
    value = _factor(node)
    need(0 <= value <= 1, "GOAL_RISK", "a probability budget must lie in the closed unit interval", node)
    return value


def _reach(root, children):
    reached, pending = set(), [root]
    while pending:
        name = pending.pop()
        if name not in reached:
            reached.add(name)
            pending.extend(children[name])
    return reached


def _design(node, contract):
    selections = _roster(node, {"group", "member"}, "group")
    children = {}
    for name in contract["order"]:
        direct = [entry["node"] for entry in contract["prerequisites"][name]]
        group = contract["groups"].get(name)
        if group is not None:
            options = group["members"]
            if group["operator"] == "any" and name in selections:
                selected, _ = selections[name]
                member = label(selected["member"])
                need(member in options, "GOAL_DESIGN", "choose one of the declared alternatives", selected["member"])
                direct.append(member)
            elif group["operator"] == "all":
                direct.extend(options)
        children[name] = list(dict.fromkeys(direct))

    active = _reach(contract["ultimate"], children)
    expected = {name for name, group in contract["groups"].items() if name in active and group["operator"] == "any"}
    need(selections.keys() == expected, "GOAL_DESIGN", "choose one member of every active any-rule", node)
    return active, children, {key: label(row["member"]) for key, (row, _) in selections.items()}


def _risk_rules(node):
    terms = _roster(node, {"id", "event", "floor", "ceiling"}, "id")
    originals, result = set(), {}
    for name, (row, item) in terms.items():
        event = _pin(row["event"])
        minimum, maximum = _probability(row["floor"]), _probability(row["ceiling"])
        need(event not in originals and minimum <= maximum, "GOAL_RISK",
             "a shared probability event has one exact identity and a valid interval", item)
        originals.add(event)
        result[name] = {"identity": event, "floor": minimum, "ceiling": maximum, "at": export(item.span)}
    return result


def _leaves(node, expected, claims, risk):
    result = {}
    for item in elements(node):
        row = fields(item, {"claim", "kind", "delay_floor", "delay_ceiling"}, {"floor", "ceiling", "unit", "risk"})
        name, kind = label(row["claim"]), label(row["kind"])
        need(name in expected and name not in result, "GOAL_LEAF", "bind each active claim once", row["claim"])
        selected = row.keys() - {"claim", "kind", "delay_floor", "delay_ceiling"}
        minimum_delay, maximum_delay = (_coordinate(row[key], _SECONDS) for key in ("delay_floor", "delay_ceiling"))
        need(0 <= minimum_delay <= maximum_delay, "GOAL_LEAF", "delay bounds need a nonnegative ordered range", item)
        record = {"kind": kind, "at": claims[name]["at"], "observable": claims[name]["target"],
                  "bound_at": export(item.span), "event": None, "dimension": None,
                  "delay": {"floor": minimum_delay, "ceiling": maximum_delay}}
        if "risk" in selected:
            event = label(row["risk"])
            need(event in risk, "GOAL_RISK", "reference one declared probability event", row["risk"])
            record["event"] = event
        if kind == "qualitative":
            need(selected <= {"risk"}, "GOAL_LEAF", "a qualitative leaf has no numeric error allowance", item)
        else:
            need(kind == "numeric" and {"unit", "floor", "ceiling"} <= selected,
                 "GOAL_LEAF", "a numeric leaf needs a quantity unit and exact error range", item)
            chart = unit(row["unit"])
            observed = claims[name].get("observable_unit")
            need(observed is not None and chart["dimension"] == observed["dimension"], "GOAL_LEAF",
                 "allocate numeric error in the bound observable's dimension", row["unit"])
            low, high = (_coordinate(row[key], chart["dimension"]) for key in ("floor", "ceiling"))
            need(0 <= low <= high, "GOAL_LEAF", "numeric error bounds need a nonnegative ordered range", item)
            record.update(dimension=chart["dimension"], unit=chart, floor=low, ceiling=high)
        result[name] = record
    need(result.keys() == expected, "GOAL_LEAF", "retain the full active claim roster", node)
    return result


def _constraints(node, contract, active, children, leaves):
    rows = _roster(node, {"target", "justification", "terms"}, "target")
    expected = contract["limits"].keys() & active
    need(rows.keys() == expected, "GOAL_LIMIT", "carry every active registered error limit into its design", node)
    records = {}
    for target, (row, item) in rows.items():
        cap = contract["limits"][target]
        expected_terms = _reach(target, children) & leaves.keys()
        terms = _roster(row["terms"], {"claim", "error_weight", "delay_weight"}, "claim")
        need(bool(expected_terms) and terms.keys() == expected_terms, "GOAL_LIMIT",
             "declare monotone coefficients for every active descendant of this limit", row["terms"])
        error_weights, delay_weights = {}, {}
        for claim, (spec, _) in terms.items():
            error, delay = (_factor(spec[key]) for key in ("error_weight", "delay_weight"))
            numeric = leaves[claim]["kind"] == "numeric"
            need(error >= 0 and delay >= 0 and (error == 0 or (numeric and leaves[claim]["dimension"] == cap["unit"]["dimension"])),
                 "GOAL_LIMIT", "use nonnegative weights and match the dimensions of any nonzero error contribution", spec["error_weight"])
            if error:
                error_weights[claim] = error
            if delay:
                delay_weights[claim] = delay
        records[target] = {
            "error": {"ceiling": parse_rational(cap["tolerance_si"]) - parse_rational(cap["reserve_si"]),
                      "coefficients": error_weights},
            "delay": {"ceiling": parse_rational(cap["deadline_s"]), "coefficients": delay_weights},
            "justification": _pin(row["justification"]), "at": export(item.span), "original_limit": cap,
        }
    return records


def _monotone_ranges(variables, constraints):
    """Optimize each allowance while holding the other variables at their floors."""
    lower = {key: row["floor"] for key, row in variables.items()}
    upper = {key: row["ceiling"] for key, row in variables.items()}
    slacks, violations = {}, []
    for key, row in constraints.items():
        slack = row["ceiling"] - sum(weight * lower[name] for name, weight in row["coefficients"].items())
        slacks[key] = format_rational(slack)
        if slack < 0:
            violations.append(key)
        else:
            for name, weight in row["coefficients"].items():
                if weight:
                    upper[name] = min(upper[name], lower[name] + slack / weight)
    extrema = None if violations else {key: [format_rational(lower[key]), format_rational(upper[key])] for key in variables}
    return extrema, slacks, violations


def _report(row, item, contract, risk_events, risk_limit):
    active, children, selections = _design(row["choose"], contract)
    leaves = _leaves(row["leaves"], active & contract["claims"].keys(), contract["claims"], risk_events)
    coupled = _constraints(row["constraints"], contract, active, children, leaves)
    numbers = {key: leaf for key, leaf in leaves.items() if leaf["kind"] == "numeric"}
    delays = {key: leaf["delay"] for key, leaf in leaves.items()}
    extents, error_margins, error_excess = _monotone_ranges(numbers, {key: row["error"] for key, row in coupled.items()})
    times, time_margins, time_excess = _monotone_ranges(delays, {key: row["delay"] for key, row in coupled.items()})
    active_risk = {name: event for name, event in risk_events.items() if any(leaf["event"] == name for leaf in leaves.values())}
    union = {"risk": {"ceiling": risk_limit, "coefficients": dict.fromkeys(active_risk, Fraction(1))}}
    risk_extents, _, over_risk = _monotone_ranges(active_risk, union if risk_limit < 1 else {})
    minimum_union = min(Fraction(1), sum(event["floor"] for event in active_risk.values()))
    feasible = not (error_excess or time_excess or over_risk)
    status = "INFEASIBLE_DECLARED_BUDGET"
    if feasible:
        nonunique = any(a != b for bounds in (extents, times, risk_extents) for a, b in bounds.values())
        status = "FEASIBLE_NONUNIQUE" if nonunique else "FEASIBLE_UNIQUE"
    ancestors = {name: _reach(name, children) - {name} for name in active}
    leaf_reports = {}
    for name, leaf in leaves.items():
        parents = sorted(parent for parent, descendants in ancestors.items() if name in descendants)
        leaf_reports[name] = {key: leaf[key] for key in ("at", "observable", "event", "bound_at", "kind")} | {
            "parent_decisions": parents,
            "limits": sorted(target for target in coupled if name in ancestors[target]),
            "unit": leaf.get("unit"),
            "local_error_ceiling_si": format_rational(numbers[name]["ceiling"]) if name in numbers else None,
            "allocation_si": format_rational(numbers[name]["floor"]) if feasible and name in numbers else None,
            "marginal_budget_si": extents.get(name) if feasible else None,
            "allocated_delay_s": format_rational(delays[name]["floor"]) if feasible else None,
            "marginal_delay_s": times[name] if feasible else None,
        }
    return {"status": status, "at": export(item.span), "branch_choices": selections, "leaves": leaf_reports,
            "active_requirements": sorted(active), "error_limit_slacks_si": error_margins,
            "deadline_slacks_s": time_margins, "violated_limits": error_excess, "violated_deadlines": time_excess,
            "coupled_limits": {target: {
                **constraint, **{kind: _constraint_wire(constraint[kind]) for kind in ("error", "delay")},
            } for target, constraint in coupled.items()},
            "risk": {"events": {name: {"identity": event["identity"],
                                      "affected_claims": sorted(key for key, leaf in leaves.items() if leaf["event"] == name),
                                      "allocated": format_rational(event["floor"]) if feasible else None,
                                      "marginal_budget": risk_extents[name] if feasible else None}
                                for name, event in active_risk.items()},
                     "union_bound_slack": format_rational(risk_limit - minimum_union), "violated": bool(over_risk)}}


def _constraint_wire(row):
    return {"ceiling": format_rational(row["ceiling"]),
            "coefficients": {key: format_rational(value) for key, value in row["coefficients"].items()}}


def lower_goal_budgets(node, contract):
    spec = fields(node, {"adoption", "population", "risk", "events", "designs"})
    population = fields(spec["population"], {"original", "count"})
    base = {"format": FORMAT, "requirement_contract": contract["contract"], "decision": contract["decision"],
            "adoption_original": _pin(spec["adoption"]), "status": "OPEN_ADOPTION",
            "population": {"original": _pin(population["original"]), "count": budget(population["count"], positive=True)},
            "risk_limit": format_rational(_probability(spec["risk"]))}
    risk_limit = parse_rational(base["risk_limit"])
    events = _risk_rules(spec["events"])
    designs = _roster(spec["designs"], {"id", "choose", "leaves", "constraints"}, "id")
    need(1 <= len(designs) <= 64 and len(events) <= 128, "GOAL_DESIGN", "declare a bounded design and risk family", node)
    reports = {name: _report(row, item, contract, events, risk_limit) for name, (row, item) in designs.items()}
    used = {event for report in reports.values() for event in report["risk"]["events"]}
    need(used == events.keys(), "GOAL_RISK", "every declared probability event must have an affected claim", spec["events"])
    return {**base, "allocation": "simultaneous_floor_witness_and_conditional_coordinate_extrema",
            "designs": reports, "identity": digest(base)}
