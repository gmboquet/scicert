"""Compile scientific decision decompositions and check declared allocations."""

from fractions import Fraction
from graphlib import CycleError

from .ast import LanguageError, export
from .compiler import digest
from .dependency_order import dependency_waves
from .exact_wire import format_rational
from .questions import semantic_tree
from .scientific_support import _coordinate, elements, fields, label, need, unit
from .studies.requirements import _combine
from .types import unit_info


_TIME = list(unit_info("s")[0])
_MAX_NODES = 128
_MAX_CHOICES = 64
_STATUSES = {"SUPPORTED", "REFUTED", "INCONCLUSIVE", "BLOCKED"}


def _roster(node, keys, identity):
    result = {}
    for item in elements(node):
        row = fields(item, keys)
        key = label(row[identity])
        need(key not in result, "REQUIREMENT", f"repeated requirement key {key}", row[identity])
        result[key] = row, item
    return result


def _members(node, allowed):
    names = [label(value) for value in elements(node)]
    need(bool(names) and len(names) == len(set(names)) and set(names) <= allowed,
         "REQUIREMENT", "select distinct members of the declared requirement roster", node)
    return names


def _decomposition(spec, leaf_names):
    named = _roster(spec["groups"], {"id", "operator", "members"}, "id")
    known = leaf_names | named.keys()
    need(len(known) <= _MAX_NODES and not leaf_names & named.keys(), "REQUIREMENT",
         "requirement nodes must use distinct names within the roster limit", spec["groups"])
    edges = {name: {} for name in sorted(known)}
    groups = {}
    for name, (row, item) in named.items():
        op = label(row["operator"])
        need(op in {"all", "any"}, "REQUIREMENT", "a sufficient rule must select all or any", row["operator"])
        children = _members(row["members"], known)
        for child, site in zip(children, elements(row["members"]), strict=True):
            edges[name][child] = site
        groups[name] = {"operator": op, "members": children, "at": export(item.span),
                        "implication": "equivalent_to_rule_and_prerequisites"}

    necessary = {name: {} for name in sorted(known)}
    for item in elements(spec["necessary"]):
        row = fields(item, {"parent", "prerequisite"})
        parent, prerequisite = label(row["parent"]), label(row["prerequisite"])
        need(parent in known and prerequisite in known and prerequisite not in necessary[parent],
             "REQUIREMENT", "select a named parent and one distinct necessary prerequisite", item)
        edges[parent][prerequisite] = row["prerequisite"]
        necessary[parent][prerequisite] = export(item.span)

    ultimate = label(spec["ultimate"])
    need(ultimate in known, "REQUIREMENT", "select an ultimate requirement", spec["ultimate"])
    try:
        waves = dependency_waves(edges)
    except CycleError as error:
        cycle = error.args[1]
        raise LanguageError("SCI_RSI_REQUIREMENT", "cyclic requirement dependencies",
                            edges[cycle[1]][cycle[0]].span) from None
    reached, pending = set(), [ultimate]
    while pending:
        name = pending.pop()
        if name not in reached:
            reached.add(name)
            pending.extend(edges[name])
    need(reached == known, "REQUIREMENT", "every requirement must support the ultimate decision", spec["ultimate"])
    return ultimate, groups, necessary, [name for wave in waves for name in wave]


def _nonnegative(node, dimensions):
    result = _coordinate(node, dimensions)
    need(result >= 0, "REQUIREMENT", "required budgets must be nonnegative", node)
    return result


def _quantity_bounds(row, chart, error_key, time_key):
    return _nonnegative(row[error_key], chart["dimension"]), _nonnegative(row[time_key], _TIME)


def _limit(row):
    chart = unit(row["unit"])
    tolerance, deadline = _quantity_bounds(row, chart, "tolerance", "deadline")
    reserve = _nonnegative(row["margin"], chart["dimension"])
    return chart, tolerance, reserve, deadline


def _allocation(row, node, limit, group):
    chart, tolerance, reserve, deadline = limit
    parts = _roster(row["terms"], {"claim", "error", "delay"}, "claim")
    need(parts.keys() == set(group["members"]), "REQUIREMENT",
         "each allocation must cover every member of its selected all-rule once", row["terms"])
    shared = _roster(row["shared"], {"source", "affects", "error", "delay"}, "source")
    need(len(shared) <= _MAX_NODES, "REQUIREMENT", "too many shared error sources", row["shared"])

    def term(declaration, at):
        error, delay = _quantity_bounds(declaration, chart, "error", "delay")
        return {"max_error_si": format_rational(error), "max_delay_s": format_rational(delay), "at": export(at.span)}, error, delay

    error_total, delay_total = reserve, Fraction(0)
    components, joint = {}, {}
    for name, (declaration, at) in parts.items():
        components[name], error, delay = term(declaration, at)
        error_total += error
        delay_total += delay
    for name, (declaration, at) in shared.items():
        record, error, delay = term(declaration, at)
        affected = _members(declaration["affects"], parts.keys())
        need(len(affected) > 1, "REQUIREMENT", "a shared bound needs at least two affected terms", declaration["affects"])
        joint[name] = {**record, "affects": affected, "obligation": "joint_contribution_to_parent"}
        error_total += error
        delay_total += delay
    error_margin, time_margin = tolerance - error_total, deadline - delay_total
    violations = [name for name, margin in (("tolerance", error_margin), ("deadline", time_margin)) if margin < 0]
    return {"target": label(row["target"]), "components": components, "shared": joint,
            "error_total_si": format_rational(error_total), "delay_total_s": format_rational(delay_total),
            "remaining_error_si": format_rational(error_margin), "remaining_time_s": format_rational(time_margin),
            "status": "INFEASIBLE_DECLARED_ALLOCATION" if violations else "FEASIBLE_DECLARED_ALLOCATION",
            "violations": violations,
            "aggregation": "sum_of_certified_local_and_joint_contributions", "at": export(node.span)}


def compile_requirements(node, question, claims):
    spec = fields(node, {"decision", "ultimate", "groups", "necessary", "limits", "allocations"}, {"goals"})
    decision = label(spec["decision"])
    chosen = next((row for row in question["members"] if row["role"] == "decision" and row["name"] == decision), None)
    need(chosen is not None, "REQUIREMENT", "select a declared decision in the study question", spec["decision"])
    ultimate, groups, necessary, order = _decomposition(spec, claims.keys())

    limits = _roster(spec["limits"], {"target", "unit", "tolerance", "margin", "deadline"}, "target")
    targets = {name for name, group in groups.items() if group["operator"] == "all"}
    need(limits.keys() <= targets, "REQUIREMENT", "budget limits bind explicit all-rules", spec["limits"])
    parsed = {name: _limit(row) for name, (row, _) in limits.items()}
    choices = _roster(spec["allocations"], {"id", "target", "terms", "shared"}, "id")
    need(len(choices) <= _MAX_CHOICES, "REQUIREMENT", "too many alternative allocations", spec["allocations"])
    allocations = {}
    for name, (row, item) in choices.items():
        target = label(row["target"])
        need(target in parsed, "REQUIREMENT", "every allocation needs an independently declared target limit", row["target"])
        allocations[name] = _allocation(row, item, parsed[target], groups[target])
    need({allocation["target"] for allocation in allocations.values()} == limits.keys(), "REQUIREMENT",
         "each budgeted target needs a declared allocation", spec["limits"])
    public_limits = {
        name: {"unit": chart, "tolerance_si": format_rational(tolerance), "reserve_si": format_rational(reserve),
               "deadline_s": format_rational(deadline), "at": export(limits[name][1].span)}
        for name, (chart, tolerance, reserve, deadline) in parsed.items()
    }
    contract = {"question": question["question_identity"], "decision": decision, "decision_at": chosen["span"],
            "ultimate": ultimate, "groups": groups,
            "prerequisites": {name: [{"node": dep, "implication": "parent_implies_prerequisite", "at": at}
                                     for dep, at in parents.items()] for name, parents in necessary.items()},
            "order": order, "claims": claims, "limits": public_limits, "allocations": allocations,
            "contract": digest({"question": question["question_identity"], "decision": decision,
                                "claims": {name: row["identity"] for name, row in claims.items()},
                                "requirements": semantic_tree(node)}),
            "status": "OPEN_ADOPTION"}
    if "goals" in spec:
        from .scientific_goals import lower_goal_budgets

        contract["goals"] = lower_goal_budgets(spec["goals"], contract)
    return contract


def assess_requirements(contract, verdicts):
    """Compose externally assessed leaf verdicts under this declared logic."""
    if verdicts.keys() != contract["claims"].keys() or any(value not in _STATUSES for value in verdicts.values()):
        raise ValueError("Supply one explicit verdict for every declared claim")
    verdicts = dict(verdicts)
    for blocked in contract.get("method_gate", {}).get("blocked", ()):
        verdicts[blocked] = "BLOCKED"
    for name in contract["order"]:
        group = contract["groups"].get(name)
        candidate = (verdicts[name] if group is None else
                     _combine(group["operator"], {verdicts[child] for child in group["members"]}))
        gates = {verdicts[row["node"]] for row in contract["prerequisites"][name]}
        verdicts[name] = _combine("all", {candidate, *gates})
    return {"ultimate": contract["ultimate"], "verdict": verdicts[contract["ultimate"]],
            "conditional_verdicts": verdicts, "adoption": contract["status"]}
