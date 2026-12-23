"""Compile named requirements before inference and combine claim decisions afterward."""
from dataclasses import dataclass

from ..physical_source import _record
from .balance import require
from .experiment import fields, roster


@dataclass(frozen=True)
class Group:
    name: str
    line: int
    operator: str
    children: tuple[str, ...]


def read_study(request, keys, claims, names):
    """Read the full claim roster, plus an optional hierarchy rooted at one group."""
    explicit = any(m.get("name") == "requirements" for m in request["members"])
    props = fields(request, keys + (" requirements" if explicit else ""))
    roster(props["claims"], [claim["name"] for claim in claims])
    if not explicit:
        return props, ()

    spec = fields(props["requirements"], "ultimate groups")
    root = spec["ultimate"]
    groups = _record(spec["groups"])
    require(1 <= len(groups) <= 32, "Declare 1–32 named requirement groups", spec["groups"])
    require(root.kind == "name" and root["name"] in groups,
            "Select one declared requirement group as the ultimate requirement", root)
    leaves = {claim["name"]: claim for claim in claims}
    edges = {}
    for name, node in groups.items():
        require(name not in names, f"Requirement group {name} conflicts with a declaration", node)
        rule = _record(node)
        require(len(rule) == 1 and rule.keys() <= {"all", "any"},
                f"Give {name} exactly one operator, all or any", node)
        operator, array = next(iter(rule.items()))
        require(array.kind == "array" and array["items"],
                f"Give {name} a nonempty list of requirements", array)
        children = {}
        for entry in array["items"]:
            require(entry.kind == "name", "Refer to a claim or group by name", entry)
            child = entry["name"]
            require(child in leaves or child in groups,
                    f"Unknown requirement {child} in {name}", entry)
            require(child not in children, f"Repeated requirement {child} in {name}", entry)
            children[child] = entry
        edges[name] = operator, children

    # A shared child is evaluated once. The visiting path distinguishes a cycle
    # from a second parent referring to an already resolved group.
    reached, ordered = set(), []

    def visit(ref, path):
        name = ref["name"]
        require(name not in path, "Requirement cycle " + " → ".join((*path, name)), ref)
        if name in reached:
            return
        if name in groups:
            operator, children = edges[name]
            for child in children.values():
                visit(child, (*path, name))
            ordered.append(Group(name, groups[name].span.line, operator, tuple(children)))
        reached.add(name)

    visit(root, ())
    for name, node in {**groups, **leaves}.items():
        require(name in reached, f"{name} is unreachable from {root['name']}", node)
    return props, tuple(ordered)


def _combine(operator, decisions):
    # Without an established alternative, any blocked prerequisite remains
    # visible. Refuting an alternative group requires refuting every branch.
    priority = (("REFUTED", "BLOCKED", "INCONCLUSIVE", "SUPPORTED") if operator == "all"
                else ("SUPPORTED", "BLOCKED", "INCONCLUSIVE", "REFUTED"))
    return next(status for status in priority if status in decisions)


def assess(claims, plan, *, converged=True):
    """Use complete leaf verdicts only. No fitted inputs or optimizer state enter the graph."""
    decisions = {key: claim["decision"] for key, claim in claims.items()}
    extras = {}
    if plan:
        groups = {}
        for group in plan:
            values = {decisions[child] for child in group.children}
            verdict = _combine(group.operator, values)
            decisions[group.name] = verdict
            groups[group.name] = dict(line=group.line, operator=group.operator,
                                      children=list(group.children), decision=verdict,
                                      deciding=[k for k in group.children if decisions[k] == verdict])
        ultimate = plan[-1].name
        status = decisions[ultimate]
        extras["requirements"] = dict(ultimate=ultimate, decision=status, groups=groups)
    else:
        status = _combine("all", set(decisions.values()))
    # A requested bound on the optimum is mandatory under every alternative.
    if not converged:
        status = _combine("all", {status, "INCONCLUSIVE"})
    return status, extras
