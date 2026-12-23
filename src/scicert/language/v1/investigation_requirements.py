"""Derive implication directions from the stated task and propagate conditional error budgets."""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

from .ast import export
from .compiler import digest
from .investigation_forms import insist
from .question_identity import _normalize
from .types import NUMERIC, compatible


def _minimal(paths, node):
    """Absorption is valid even for dependent predicates. Never assume independence."""
    kept = []
    for path in sorted(set(paths), key=lambda row: (len(row), sorted(row))):
        if not any(prior <= path for prior in kept):
            kept.append(path)
        insist(len(kept) <= 128 and len(path) <= 256, "LIMIT",
               "split the decision into smaller named requirements", node)
    return tuple(kept)


def _join(left, right, node):
    insist(len(left) * len(right) <= 4096, "LIMIT", "too many alternative combinations", node)
    return _minimal((a | b for a in left for b in right), node)


def _amount(node):
    if node.kind == "unary" and node["op"] == "-":
        return -_amount(node["operand"])
    insist(node.kind in {"quantity", "number"}, "REQUIREMENT", "use an exact literal amount", node)
    value = Fraction(node["text"])
    insist(max(value.numerator.bit_length(), value.denominator.bit_length()) <= 4096,
           "LIMIT", "allocation magnitude exceeds its exact arithmetic bound", node)
    return value


def _same(a, b):
    return a == b or (a.name in NUMERIC and b.name in NUMERIC)


@dataclass(frozen=True)
class _Affine:
    center: Fraction
    terms: dict[str, Fraction]

    def add(self, other, sign):
        terms = dict(self.terms)
        for key, value in other.terms.items():
            terms[key] = terms.get(key, 0) + sign * value
        return _Affine(self.center + sign * other.center, {k: v for k, v in terms.items() if v})

    def bounds(self):
        radius = sum(map(abs, self.terms.values()), Fraction(0))
        return self.center - radius, self.center + radius


def _affine(node, assigned):
    if node.kind in {"number", "quantity"}:
        return _Affine(_amount(node), {})
    if node.kind == "name":
        return assigned.get(node["name"])
    if node.kind == "unary" and node["op"] == "-":
        term = _affine(node["operand"], assigned)
        return None if term is None else _Affine(Fraction(0), {}).add(term, -1)
    if node.kind == "binary" and node["op"] in {"+", "-"}:
        left, right = (_affine(node[key], assigned) for key in ("left", "right"))
        if left is not None and right is not None:
            return left.add(right, 1 if node["op"] == "+" else -1)
    return None


def _status(values, *, all_required):
    decisive, fallback = ("IMPOSSIBLE", "COVERED") if all_required else ("COVERED", "IMPOSSIBLE")
    if decisive in values:
        return decisive
    return "OPEN" if "OPEN" in values else fallback


class Requirements:
    def __init__(self, graph, original):
        self.g = graph
        self.source = {m["binding"]["name"]: m for m in original["members"]}
        self.atoms, self.by_decision, self.plans, self.parts = {}, {}, {}, {}
        self.work = 0

    def lower(self, name, fields, types):
        op = self.g.ops[name]
        if op == "requirement":
            return self._goal(name, fields)
        if op == "allowance":
            return self._part(name, fields, types), {}
        if op == "allocation":
            return self._allocation(name, fields, types), {}
        if op in {"hazard", "ultimate"}:
            from .investigation_goals import compile_budget
            return compile_budget(self.g, name, fields)
        return None, {}

    def _paths(self, node, owner, path="", depth=0):
        self.work += 1
        insist(depth < 100 and self.work <= 50_000, "LIMIT", "requirement expansion is too large", node)
        if node.kind == "name" and node["name"] in self.source:
            name = node["name"]
            if self.source[name]["role"] in {"decision", "constraint", "assume"}:
                if name not in self.by_decision:
                    self.by_decision[name] = self._paths(self.source[name]["value"], name, depth=depth + 1)
                return self.by_decision[name]
        if node.kind == "binary" and node["op"] in {"and", "or"}:
            left = self._paths(node["left"], owner, path + "L", depth + 1)
            right = self._paths(node["right"], owner, path + "R", depth + 1)
            return _join(left, right, node) if node["op"] == "and" else _minimal((*left, *right), node)
        key = owner + ("." + path if path else "")
        self.atoms[key] = node
        return (frozenset({key}),)

    def _goal(self, name, fields):
        decision = fields["decision"]
        node = self.source[decision]["value"]
        paths = self._paths(node, decision)
        for owner, item in self.source.items():
            if item["role"] in {"constraint", "assume"}:
                paths = _join(paths, self._paths(item["value"], owner), item)
        children = fields.get("requires", ())
        for child in children:
            paths = _join(paths, self.plans[child], node)
        self.plans[name] = paths
        necessary = sorted(frozenset.intersection(*paths))
        leaves = sorted(frozenset.union(*paths))
        self.work += sum(map(len, paths))
        insist(self.work <= 50_000, "LIMIT", "requirement paths exceed the graph budget", node)
        by_target = {self.g.rows[k]["fields"]["target"]: k for k in self.g.bindings[name]}
        conditions, positions = {}, {}
        for key in leaves:
            atom = self.atoms[key]
            targets = sorted(self.g.checker.free_names(atom) & by_target.keys())
            limit = None
            if atom.kind == "binary" and atom["op"] in {"<", "<=", ">", ">="}:
                limit = {"operator": atom["op"], "left": _normalize(atom["left"]),
                         "right": _normalize(atom["right"])}
            conditions[key] = {
                "predicate": _normalize(atom), "limit": limit, "assignments": [by_target[k] for k in targets],
                "necessary": key in necessary, "sufficient_alone": frozenset({key}) in paths,
            }
            positions[key] = export(atom.span)
        contract = {"comparison": self.g.question["comparison_identity"], "decision": decision,
                    "lead": fields.get("lead"),
                    "prerequisites": [self.g.rows[k]["requirements"]["target"] for k in children]}
        return {"target": digest(contract), "contract": contract, "conditions": conditions,
                "parent_implies": necessary, "each_implies_parent": [sorted(p) for p in paths],
                "interpretation": "sufficient_conjunctions", "established": False}, positions

    def _part(self, name, fields, types):
        args = self.g.args[name]
        binding = fields["binding"]
        target = self.g.rows[binding]["fields"]["target"]
        typ = self.g.unknowns[target]
        for key, actual in types.items():
            insist(compatible(actual, typ), "UNIT", f"{key} must be in the units of {target}", args[key])
        center, tolerance = _amount(args["center"]), _amount(args["tolerance"])
        insist(tolerance >= 0, "REQUIREMENT", "negative component tolerance", args["tolerance"])
        insist(("shared" in fields) == ("sensitivity" in fields), "REQUIREMENT",
               "pair the shared uncertainty name with its signed sensitivity", self.g.members[name])
        terms = {"local:" + binding: tolerance}
        if "shared" in fields:
            terms["shared:" + fields["shared"]] = _amount(args["sensitivity"])
        self.parts[name] = _Affine(center, terms)
        return {"unknown": target, "assignment": self.g.rows[binding]["identity"],
                "units": typ.export(), "center": str(center),
                "errors": {k: str(v) for k, v in terms.items()}, "established": False}

    def _margin(self, atom, assigned, reserve, reserve_type, site):
        if atom.kind != "binary" or atom["op"] not in {"<", "<=", ">", ">="}:
            return {"status": "OPEN", "missing": "ordered_affine_bound"}
        left, right = (_affine(atom[k], assigned) for k in ("left", "right"))
        if left is None or right is None:
            return {"status": "OPEN", "missing": "component_enclosure_or_affine_rule"}
        typ = self.g.checker.expression_types[id(atom["left"])]
        insist(reserve_type is None or _same(typ, reserve_type), "UNIT",
               "the reserve and all allocated inequalities must use common units", site)
        positive = atom["op"] in {">", ">="}
        gap = left.add(right, -1) if positive else right.add(left, -1)
        lower, upper = gap.bounds()
        # Use a separate unit perturbation per assignment. The slope remains
        # visible when the proposed tolerance is zero or terms cancel.
        basis = {key: _Affine(Fraction(0), {key: Fraction(1)}) for key in assigned}
        a, b = (_affine(atom[k], basis) for k in ("left", "right"))
        slopes = (a.add(b, -1) if positive else b.add(a, -1)).terms
        budgets = {}
        for target, slope in sorted(slopes.items()):
            local = "local:" + self.g.answers[target]
            tolerance = assigned[target].terms[local]
            maximum = tolerance + (lower - reserve) / abs(slope)
            budgets[target] = {"slope": str(slope), "allocated": str(tolerance),
                               "maximum": str(maximum), "exclusive": atom["op"] in {"<", ">"}}
        strict = atom["op"] in {"<", ">"}
        if lower > reserve or (not strict and lower == reserve):
            status = "COVERED"
        elif upper < reserve or (strict and upper == reserve):
            status = "IMPOSSIBLE"
        else:
            status = "OPEN"
        return {"status": status, "units": typ.export(), "strict": strict,
                "margin": [str(lower), str(upper)], "required_margin": str(reserve),
                "component_limits": budgets,
                "sensitivity": {k: str(v) for k, v in sorted(gap.terms.items())}}

    def _allocation(self, name, fields, types):
        args, goal = self.g.args[name], fields["goal"]
        site = args.get("reserve", args["components"])
        reserve = _amount(site) if "reserve" in args else Fraction(0)
        insist(reserve >= 0, "REQUIREMENT", "reserve must be nonnegative", site)
        assigned = {}
        for part in fields["components"]:
            binding = self.g.rows[part]["fields"]["binding"]
            target = self.g.rows[binding]["fields"]["target"]
            insist(binding in self.g.bindings[goal] and target not in assigned, "REQUIREMENT",
                   f"{target} must identify a distinct assignment of {goal}", args["components"])
            assigned[target] = self.parts[part]
        paths = self.plans[goal]
        plan = self.g.rows[goal]["requirements"]
        conditions = {k: self._margin(self.atoms[k], assigned, reserve, types.get("reserve"), site)
                      for k in plan["conditions"]}
        alternatives = []
        for path in paths:
            statuses = {conditions[k]["status"] for k in path}
            alternatives.append({"requires": sorted(path), "status": _status(statuses, all_required=True)})
        return {"goal": goal, "target": plan["target"], "conditions": conditions,
                "alternatives": alternatives, "conditional": True, "established": False,
                "status": _status({p["status"] for p in alternatives}, all_required=False)}


def compare_requirements(before, after, name, *, before_dependencies=(), after_dependencies=()):
    """Reconstruct both targets from their original programs before classifying an edit."""
    from .ast import LanguageError
    from .scheduler import schedule_investigation

    def select(source, dependencies):
        graph = schedule_investigation(source, dependencies=dependencies)["graph"]
        nodes = {n["name"]: n for n in graph["nodes"]}
        node = nodes.get(name)
        if node is None or node["sort"] != "Goal":
            raise LanguageError("INVESTIGATION_REQUIREMENT", f"missing requirement {name}")
        return node, nodes

    old, prior = select(before, before_dependencies)
    new, current = select(after, after_dependencies)
    a, b = old["requirements"], new["requirements"]
    changes = []
    for key in sorted(a["conditions"].keys() | b["conditions"].keys()):
        def side(row, nodes):
            condition = row["requirements"]["conditions"].get(key)
            if condition is None:
                return None, None
            # Comparison identity also changes on an unrelated threshold edit.
            # Compare the actual value lineage separately to localize the cause.
            inputs = {k: digest({f: nodes[k][f] for f in ("fields", "type", "helpers", "dependencies")})
                      for k in condition["assignments"]}
            return {**condition, "bindings": inputs}, row["source_map"]["conditions"][key]
        left, start = side(old, prior)
        right, end = side(new, current)
        if left != right:
            changes.append({"condition": key, "before": left, "after": right,
                            "before_span": start, "after_span": end})
    changed = a["target"] != b["target"]
    return {"before": a["target"], "after": b["target"], "task_changed": changed,
            "requires_adoption": changed or old["identity"] != new["identity"],
            "changes": changes, "improvement_established": False}
