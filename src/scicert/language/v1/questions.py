"""Symbolic investigation contracts. No observation, proof or search runs here."""
from __future__ import annotations

from collections.abc import Mapping

from .ast import LanguageError, Node, export
from .checker import BUILTINS, RESERVED_TYPES, Checker, Symbol
from .types import BOOL, INTEGER, NUMERIC, join

FORMAT = "scicert-question/1"
OBJECTIVES = {"minimize", "maximize"}
TARGETS = {
    "evidence": {"decision", "constraint", "assume", "alternative", *OBJECTIVES},
    "distinguish": {"decision"},
    "revision": {"evidence", "distinguish"},
    "progress": {"decision", "distinguish", "evidence", *OBJECTIVES},
}


def semantic_tree(value):
    """Preserve exact syntax, excluding diagnostic positions from comparison."""
    if isinstance(value, Node):
        return {"kind": value.kind, "fields": semantic_tree(value.fields)}
    if isinstance(value, Mapping):
        return {key: semantic_tree(item) for key, item in value.items()}
    if isinstance(value, tuple):
        return [semantic_tree(item) for item in value]
    return value


def _limit(node):
    # Literal limits make admissibility independent of a solver or future input.
    if node.kind != "number" or not node["text"].isdigit() or int(node["text"]) >= 2**63:
        raise LanguageError("QUESTION_BUDGET", "expected a nonnegative 63-bit integer literal", node.span)
    return int(node["text"])


def question_blocks(resolution, *, scientific_study=False):
    """Only the root may introduce questions. Imported helpers stay pure."""
    blocks = tuple(n for n in resolution.module.declarations if n.kind == "scientific")
    questions = tuple(n for n in blocks if n["category"] == "question")
    studies = tuple(n for n in blocks if n["category"] == "investigation")
    components = tuple(n for n in blocks if n["category"] == "component")
    if components and (scientific_study or (not studies and len(blocks) != len(components))):
        raise LanguageError("COMPONENT_SCOPE", "Use a component library or one investigation root", components[0].span)
    if len(studies) > 1:
        from .scientific_components import related

        origins = {r["linked_name"]: r["source_sha256"] for r in resolution.lock["symbols"]}
        first, second = studies[:2]
        error = LanguageError("INVESTIGATION_FORM", "Select one investigation root", second.span)
        error.source_sha256 = origins[second["name"]]
        raise related(error, first, origins[first["name"]])
    if studies and components:
        from .scientific_components import related

        origins = {r["linked_name"]: r["source_sha256"] for r in resolution.lock["symbols"]}
        for node in (*questions, *studies):
            if origins[node["name"]] != resolution.root.source_sha256:
                error = LanguageError("QUESTION_SCOPE", "Keep the decision and investigation in the caller", node.span)
                error.source_sha256 = origins[node["name"]]
                caller = next((n for n in resolution.root.declarations if n.kind == "scientific"), None)
                if caller is None:
                    raise error
                raise related(error, caller, resolution.root.source_sha256)
    if studies and not questions:
        raise LanguageError("INVESTIGATION_FORM", "bind one investigation to a root question", studies[-1].span)
    if not questions:
        return ()
    for node, origin in zip(resolution.module.declarations, resolution.lock["symbols"], strict=True):
        if origin["source_sha256"] != resolution.root.source_sha256:
            if (node.kind in {"foreign", "input"} or
                    (node.kind == "function" and node["effects"] != ("pure",))):
                error = LanguageError("QUESTION_IMPORT", "import source-defined pure helpers only", node.span)
                error.source_sha256 = origin["source_sha256"]
                raise error
    roots = {n["name"] for n in resolution.root.declarations if n.kind == "scientific"}
    for node in blocks:
        if node["category"] == "component" and studies:
            continue
        if scientific_study and node["category"] == "investigation":
            raise LanguageError("INVESTIGATION_FORM", "select a single scientific root profile", node.span)
        if node["name"] not in roots or (not scientific_study and node["category"] not in {"question", "investigation"}):
            raise LanguageError("QUESTION_SCOPE", "use root questions with pure helper modules only", node.span)
    return questions


def _source_map(member):
    result = {"name": export(member["binding"].span)}
    for key in ("target", "value", "type"):
        if key in member.fields:
            result[key] = export(member[key].span)
    for key in ("given", "pair"):
        if key in member.fields:
            result[key] = [export(node.span) for node in member[key]]
    return result


def _lower(block, checker, context, reserved):
    members = block["members"]
    names = set()
    for member in members:
        name = member["binding"]["name"]
        if (name in names or name in checker.declarations or name in BUILTINS
                or name in RESERVED_TYPES or name in reserved):
            raise LanguageError("QUESTION_NAME", f"ambiguous question name {name}", member["binding"].span)
        names.add(name)

    env, roles, budgets = {}, {}, {}
    rows, children = [], []

    def reference(ref, allowed):
        name = ref["name"]
        if name not in roles:
            raise LanguageError("QUESTION_REFERENCE", f"declare {name} before this reference", ref.span)
        if roles[name] not in allowed:
            expected = ", ".join(sorted(allowed))
            raise LanguageError("QUESTION_REFERENCE_KIND",
                                f"{name} is {roles[name]}, expected one of {expected}", ref.span)
        return name

    for member in members:
        name, role = member["binding"]["name"], member["role"]
        row = {"role": role, "name": name, "span": export(member.span),
               "source_map": _source_map(member)}
        if role in TARGETS:
            row["target"] = reference(member["target"], TARGETS[role])
            if member.get("implicit_target"):
                row["target_origin"] = "unique_decision"
        if role == "unknown":
            typ = checker.resolve_type(member["type"])
            checker.validate_type(typ, member["type"])
        elif role == "budget":
            budgets[name] = _limit(member["value"])
            typ = INTEGER
            row["limit"] = budgets[name]
        elif role == "distinguish":
            left, right = (reference(ref, {"alternative"}) for ref in member["pair"])
            if left == right:
                raise LanguageError("QUESTION_PAIR", "choose two distinct alternatives", member["pair"][1].span)
            join(env[left].type, env[right].type, member.span)
            row["pair"] = [left, right]
            typ = BOOL
            children.append({
                "name": name, "parent": row["target"], "kind": "compare_predictions",
                "left": left, "right": right, "operator": "!=",
                "status": "OPEN",
            })
        else:
            expr = member["value"]
            local = checker.free_names(expr) & names
            if not local <= env.keys():
                bad = min(local - env.keys())
                raise LanguageError("QUESTION_VALUE", f"{bad} is unavailable as a value here", expr.span)
            typ = checker.expr(expr, env)
            row["expression"] = semantic_tree(expr)
            row["dependencies"] = sorted(local)
            if role in OBJECTIVES:
                if typ.name not in NUMERIC | {"Quantity", "AffinePoint"}:
                    raise LanguageError("QUESTION_OBJECTIVE", "expected an ordered numerical objective", expr.span)
            elif role == "alternative":
                if not checker.equatable(typ):
                    raise LanguageError("QUESTION_PREDICTION", "expected a comparable prediction", expr.span)
            else:
                checker.need(typ, BOOL, expr)
            if role == "evidence":
                premises = []
                for ref in member.get("given", ()):
                    premise = reference(ref, {"assume", "constraint"})
                    if premise in premises:
                        raise LanguageError("QUESTION_PREMISE", f"repeated premise {premise}", ref.span)
                    if premise == row["target"]:
                        raise LanguageError("QUESTION_PREMISE", "target cannot justify itself", ref.span)
                    premises.append(premise)
                row.update(route=member["route"], given=premises)
                # The rule proposes a necessary condition. Its connection to
                # the parent must be established before a refutation can lift.
                children.append({
                    "name": name, "parent": row["target"], "kind": "evidence_obligation",
                    "route": row["route"], "premises": premises, "status": "OPEN",
                    "parent_link": "UNPROVED",
                })
        row["type"] = typ.export()
        rows.append(row)
        roles[name] = role
        if role not in {"revision", "progress", "budget"}:
            env[name] = Symbol(typ)

    if "decision" not in roles.values():
        raise LanguageError("QUESTION_DECISION", "declare a decision predicate", block.span)
    identities, alternatives = context.identities(block, budgets)
    for child in children:
        if child["kind"] == "compare_predictions" and alternatives[child["left"]] == alternatives[child["right"]]:
            child["status"] = "NO_DECLARED_DISTINCTION"
        if child.get("route") == "observation" and budgets.get("observations", 0) == 0:
            child["status"] = "NO_OBSERVATION_BUDGET"

    return {
        "format": FORMAT, "name": block["name"], "span": export(block.span),
        **identities,
        "members": rows, "budgets": {"observations": 0, **budgets}, "subquestions": children,
        "budget_origins": {key: "explicit" if key in budgets else "default"
                           for key in {"observations": 0, **budgets}},
        "alternatives": list(alternatives), "alternatives_exhaustive": False,
        "status": "OPEN", "answer_established": False, "improvement_established": False,
    }


def lower_questions(blocks, checker: Checker, resolution):
    """Use the checked pure module's schemas, including linked helper definitions."""
    from .question_identity import Context

    if checker.foreign_bindings:
        raise LanguageError("QUESTION_FOREIGN", "question helpers must be source-defined", blocks[0].span)
    context = Context(resolution)
    reserved = {block["name"] for block in blocks}
    reserved.update(node["name"] for node in resolution.module.declarations if node.get("category") in {"investigation", "component"})
    return [_lower(block, checker, context, reserved) for block in blocks]
