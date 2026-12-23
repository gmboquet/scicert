"""Trace scientific edit dependencies without borrowing execution or access rights."""
from __future__ import annotations

from collections import defaultdict, deque

from .ast import LanguageError, export
from .compiler import digest

FORMAT = "scicert-evidence-impact/1"
MAX_UNITS = 32768
MAX_EDGES = 200000


def _unit(kind, meaning, parents, *, roles=(), slots=(), **additional):
    return {"kind": kind, "meaning": digest(export(meaning)), "requires": sorted(set(parents)),
            "roles": sorted(set(roles)), "slots": sorted(set(slots)), **additional}


def _investigation(review, graph, units, custody):
    prefix = review.root.name + "@" + review.root.version + "."
    group = prefix + graph["name"]
    owner = group + "#"
    for row in graph["nodes"]:
        addr = owner + row["name"]
        unit = units[addr]
        keys = [r["slot"] for r in row["reads"]]
        fields = {key: digest(export(value)) for key, value in row["fields"].items()}
        unit.update(kind=row["operation"], fields=fields,
                    roles=row["roles"], effects=row["effects"], slots=sorted(set(keys)),
                    typed=row["identity"], obligations=row["requires"],
                    component=row.get("component", {}).get("definition"),
                    permissions=digest(row["reads"]),
                    comparison=row.get("comparison"), procedure=row.get("procedure"),
                    originals={key: custody[key] for key in keys if key in custody})
    # Selection is downstream of the proposed allowance. It cannot point
    # back into the physical solve without introducing a false causal cycle.
    selections = {}
    for s in graph.get("method_selections", ()):
        key = group + "#@grid." + s["solve"]
        links = {owner + s["solve"]}
        for target in s.get("targets", ()):
            links.update(owner + target[k] for k in ("answer", "observable", "allocation"))
        if failure := s.get("diagnostic"):
            links.add(owner + failure["node"])
        units[key] = _unit("grid", s["solve"], links, typed=s["identity"], effects=["solver"])
        selections[s["identity"]] = key
    for b in graph.get("error_budgets", ()):
        links = {owner + b["name"]}
        links.update(selections[m["selection"]] for m in b["methods"].values())
        units[group + "#@enclosure." + b["name"]] = _unit(
            "enclosure", b["name"], links, typed=b["identity"])
    for key in sorted(k for k in units if k.startswith(group + "#@")):
        units[group]["requires"].append(key)


def _snapshot(review, values, custody):
    from .source_review import _review_graph
    from .edit_stages import stage_nodes

    meaning, parents = _review_graph(review)
    units = {}
    for key, value in meaning.items():
        node = review.nodes.get(key)
        kind = node.get("category", node.kind) if node else "question_member"
        units[key] = _unit(kind, value, parents.get(key, ()), signature=review.types.get(key),
                           input=digest(values[key]) if key in values else None)
    if graph := review.check.get("investigation"):
        _investigation(review, graph, units, custody)
    if graph := review.check.get("scientific_study"):
        prefix = review.root.name + "@" + review.root.version + "."
        for row in graph["nodes"]:
            address = prefix + row["name"]
            units[address].update(typed=row["identity"], roles=row.get("effective_roles", []),
                                  effects=row.get("effective_effects", []))
    for key, item in stage_nodes(review).items():
        if key in units:
            raise LanguageError("EDIT_STAGE", "Duplicate stage address")
        units[key] = _unit(item["kind"], item["meaning"], item["requires"],
                           roles=item["roles"], slots=item["slots"])
    if len(units) > MAX_UNITS or sum(len(item["requires"]) for item in units.values()) > MAX_EDGES:
        raise LanguageError("EDIT_GRAPH_LIMIT", "Split the study into smaller independent comparisons")
    return units


def _reasons(left, right):
    if left is None:
        return ["new definition"]
    if right is None:
        return ["removed definition"]
    changes = []
    labels = {"meaning": "authored definition", "component": "component contract",
              "requires": "dependency ports", "permissions": "read policy",
              "comparison": "adopted comparison", "procedure": "proposal policy",
              "signature": "checked type", "input": "input value", "effects": "permitted effects",
              "roles": "input roles", "slots": "input selection", "obligations": "evidence obligations"}
    for key in sorted(left.keys() | right.keys()):
        if left.get(key) == right.get(key):
            continue
        if key in ("fields", "originals"):
            old, new = left.get(key, {}), right.get(key, {})
            changes.extend(("field " if key == "fields" else "original ") + port
                           for port in sorted(old.keys() | new.keys()) if old.get(port) != new.get(port))
        elif key != "typed":
            changes.append(labels.get(key, key))
    return changes


def _walk(seeds, users, via):
    queue = deque(sorted(seeds))
    for key in queue:
        via[key] = None
    while queue:
        key = queue.popleft()
        for child in sorted(users[key]):
            if child not in via:
                via[child] = key
                queue.append(child)


def _classify(old, new, reasons):
    """Walk the union including removed edges. A witness link always shortens the path to an edit."""
    addresses = sorted(old.keys() | new.keys())
    local, users, implicit = {}, defaultdict(set), set()
    for key in addresses:
        local[key] = _reasons(old.get(key), new.get(key)) + list(reasons)
        if old.get(key, {}).get("typed") != new.get(key, {}).get("typed"):
            implicit.add(key)
        for nodes in (old, new):
            for dep in nodes.get(key, {}).get("requires", ()):
                users[dep].add(key)
    via = {}
    _walk((k for k in addresses if local[k]), users, via)
    # A compiled identity can include a premise that has no authored edge.
    missed = implicit - via.keys()
    for key in missed:
        local[key].append("implicit typed premise")
    _walk(missed, users, via)
    rows = []
    for key in addresses:
        a, b = old.get(key), new.get(key)
        action = ("ADDED" if not a else "REMOVED" if not b else
                  "INVALIDATE" if key in via else "REUSE_DEFINITION")
        node = b or a
        prior = a["requires"] if a else []
        current = b["requires"] if b else []
        affected = sorted((set(prior) | set(current)) & via.keys())
        reasons_here = local[key] or (["changed prerequisite"] if key in via else
                                     ["unchanged meaning, roles and prerequisites"])
        rows.append({"address": key, "kind": node["kind"], "action": action,
                     "before": digest(a) if a else None, "after": digest(b) if b else None,
                     "requires": current, "removed_dependencies": sorted(set(prior) - set(current)),
                     "changed_dependencies": affected, "via": via.get(key), "reasons": reasons_here,
                     "roles": node["roles"], "slots": node["slots"],
                     "prior_roles": a["roles"] if a else [],
                     "effects": node.get("effects", []), "obligations": node.get("obligations", []),
                     "receipt_reusable": False})
    return rows


def _basis(review, inventory):
    """Bind host-selected original versions and ancestry without consulting any live reader."""
    if inventory is None:
        return {}, None
    from .investigation_access import InvestigationInputs

    graph = review.check.get("investigation")
    if (type(inventory) is not InvestigationInputs or graph is None or
            graph["identity"] != inventory._graph or
            review.root.source_sha256 != inventory._source_graph["source_sha256"] or
            sorted(inventory._edit_modules) != sorted(m["source_sha256"] for m in review.lock["modules"])):
        raise LanguageError("EDIT_INVENTORY", "Select the custody inventory for this exact source closure")
    manifest = inventory.manifest()
    local = {}
    for key, selection in inventory._slots.items():
        private = selection["use"] in ("validate", "confirm")
        local[key] = digest({"original": manifest["originals"][key], "timing": manifest["clocks"][key],
                             "cutoff": manifest["assessment_cutoff" if private else "cutoff"],
                             "archive": manifest["archive"], "binding": selection,
                             "support": manifest.get("measurements", {}).get(key)})
    result = {}
    for key, lineage in inventory._availability.items():
        result[key] = digest({"inputs": {p: local[p] for p in sorted(lineage.slots)},
                              "admissibility": lineage.report()})
    return result, inventory.identity


def _checked_inputs(review, selected):
    from .compiler import canonical, decode_json

    if selected is None:
        return None, {}
    raw, supplied = selected
    if canonical(decode_json(raw)) != canonical(supplied):
        raise LanguageError("EDIT_INPUTS", "The named input values differ from the supplied originals")
    return review.input_selection(selected)


def _endpoint(review, inputs, inventory):
    slots, authorization = _basis(review, inventory)
    pin, values = _checked_inputs(review, inputs)
    definitions = _snapshot(review, values, slots)
    closure = {"source": review.root.source_sha256, "module_closure": digest(review.lock),
               "selected_lock": review.original_lock_sha256, "inputs": pin,
               "inventory": authorization, "typing": review.check["status"]}
    return definitions, {**closure, "identity": digest(closure)}


def compare(first, second, reasons, *, before_inputs=None, after_inputs=None,
            before_inventory=None, after_inventory=None):
    """Conservative source reuse. No application, proof or empirical result is imported."""
    if (before_inventory is None) != (after_inventory is None):
        raise LanguageError("EDIT_INVENTORY", "Supply both host inventories for an evidence comparison")
    old, left = _endpoint(first, before_inputs, before_inventory)
    new, right = _endpoint(second, after_inputs, after_inventory)
    nodes = _classify(old, new, reasons)
    reusable = sum(n["action"] == "REUSE_DEFINITION" for n in nodes)
    body = {"format": FORMAT, "before": left, "after": right, "nodes": nodes,
            "reusable_definitions": reusable, "review_units": len(nodes) - reusable,
            "input_scope": "host_metadata" if before_inventory is not None else "declared_and_supplied_inputs",
            "requires_readoption": left["identity"] != right["identity"],
            "receipt_reusable": False, "execution_authorized": False, "read_authorized": False,
            "spends_risk": False, "candidate_validity": False, "measured_improvement": False,
            "attempts_known": False, "costs": None, "history": None,
            "scope": "Retain definitions only. Recheck exact receipts, custody, support and permissions independently."}
    return {**body, "identity": digest(body)}


def explain_change(impact, address):
    """Follow a shortest recorded dependency witness, detecting malformed or cyclic reports."""
    if type(impact) is not dict or impact.get("format") != FORMAT or impact.get("identity") != digest(
            {key: value for key, value in impact.items() if key != "identity"}):
        raise LanguageError("EDIT_IMPACT", "Supply the unchanged source comparison")
    rows = {node["address"]: node for node in impact["nodes"]}
    path, seen = [], set()
    while address is not None:
        if type(address) is not str or address in seen or address not in rows:
            raise LanguageError("EDIT_ADDRESS", "Unknown source address or inconsistent dependency path")
        seen.add(address)
        row = rows[address]
        path.append({"address": address, "action": row["action"], "reasons": list(row["reasons"])})
        address = row["via"]
    return path


def reconstruct_impact(retained, before, after, **originals):
    """Rebuild even self-consistent submissions from the independently chosen originals."""
    from .compiler import canonical
    from .source_review import diff_sources

    fresh = diff_sources(before, after, preview=True, **originals)["evidence_impact"]
    if canonical(fresh) != canonical(retained):
        raise LanguageError("EDIT_IMPACT", "Changed conclusion, premise or source. Rebuild the review.")
    return fresh


def replay_edit_impact(history, *, expected):
    """Explicit host replay, distinct from preview. Charge and retain discarded attempts as well."""
    from .edit_history import replay
    from .compiler import decode_json
    from .source_review import diff_sources

    transition = replay(history, expected=expected)
    left, right = history.target, history.child
    if (right is None or transition["status"] not in ("ADOPTED", "REJECTED") or
            left.identity != transition["before"] or right.identity != transition["after"]):
        raise LanguageError("EDIT_ADOPTION", "A pinned selection or rejection must close the slate")
    comparison = diff_sources(left.source, right.source, before_dependencies=left.dependencies,
                              after_dependencies=right.dependencies, preview=True,
                              before_inputs=(left.memory, decode_json(left.memory)),
                              after_inputs=(right.memory, decode_json(right.memory)))
    impact = comparison["evidence_impact"]
    attempts = []
    cursor = history
    while cursor is not None:
        attempts.append({"identity": cursor.identity, "status": cursor.manifest["status"],
                         "selected": cursor.manifest["selected"], "attempts": cursor.manifest["attempts"]})
        cursor = cursor.previous
    impact.update(attempts_known=True, history=transition, costs=transition["costs"],
                  ordered_slates=list(reversed(attempts)), requires_readoption=True)
    impact.pop("identity")
    return {**impact, "identity": digest(impact)}
