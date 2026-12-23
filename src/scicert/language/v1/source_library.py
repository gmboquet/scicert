"""Discover checked, versioned source components without running their examples."""
from __future__ import annotations

from dataclasses import replace
from itertools import tee

from .ast import LanguageError, export
from .checker import Checker
from .formatter import annotation
from .library_sources import (
    COMPARISON_PIN, SCORES_PIN, STANDARD_COMPARISON, STANDARD_SCORES, STANDARD_SOURCES,
    STANDARD_SUPPORT, SUPPORT_PIN, resolve_packaged as study_dependencies, standard_selections,
)
from .modules import digest, resolve, source_digest, validate_resolution
from .parser import parse
from .questions import lower_questions, question_blocks
from .source_review import _label, _nominal_references, _references


def _error(code, message, node, symbol):
    error = LanguageError(code, message, node.span)
    error.source_sha256 = symbol["source_sha256"]
    raise error


def _shape(signature):
    # Named arguments are not part of the positional calling convention.
    return signature.args[:3] if signature.name == "Function" else None


def _closure(starts, edges):
    seen, queue = set(), list(starts)
    while queue:
        symbol = queue.pop()
        if symbol not in seen:
            seen.add(symbol)
            queue.extend(edges.get(symbol, ()))
    return seen


def _inquiry_sites(blocks, block, graph, names, edges, resolution, consumers):
    """Index author sites separately so the checked question and graph identities stay intact."""
    source, pin = resolution.root.source, resolution.root.source_sha256
    questions, operations, calls = {}, {}, {}
    dependencies = dict(edges)
    revision_sites = {}

    def site(member, owner, role, direct):
        name = member["binding"]["name"]
        address = names[owner["name"]] + "#" + name
        span = member.span
        dependencies[address] = direct
        return {"address": address, "member": name, "role": role, "source_sha256": pin,
                "span": export(span), "source": source[span.start:span.end].decode(),
                "depends_on": sorted(direct), "used_by": []}

    for question in blocks:
        local = {m["binding"]["name"]: names[question["name"]] + "#" + m["binding"]["name"]
                 for m in question["members"]}
        for member in question["members"]:
            refs = Checker.free_names(member.get("value"))
            refs.update(r["name"] for field in ("given", "pair") for r in member.get(field, ()))
            if "target" in member.fields:
                refs.add(member["target"]["name"])
            direct = {local[n] for n in refs if n in local}
            direct.update(names[n] for n in refs - local.keys() if n in names)
            direct.update(names[n] for n in _nominal_references(member) if n in names)
            item = site(member, question, member["role"], direct)
            item["question"] = question["name"]
            questions[item["address"]] = item

    if graph is not None:
        from .investigation_forms import EXPRESSIONS, FORMS
        from .source_review import _investigation_edges

        # The same edges drive edit impact. Canonical helper identities include
        # transitive functions, so use the linked expressions for direct calls.
        graph_edges = _investigation_edges(graph, names, resolution)
        g = names[graph["name"]] + "#"
        members = {m["binding"]["name"]: m for m in block["members"]}
        local = frozenset(members)
        for row in graph["nodes"]:
            member = members[row["name"]]
            address = g + row["name"]
            item = site(member, block, row["operation"], graph_edges[address])
            if component := row.get("component"):
                # Authored port names need not match the fields of the expanded
                # scientific form. Keep the original call and its checked binding.
                key = f"{component['module']}@{component['version']}.{component['name']}"
                calls[address] = {key}
                item.update(component=component, component_address=key)
            else:
                fields = FORMS[row["operation"]].fields
                calls[address] = {
                    names[n] for arg in member["value"]["arguments"]
                    if fields[arg["name"]].lstrip("?") in EXPRESSIONS
                    for n in Checker.free_names(arg["value"], local) if n in names
                }
            item.update(investigation=graph["name"], compiled_identity=row["identity"])
            operations[item["address"]] = item
            if row["operation"] == "revise":
                revision_sites.setdefault(g + row["fields"]["site"], []).append(item["address"])

    sites = {**questions, **operations}
    for address, item in sites.items():
        for dependency in item["depends_on"]:
            if dependency in sites:
                sites[dependency]["used_by"].append(address)
        if address in revision_sites:
            item["revisions"] = sorted(revision_sites[address])
        use = {k: item[k] for k in ("member", "role", "span", "source_sha256", "address")}
        if "question" in item:
            use["question"] = item["question"]
        else:
            use.update(investigation=item["investigation"], compiled_identity=item["compiled_identity"])
        parents = dependencies[address]
        for ref in _closure(parents, dependencies) & edges.keys():
            consumers.setdefault(ref, []).append({**use, "direct": ref in calls.get(address, parents)})
    return questions, operations


def _component_users(definitions, names, edges, consumers):
    """Record pure helper use at definition sites even without a calling study."""
    for key, definition in definitions.items():
        edges[key] = {names[n] for n in _nominal_references(definition.node) if n in names}
        for role in ("operation", "applies"):
            node = definition.body[role]
            # The outer operation identifies a scientific form, not a function.
            value = node["arguments"] if role == "operation" else node
            direct = {names[n] for n in Checker.free_names(value, definition.ports) if n in names}
            edges[key].update(direct)
            for ref in _closure(direct, edges):
                consumers.setdefault(ref, []).append({
                    "scientific_node": key, "member": role, "role": "component",
                    "span": export(node.span), "source_sha256": definition.report["source_sha256"],
                    "compiled_identity": definition.report["identity"], "direct": ref in direct,
                })


def catalogue(source, *, dependencies=(), expected_lock=None):
    """Use ordinary module linking, checking, question obligations and semantic identities.

    Companions describe obligations. They have no privileged role in checking
    a candidate. A local replacement is the actual function used by the root.
    """
    from .studies.study_libraries import inspection

    dependencies, staged = inspection(source, dependencies)
    if isinstance(dependencies, (bytes, str)):
        raise TypeError("dependencies must be an iterable of module bytes")
    # Let the linker's count and byte limits bound consumption of one-shot
    # providers. Reuse exactly the originals it accepted for source excerpts.
    checked_sources, originals = tee(dependencies)
    resolution = resolve(source, checked_sources)
    dependencies = tuple(originals)
    if expected_lock is not None:
        validate_resolution(resolution, expected_lock)
    lock = resolution.lock
    origins = {_label(s): s for s in lock["symbols"]}
    names = {row["linked_name"]: key for key, row in origins.items()}
    nodes = {names[node["name"]]: node for node in resolution.module.declarations}
    from .scientific_study_graph import selected_study

    if not any(n.kind == "scientific" for n in resolution.root.declarations):
        for key, node in nodes.items():
            if node.get("category") == "component":
                _error("SCIENTIFIC_DEPENDENCY_UNSUPPORTED",
                       "use a scientific root to select these scientific declarations", node, origins[key])
    study = selected_study(resolution.module)
    blocks = question_blocks(resolution, scientific_study=study is not None)
    investigation = next((n for n in nodes.values() if n.get("category") == "investigation"), None)
    scientific = None
    for symbol, node in nodes.items():
        if (node.kind == "foreign" or
                (study is None and staged is None and node.kind == "scientific"
                 and node.get("category") != "component" and node not in blocks and node is not investigation)):
            _error("LIBRARY_AUTHORITY", "use source-defined helpers in a root inquiry or scientific study", node, origins[symbol])
    if study is not None:
        from .compiler import compile_source

        scientific = compile_source(source, dependencies=dependencies, expected_lock=expected_lock)["scientific"]
    ordinary = tuple(node for node in nodes.values() if node.kind != "scientific")
    checker = Checker(replace(resolution.module, declarations=ordinary))
    checked = checker.run()
    questions = lower_questions(blocks, checker, resolution) if blocks else []
    definitions = {names[k]: item for k, item in checker.components(resolution).items()}
    graph = checker.investigation(resolution, questions) if investigation is not None else None
    edges = {key: _references(node, names) for key, node in nodes.items()}
    sources = {source_digest(b): b for b in (source, *dependencies)}
    original = {}
    for pin, raw in sources.items():
        original[pin] = {d["name"]: d for d in parse(raw).declarations if d.kind != "import"}

    def describe(key):
        symbol, node = origins[key], nodes[key]
        pin = symbol["source_sha256"]
        return {"name": key, "source_sha256": pin, "span": export(node.span),
                "source": sources[pin][node.span.start:node.span.end].decode(),
                "depends_on": sorted(edges[key])}

    def signature(key):
        return checked.binding_types[nodes[key]["name"]]

    consumers = {}
    _component_users(definitions, names, edges, consumers)
    question_sites, graph_sites = _inquiry_sites(
        blocks, investigation, graph, names, edges, resolution, consumers)

    if scientific is not None:
        study_nodes = {(row["name"], row["category"]): row for row in scientific["nodes"]}
        by_id = {row["identity"]: names[row["name"]] for row in scientific["nodes"]}
        scientific_sites = {}
        for key, block in nodes.items():
            if block.kind != "scientific":
                continue
            row = study_nodes[origins[key]["original_name"], block["category"]]
            scientific_sites[key] = {
                **describe(key), "role": row["category"], "compiled_identity": row["identity"],
                "prerequisites": sorted(by_id[d["identity"]] for d in row["dependencies"]), "used_by": [],
            }
            if block in blocks:
                continue
            local = {member["name"] for member in block["members"] if member.kind == "model_variable"}
            for member in block["members"]:
                bound = local | {"target"} if block["category"] == "claim" and member["name"] == "predicate" else local
                references = {names[n] for n in Checker.free_names(member, bound) if n in names}
                for ref in _closure(references, edges):
                    consumers.setdefault(ref, []).append({
                        "scientific_node": row["name"], "compiled_identity": row["identity"],
                        "member": member["name"], "role": block["category"], "span": export(member.span),
                        "source_sha256": origins[key]["source_sha256"], "direct": ref in references,
                    })
        for key, site in scientific_sites.items():
            for dependency in site["prerequisites"]:
                scientific_sites[dependency]["used_by"].append(key)

    if staged is not None:
        prefix = resolution.root.name + "@" + resolution.root.version + "."
        for member, stage in staged["consumers"].items():
            key = prefix + member
            for ref in _closure([key], edges):
                consumers.setdefault(ref, []).append({
                    "scientific_node": staged["name"], "member": member, **stage,
                    "span": export(nodes[key].span), "direct": ref in edges[key],
                })

    items, companions = {}, set()
    for key, node in nodes.items():
        if node.kind != "function":
            continue
        symbol = origins[key]
        raw_node = original[symbol["source_sha256"]][symbol["original_name"]]
        item = {**describe(key), "parameters": [
            {"name": p["name"], "type": annotation(p["type"]), "span": export(p.span)}
            for p in raw_node["parameters"]], "result": annotation(raw_node["result"]),
            "generics": [p["name"] for p in raw_node["generics"]],
            "effects": list(node["effects"]), "uses": consumers.get(key, []),
            "contract": None, "replaces": None, "verifier_authority": False}
        if symbol["module"] in STANDARD_SOURCES:
            _, pin = STANDARD_SOURCES[symbol["module"]]
            if pin == item["source_sha256"]:
                item["applicability"] = applicability(symbol["module"], symbol["original_name"])
        required, promise, example = (key + s for s in ("_requires", "_ensures", "_example"))
        if any(k in nodes for k in (required, promise, example)):
            if not (all(k in nodes for k in (required, promise, example))
                    and nodes[required].kind == nodes[promise].kind == "function"
                    and nodes[example].kind == "let" and _shape(signature(key)) is not None):
                _error("LIBRARY_CONTRACT", "provide typed requires, ensures and example companions", node, symbol)
            args, result, effects = _shape(signature(key))
            for k, expected in ((required, args), (promise, (*args, result))):
                shape = _shape(signature(k))
                if shape is None or not (shape[0] == expected and shape[1].name == "Bool"
                                         and shape[2] == ("pure",)):
                    _error("LIBRARY_SIGNATURE", "contract must be a pure Boolean over the arguments"
                           " and, for ensures, the result", nodes[k], origins[k])
            if (signature(example).name != "Bool" or effects != ("pure",)
                    or not {key, required, promise} <= edges[example]):
                _error("LIBRARY_EXAMPLE", "show a pure Boolean example using both predicates and the component",
                       nodes[example], origins[example])
            item["contract"] = {"requires": describe(required), "ensures": describe(promise),
                                "example": describe(example), "status": "OPEN", "example_executed": False}
            companions.update((required, promise))
        items[key] = item

    for key, item in items.items():
        mark = key + "_replaces"
        if mark not in nodes:
            continue
        marker = nodes[mark]
        value = marker.get("value")
        old = value["value"] if value and value.kind == "string" else None
        if (marker.kind != "let" or old not in items or old in companions or key in companions
                or items[old]["source_sha256"] == item["source_sha256"]
                or item["source_sha256"] != resolution.root.source_sha256
                or items[old]["contract"] is None or item["contract"] is None
                or _shape(signature(key)) != _shape(signature(old)) or not item["uses"]):
            _error("LIBRARY_REPLACEMENT", "select an imported contracted function of the same type"
                   " and use its local replacement in source", marker, origins[mark])
        item["replaces"] = {"name": old, "status": "OPEN", "marker": describe(mark),
                            "obligations": ["prior domain covered", "prior postcondition follows",
                                            "recheck affected evidence"]}
    report = {"format": "scicert-source-library/1", "root": lock["root"],
              "modules": lock["modules"], "lock": digest(lock), "selected": expected_lock is not None,
              "components": [items[k] for k in sorted(items) if k not in companions],
              "questions": questions, "authority": "source_only"}
    if definitions:
        report["scientific_components"] = []
        for key, definition in definitions.items():
            uses = consumers.get(key, [])
            report["scientific_components"].append({
                **describe(key), **definition.report, "address": key, "uses": uses,
                "used_by": sorted(u["address"] for u in uses if u["direct"]),
            })
        report["authorized_reads"] = []
    if question_sites:
        report["question_sites"] = question_sites
    if graph is not None:
        report.update(investigation=graph, investigation_sites=graph_sites, authorized_reads=[])
    if staged is not None:
        report["evidence_study"] = staged
    if scientific is not None:
        report["scientific_sites"] = scientific_sites
        report["scientific_study"] = {**scientific, "identity": scientific["study"]}
        configurations = [
            {"model": row["name"], "port": parameter["port_name"], "admissible_si": parameter["admissible_si"],
             "selected_value_si": parameter["value_si"], "configuration": parameter["configuration"]}
            for row in scientific["nodes"] if row["category"] == "model"
            for parameter in row["model"].get("parameter_contracts", ()) if "configuration" in parameter
        ]
        if configurations:
            report["scientific_study"]["parameter_configurations"] = configurations
        variations = [{"model": row["name"], **row["model"]["variations"]}
                      for row in scientific["nodes"] if "variations" in row.get("model", {})]
        if variations:
            report["scientific_study"]["variations"] = variations
    return report


def describe_library(catalog):
    lines = ["Source library " + catalog["root"]["name"] + "@" + catalog["root"]["version"],
             "Lock " + catalog["lock"], "Examples are unexecuted. Scientific obligations stay open."]
    if "evidence_study" in catalog:
        from .studies.stage_inspection import describe_stages

        lines.extend(describe_stages(catalog["evidence_study"]))
    for question in catalog["questions"]:
        lines.append(f"\nQuestion {question['name']}  {question['status']}  {question['comparison_identity']}")
        for site in catalog.get("question_sites", {}).values():
            if site["question"] == question["name"]:
                lines.append(f"  {site['member']}  {site['role']}  line {site['span']['line']}  {site['source']}")
    if "investigation" in catalog:
        graph = catalog["investigation"]
        lines.append(f"\nInvestigation {graph['name']} for {graph['question']}  {graph['status']}  {graph['identity']}")
        lines.append("  Original " + graph["source_sha256"] + "  No reads authorized.")
        sites = {s["member"]: s for s in catalog["investigation_sites"].values()}
        for node in graph["nodes"]:
            site = sites[node["name"]]
            lines.append(f"  {node['name']}  {node['operation']}  line {site['span']['line']}  {site['source']}")
            if "component_address" in site:
                lines.append("    Component " + site["component_address"] + "  " + site["component"]["definition"])
            if site["used_by"]:
                lines.append("    Used by " + ", ".join(site["used_by"]))
            if site.get("revisions"):
                lines.append("    Proposed revisions " + ", ".join(site["revisions"]))
            for slot in node["reads"]:
                lines.append(f"    Requested slot {slot['slot']}  {slot['role']}  {slot['use']}")
            if node["contract_only"]:
                lines.append("    Contract only " + ", ".join(node["contract_only"]))
            if node.get("requirements", {}).get("status"):
                lines.append("    Requirements " + node["requirements"]["status"])
            if node["requires"]:
                lines.append("    Open obligations " + ", ".join(node["requires"]))
    if "scientific_sites" in catalog:
        study = catalog["scientific_study"]
        lines.append(f"\nScientific study {study['profile']}  {study['status']}  {study['identity']}")
        lines.append("  Source classification only. No execution authorized.")
        for row in catalog["scientific_sites"].values():
            lines.append(f"  {row['name']}  {row['role']}  line {row['span']['line']}")
            if row["used_by"]:
                lines.append("    Used by " + ", ".join(row["used_by"]))
    for item in catalog.get("scientific_components", ()):
        lines.append(f"\nScientific component {item['address']}  {item['status']}  {item['identity']}")
        lines.append("  Original " + item["source_sha256"] + " line " + str(item["span"]["line"]))
        lines.append("  No execution or evidence reads authorized.")
        lines.append(item["source"])
        if item["depends_on"]:
            lines.append("  Depends on " + ", ".join(item["depends_on"]))
        if item["used_by"]:
            lines.append("  Used by " + ", ".join(item["used_by"]))
    for item in catalog["components"]:
        params = ", ".join(p["name"] + ": " + p["type"] for p in item["parameters"])
        lines.append(f"\n{item['name']}({params}) -> {item['result']}  [{', '.join(item['effects'])}]")
        lines.append("  Original " + item["source_sha256"] + " line " + str(item["span"]["line"]))
        if "applicability" in item:
            lines.append("  " + item["applicability"])
        if item["contract"]:
            for key in ("requires", "ensures", "example"):
                lines.append("  " + item["contract"][key]["source"])
        if item["replaces"]:
            lines.append("  Local replacement for " + item["replaces"]["name"] + "  OPEN")
        for u in item["uses"]:
            owner = u.get("question") or u.get("investigation") or u["scientific_node"]
            via = "  via dependencies" if u.get("direct") is False else ""
            lines.append(f"  {owner}.{u['member']}  {u['role']}  line {u['span']['line']}{via}")
    for model in catalog.get("scientific_study", {}).get("variations", ()):
        for request in model["requests"]:
            name = f"{model['model']}.{request['subject']}"
            why = request.get("reason", request.get("enclosure", {}).get("status"))
            lines.append(f"\n{name}  {request['kind']}  {request['status']}  {why}")
            if request["numerical_request"] is not None:
                lines.append("  Numerical request " + request["numerical_request"]["identity"])
                lines.append("  Proof request " + request["proof_request"]["identity"])
    for binding in catalog.get("scientific_study", {}).get("parameter_configurations", ()):
        setting = binding["configuration"]
        name = f"{binding['model']}.{binding['port']}"
        lines.append(f"\n{name}  {setting['selection']}  SI {binding['selected_value_si'][0]}")
        for role in ("default", "override"):
            for original in setting["origins"][role]:
                lines.append(f"  {role.capitalize()} {original['component']}  {original['source_sha256']}")
    return "\n".join(lines)


def applicability(module, name):
    """Display scope alongside the exact source. These notes confer no authority."""

    if module == STANDARD_SCORES:
        if name == "expected_brier":
            return ("Use a common event and exposure. Probabilities and frequencies must be in [0,1]. "
                    "Mean binary loss includes the variation f*(1-f) in addition to (q-f)^2. "
                    "Keep the frequency denominator and uncertainty at the caller.")
        if name == "binary_brier":
            return ("Use a common event and exposure. Admit probabilities in [0,1]. "
                    "Retain unresolved labels or bound both outcomes before scoring.")
        return ("Express both outcomes and the observation on one scale. The first outcome takes "
                "weight w in [0,1], or one half for equal mass. Smaller CRPS is better.")
    if module == STANDARD_COMPARISON:
        if name == "bound":
            return ("Use the same positive tolerance and a nonnegative radius. A negative lower "
                    "bound cannot establish exclusion.")
        return ("Require valid budgets. Exclude a candidate on a decisive channel or cover all "
                "candidate channels and exclude the parent. Overlap can leave the choice open.")
    if name in {"separate", "distinct", "unique"}:
        return "Compares exact strings only. Independent observations still require provenance."
    if name in {"fraction", "positive_fraction", "interior"}:
        return "Dimensionless range check only. Verify calibration and support separately."
    return "Use a common event, denominator and exposure. Check measurement units before aggregation."
