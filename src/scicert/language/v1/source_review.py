"""Read-only author views of original source and its linked declarations."""

from collections import defaultdict
from collections.abc import Mapping
from dataclasses import replace

from .ast import LanguageError, Node, Span, export
from .checker import Checker
from .compiler import _resolve_input_names, decode_value
from .modules import resolve, source_digest, validate_resolution
from .parser import parse
from .runtime import encode_value


_NAMED_NODES = {"name", "type", "pattern", "let", "function", "foreign", "input", "record", "enum",
                "type_alias", "scientific"}


def _label(symbol):
    return f"{symbol['module']}@{symbol['version']}.{symbol['original_name']}"


def _name(value, names):
    first, dot, rest = value.partition(".")
    return names.get(first, first) + dot + rest


def _meaning(value, names):
    if isinstance(value, Node):
        fields = dict(value.fields)
        if value.kind in _NAMED_NODES:
            fields["name"] = _name(fields["name"], names)
        if value.kind == "foreign":
            fields["binding"] = _name(fields["binding"], names)
        return value.kind, _meaning(fields, names)
    if isinstance(value, Mapping):
        return {key: _meaning(child, names) for key, child in value.items()}
    if isinstance(value, tuple):
        return tuple(_meaning(child, names) for child in value)
    return value


def _nominal_references(value):
    """Include annotations, constructors in patterns, and foreign bindings."""
    if isinstance(value, Node):
        if value.kind in {"type", "pattern"}:
            yield value["name"].split(".", 1)[0]
        if value.kind == "foreign":
            yield value["binding"].split(".", 1)[0]
        yield from _nominal_references(value.fields)
    elif isinstance(value, Mapping):
        for child in value.values():
            yield from _nominal_references(child)
    elif isinstance(value, tuple):
        for child in value:
            yield from _nominal_references(child)


def _references(node, symbols):
    locals_in_model = {member["name"] for member in node.get("members", ()) if member.kind == "model_variable"}
    locals_in_model.update(member["binding"]["name"] for member in node.get("members", ())
                           if member.kind in {"question_member", "investigation_member"})
    local_names = {p["name"] for p in (*node.get("parameters", ()), *node.get("generics", ()))}
    if node.get("category") == "component":
        # The outer constructor resolves in the scientific vocabulary, even
        # when a pure helper with the same name is also in scope.
        terms = tuple(m["value"]["arguments"] if m["name"] == "operation" and m["value"].kind == "call"
                      else m["value"] for m in node["members"])
    else:
        terms = node
    value_names = Checker.free_names(terms, local_names | locals_in_model)
    nominal_names = set(_nominal_references(node)) - local_names
    return {symbols[name] for name in value_names | nominal_names if name in symbols and name != node["name"]}


def _written_type(value, names):
    if isinstance(value, str):
        return _name(value, names)
    if isinstance(value, list):
        return [_written_type(item, names) for item in value]
    if isinstance(value, dict):
        return {key: _written_type(item, names) for key, item in value.items()}
    return value


def _written_input(value, names):
    if not isinstance(value, dict):
        return value
    kind = value["kind"]
    if kind == "record":
        value = {**value, "fields": {key: _written_input(item, names) for key, item in value["fields"].items()}}
    if kind in {"array", "enum"}:
        key = "items" if kind == "array" else "values"
        value = {**value, key: [_written_input(item, names) for item in value[key]]}
    if kind == "complex":
        value = {**value, "component_type": _written_type(value["component_type"], names)}
    if kind in {"record", "enum"} and "type" in value:
        value = {**value, "type": _name(value["type"], names)}
        if "type_arguments" in value:
            value["type_arguments"] = _written_type(value["type_arguments"], names)
    return value


def _diagnostic(error, names):
    message = error.message
    for linked_name, original_name in names.items():
        if linked_name.startswith("__scl_import_"):
            message = message.replace(linked_name, original_name)
    result = {"code": error.code, "message": message, "span": export(error.span)}
    if hasattr(error, "source_sha256"):
        result["source_sha256"] = error.source_sha256
    if hasattr(error, "time_comparison"):
        result["time_comparison"] = error.time_comparison
    if hasattr(error, "related"):
        result["related"] = error.related
    return result


def _static_review(resolution, names, imported_names):
    nodes = resolution.module.declarations
    pure = tuple(node for node in nodes if node.kind != "scientific")
    try:
        from .flood_study import review_interface

        from .questions import lower_questions, question_blocks
        from . import scientific_study_graph as study_graph

        study = study_graph.selected_study(resolution.root)
        questions = question_blocks(resolution, scientific_study=study is not None)
        if study is not None and len(questions) != 1:
            raise LanguageError("SCI_RSI_REFERENCE", "a scientific study needs one root question", study.span)
        has_components = any(n.get("category") == "component" for n in nodes)
        if has_components and not any(n.kind == "scientific" for n in resolution.root.declarations):
            raise LanguageError("SCIENTIFIC_DEPENDENCY_UNSUPPORTED",
                                "Select an investigation or declare a component library")
        flood = None if questions or has_components else review_interface(resolution)
        if flood is not None:
            return {"status": "TYPED_STUDY_INTERFACE_CHECKED", "interface": flood}, {
                names[name]: value for name, value in flood["inputs"].items()
            }
        checker = Checker(replace(resolution.module, declarations=pure))
        checked = checker.run()
        if has_components:
            components = checker.components(resolution)
            result = {"status": "TYPED_COMPONENTS"}
        if questions:
            records = lower_questions(questions, checker, resolution)
            result = {"status": "TYPED_QUESTIONS", "questions": records}
            if study is not None:
                graph = study_graph.lower(resolution, study, checker, records)
                result.update(status="TYPED_SCIENTIFIC_STUDY", scientific_study=graph)
            elif any(n.get("category") == "investigation" for n in nodes):
                graph = checker.investigation(resolution, records)
                result.update(status="TYPED_INVESTIGATION", investigation=graph)
        if has_components:
            result["scientific_components"] = [item.report for item in components.values()]
    except LanguageError as error:
        return {"status": "OPEN", "diagnostic": _diagnostic(error, imported_names)}, {}
    types = {names[name]: _written_type(value.export(), imported_names)
             for name, value in checked.binding_types.items() if name in names}
    if questions or has_components:
        return result, types
    status = "CHECKED" if len(pure) == len(nodes) else "EXECUTABLE_DECLARATIONS_CHECKED"
    return {"status": status}, types


def _investigation_edges(graph, labels, resolution):
    """Use typed field kinds and resolved helper identities, never a textual name search."""
    from .investigation_forms import FORMS
    from .question_identity import Context

    helpers = {symbol: labels[name] for name, symbol in Context(resolution).symbols.items()}
    scope = graph["module"]["name"] + "@" + graph["module"]["version"] + "."
    owner, question = scope + graph["name"] + "#", scope + graph["question"] + "#"
    edges = {}
    for row in graph["nodes"]:
        deps = {owner + ref["name"] for ref in row["dependencies"]}
        deps.update(helpers[symbol] for symbol in row["helpers"])
        if c := row.get("component"):
            deps.add(f"{c['module']}@{c['version']}.{c['name']}")
        for field, kind in FORMS[row["operation"]].fields.items():
            if kind.lstrip("?").startswith("@") and field in row["fields"]:
                deps.add(question + row["fields"][field])
        edges[owner + row["name"]] = deps
    return edges


class _SourceReview:
    def __init__(self, source, dependencies, expected_lock):
        from .studies.study_libraries import inspection

        dependencies, staged = inspection(source, dependencies)
        resolved = resolve(source, dependencies)
        self.original_lock_sha256 = None
        if expected_lock is not None:
            validate_resolution(resolved, expected_lock)
            self.original_lock_sha256 = source_digest(expected_lock)
        self.root = resolved.root
        lock = self.lock = resolved.lock
        self.modules = {(row["name"], row["version"]): row for row in lock["modules"]}
        self.symbols = {_label(row): row for row in lock["symbols"]}
        names = {row["linked_name"]: key for key, row in self.symbols.items()}
        self.imported_names = {row["linked_name"]: key for key, row in self.symbols.items()
                               if row["linked_name"] != row["original_name"]}
        self.input_names = {row["linked_name"]: key for key, row in self.symbols.items() if row["kind"] == "input"}
        self.nodes = {names[node["name"]]: node for node in resolved.module.declarations}
        self.edges = {key: _references(node, names) for key, node in self.nodes.items()}
        self.meanings = {key: _meaning(node, self.imported_names) for key, node in self.nodes.items()}
        self.check, self.types = _static_review(resolved, names, self.imported_names)
        self.member_edges = {}
        if graph := self.check.get("investigation"):
            self.member_edges = _investigation_edges(graph, names, resolved)
            # The investigation depends on its question even when no value
            # term mentions that block. Keep contracts separate from reads.
            self.edges[names[graph["name"]]] = {names[graph["question"]]}
        if graph := self.check.get("scientific_study"):
            addresses = {n["identity"]: names[n["name"]] for n in graph["nodes"]}
            for row in graph["nodes"]:
                self.edges[addresses[row["identity"]]].update(
                    addresses[dep["identity"]] for dep in row["dependencies"])
        if staged is not None:
            prefix = self.root.name + "@" + self.root.version + "."
            self.edges[prefix + staged["name"]].update(
                prefix + name for name in staged["consumers"])
            self.check["evidence_study"] = staged
            if self.check["status"] != "OPEN":
                self.check["status"] = "CHECKED_STAGED_SOURCE"

    def check_identity(self):
        return {
            "module": self.root.name,
            "version": self.root.version,
            "source_sha256": self.root.source_sha256,
            "static_check": self.check,
        }

    def changed_claims(self, changed):
        dependants = defaultdict(set)
        for key, references in self.edges.items():
            for reference in references:
                dependants[reference].add(key)
        affected = _reachable(changed, dependants)
        studies = {key for key in affected if key in self.nodes and self.nodes[key].get("category") == "study"}
        affected |= _reachable(studies, self.edges)
        return {key for key in affected if key in self.nodes and self.nodes[key].get("category") == "claim"}

    def input_selection(self, selected):
        if selected is None:
            return None, {}
        raw, supplied = selected
        if type(supplied) is not dict or any(type(name) is not str for name in supplied):
            raise LanguageError("INPUT_FIELDS", "inputs must map declared names to exact values")
        resolved = _resolve_input_names({"lock": self.lock, "inputs": self.input_names}, supplied)
        if resolved.keys() - self.input_names.keys():
            raise LanguageError("INPUT_BINDING", "input selection includes undeclared addresses")
        values = {self.input_names[key]: _written_input(encode_value(decode_value(value)), self.imported_names)
                  for key, value in resolved.items()}
        return source_digest(raw), values


def _reachable(starts, edges):
    reached = set(starts)
    pending = list(starts)
    while pending:
        for name in edges.get(pending.pop(), ()):
            if name not in reached:
                reached.add(name)
                pending.append(name)
    return reached


def _module_digests(review):
    return {f"{name}@{version}": row["source_sha256"] for (name, version), row in review.modules.items()}


def _changed_modules(before, after):
    first, second = _module_digests(before), _module_digests(after)
    return [{"module_version": name, "before": first.get(name), "after": second.get(name)}
            for name in sorted(first.keys() | second.keys()) if first.get(name) != second.get(name)]


def _scope(review):
    return {key: tuple(sorted((edge["name"], edge["version"], edge.get("package_interface_sha256", ""),
                               tuple(edge.get("only", ())))
                             for edge in row["imports"]))
            for key, row in review.modules.items()}


def _symbol_change(key, before, after):
    old, new = before.nodes.get(key), after.nodes.get(key)
    declaration = new or old
    row = {
        "declaration": key,
        "category": declaration.get("category", declaration.kind),
        "change": "ADDED" if old is None else "REMOVED" if new is None else "MODIFIED",
        "before": before.symbols[key]["span"] if old is not None else None,
        "after": after.symbols[key]["span"] if new is not None else None,
    }
    if before.check["status"] != "OPEN" and after.check["status"] != "OPEN":
        left_type, right_type = before.types.get(key), after.types.get(key)
        if left_type != right_type:
            row["checked_type_change"] = {"before": left_type, "after": right_type}
    return row


def _review_graph(review):
    """Expose question and scientific bindings and retain each parent as an aggregate."""
    edges = {k: set(v) for k, v in review.edges.items()}
    definitions = dict(review.meanings)
    labels = {row["linked_name"]: k for k, row in review.symbols.items()}
    if graph := review.check.get("investigation"):
        owner = labels[graph["name"]]
        original = review.nodes[owner]
        members = {m["binding"]["name"]: m for m in original["members"]}
        for row in graph["nodes"]:
            address = owner + "#" + row["name"]
            # Keep authored edits and implicit comparison/procedure changes.
            # Transitive identities belong to the impact walk, not the edit.
            definitions[address] = (_meaning(members[row["name"]], review.imported_names),
                                    row.get("comparison"), row.get("procedure"))
            edges[address] = set(review.member_edges[address])
            edges[owner].add(address)
    for key, block in review.nodes.items():
        if block.get("category") != "question":
            continue
        members = block["members"]
        locals_ = {m["binding"]["name"]: key + "#" + m["binding"]["name"] for m in members}
        edges[key].update(locals_.values())
        for m in members:
            address = locals_[m["binding"]["name"]]
            definitions[address] = _meaning(m, review.imported_names)
            refs = Checker.free_names(m.get("value"))
            refs.update(r["name"] for field in ("given", "pair") for r in m.get(field, ()))
            if "target" in m.fields:
                refs.add(m["target"]["name"])
            edges[address] = {locals_[n] for n in refs if n in locals_}
            edges[address].update(labels[n] for n in refs - locals_.keys() if n in labels)
            edges[address].update(labels[n] for n in _nominal_references(m) if n in labels)
    return definitions, edges


def _impact(first, second, roots, claims, reasons):
    old, old_edges = _review_graph(first)
    new, new_edges = _review_graph(second)
    seeds = set(roots) | {k for k in old.keys() | new.keys() if old.get(k) != new.get(k)}
    if reasons:
        seeds.update(old)
        seeds.update(new)
    reverse = defaultdict(set)
    for graph in (old_edges, new_edges):
        for node, parents in graph.items():
            for parent in parents:
                reverse[parent].add(node)
    def identities(review):
        if graph := review.check.get("investigation"):
            scope = review.root.name + "@" + review.root.version + "." + graph["name"] + "#"
        elif graph := review.check.get("scientific_study"):
            scope = review.root.name + "@" + review.root.version + "."
        else:
            return {}
        return {scope + row["name"]: row["identity"] for row in graph["nodes"]}

    # Compiled identities also bind implicit assumptions and authority
    # contracts that have no explicit value reference in the written graph.
    left, right = identities(first), identities(second)
    implicit = {k for k in left.keys() | right.keys() if left.get(k) != right.get(k)}
    affected = _reachable(seeds | implicit, reverse)
    # Studies can consume several co-scoped claims without a direct value reference.
    affected.update(claims)
    rows = []
    for k in sorted(new):
        rows.append({"address": k, "requires": sorted(new_edges[k]),
                     "changed_dependencies": sorted(affected & (old_edges.get(k, set()) | new_edges[k])),
                     "action": "REVISIT" if k in affected else "UNCHANGED_DEPENDENCIES",
                     "direct": k in seeds, "claim": k in claims})
    return {"format": "scicert-source-impact/1", "conservative_reasons": reasons, "nodes": rows,
            "removed": sorted(old.keys() - new.keys()),
            "review_units": len(affected & new.keys()), "total_units": len(new),
            "scope": "Static dependency units. Recheck full original, permissions and current support for receipts."}


def diff_sources(
    before, after, *, before_dependencies=(), after_dependencies=(), before_inputs=None, after_inputs=None,
    before_lock=None, after_lock=None, preview=False, before_inventory=None, after_inventory=None,
):
    """Compare original declarations and conservatively trace affected claims."""
    if not preview and (before_inventory is not None or after_inventory is not None):
        raise LanguageError("EDIT_INVENTORY", "Select a preview to compare original metadata")
    first = _SourceReview(before, before_dependencies, before_lock)
    second = _SourceReview(after, after_dependencies, after_lock)
    lock_pins = {"before": first.original_lock_sha256, "after": second.original_lock_sha256}
    before_pin, original_inputs = first.input_selection(before_inputs)
    after_pin, revised_inputs = second.input_selection(after_inputs)
    input_changes = {key for key in original_inputs.keys() | revised_inputs.keys()
                     if original_inputs.get(key) != revised_inputs.get(key)}
    changed = {key for key in first.nodes.keys() | second.nodes.keys()
               if first.meanings.get(key) != second.meanings.get(key)}
    if first.check["status"] != "OPEN" and second.check["status"] != "OPEN":
        changed.update(key for key in first.types.keys() | second.types.keys()
                       if first.types.get(key) != second.types.get(key))
    source_changes = _changed_modules(first, second)
    import_scope_changed = _scope(first) != _scope(second)
    shared = first.nodes.keys() & second.nodes.keys()
    before_order = tuple(key for key in first.nodes if key in shared)
    after_order = tuple(key for key in second.nodes if key in shared)
    declaration_order_changed = before_order != after_order
    roots_changed = (first.root.name, first.root.version) != (second.root.name, second.root.version)
    scope_changed = import_scope_changed or roots_changed
    claim_inputs = changed | input_changes
    if scope_changed or declaration_order_changed:
        claim_inputs.update(first.nodes, second.nodes)
    reasons = []
    if scope_changed:
        reasons.append("module or import scope changed")
    if declaration_order_changed:
        reasons.append("declaration order changed")
    if preview and "OPEN" in (first.check["status"], second.check["status"]):
        reasons.append("unresolved static review")
        claim_inputs.update(first.nodes, second.nodes)
    if preview and first.original_lock_sha256 != second.original_lock_sha256:
        reasons.append("independently selected lock changed")
        claim_inputs.update(first.nodes, second.nodes)
    claims = first.changed_claims(claim_inputs) | second.changed_claims(claim_inputs)
    if changed or scope_changed or declaration_order_changed:
        status = "DECLARATIONS_CHANGED"
    elif input_changes:
        status = "INPUTS_CHANGED"
    elif source_changes:
        status = "SOURCE_TEXT_CHANGED"
    elif before_pin != after_pin:
        status = "INPUT_TEXT_CHANGED"
    elif first.original_lock_sha256 != second.original_lock_sha256:
        status = "MODULE_LOCK_SELECTION_CHANGED"
    else:
        status = "UNCHANGED"
    addition = {}
    if preview:
        from .edit_dependencies import compare
        addition["recomputation"] = _impact(first, second, claim_inputs, claims, reasons)
        addition["evidence_impact"] = compare(
            first, second, reasons, before_inputs=before_inputs, after_inputs=after_inputs,
            before_inventory=before_inventory, after_inventory=after_inventory)
    return {
        "format": "scicert-language-source-diff/1",
        "status": status,
        "before": first.check_identity(),
        "after": second.check_identity(),
        **({"module_lock_originals": lock_pins} if before_lock is not None or after_lock is not None else {}),
        "changed_modules": source_changes,
        "import_scope_changed": import_scope_changed,
        "declaration_order_changed": declaration_order_changed,
        "changed_declarations": [_symbol_change(key, first, second) for key in sorted(changed)],
        "input_originals": {"before": before_pin, "after": after_pin},
        "changed_inputs": sorted(input_changes),
        "affected_claims": sorted(claims),
        **addition,
        "scope": "Declared source and dependency comparison. Evidence and scientific equivalence remain unverified.",
    }


def _graph_identity(check):
    if "investigation" in check:
        return check["investigation"]["identity"]
    if "scientific_study" in check:
        return check["scientific_study"]["study"]
    return None


def _explain_graph(review):
    from .compiler import digest
    from .measurement_clock import description

    check = review.check
    graph = check.get("investigation") or check.get("scientific_study")
    if graph is None:
        return []
    _, edges = _review_graph(review)
    prefix = review.root.name + "@" + review.root.version + "."
    owner = prefix + graph["name"] + "#" if "investigation" in check else prefix
    result = [f"Static review {check['status']}  {_graph_identity(check)}",
              f"Source closure {digest(review.lock)}",
              "No data opened or execution authorized. Scientific obligations remain open."]
    from .affine_selection import describe as describe_method
    result.extend("  " + describe_method(selection) for selection in graph.get("method_selections", ()))
    from .error_budgets import describe as describe_budget
    for budget in graph.get("error_budgets", ()):
        result.extend("  " + line for line in describe_budget(budget))
    for row in graph["nodes"]:
        address = owner + row["name"]
        operation = row.get("operation", row.get("category"))
        span = row["span"] if "investigation" in check else review.symbols[address]["span"]
        result.append(f"  {address}  {operation}  line {span['line']}")
        if timing := description(row):
            result.append("    " + timing)
        if c := row.get("component"):
            site = row["source_map"]["component"]
            result.append(f"    {c['module']}@{c['version']}.{c['name']}  {site['source_sha256']} "
                          f"line {site['span']['line']}  authority {c['authority']}  missing {c['missing']}")
            result.append("    Open prerequisites include " + ", ".join(c["evidence"]))
        if edges[address]:
            result.append("    Requires " + ", ".join(sorted(edges[address])))
        if roles := row.get("roles", row.get("effective_roles")):
            result.append("    Evidence roles " + ", ".join(roles))
        if row.get("requires"):
            result.append("    Open obligations " + ", ".join(row["requires"]))
        if row.get("contract_only"):
            result.append("    Contract only, no observations supplied through " + ", ".join(row["contract_only"]))
    return result


def diagnose_source(source, *, dependencies=(), expected_lock=None):
    """Return a bounded scientific diagnosis without executing the selected source."""
    from .diagnosis_source import diagnose
    return diagnose(source, dependencies=dependencies, expected_lock=expected_lock)


def explain_source(source, *, dependencies=(), expected_lock=None, expanded=False):
    """Present original author names, declarations and open evidence roles."""
    from .question_authoring import explicit_source, question_view, source_blocks

    root = parse(source)
    questions = source_blocks(root)
    if expanded and not questions:
        raise LanguageError("QUESTION_SOURCE", "explicit expansion requires a question")
    dependencies = tuple(dependencies)
    heading = f"Source {root.name}@{root.version} (language {root.language}, {root.source_sha256})"
    lines = [heading]
    try:
        review = _SourceReview(source, dependencies, expected_lock)
    except LanguageError as error:
        if expected_lock is not None or expanded:
            raise
        review = None
        status = {"status": "OPEN", "diagnostic": _diagnostic(error, {})}
    else:
        status = review.check
        if status.get("questions"):
            records = status["questions"]
            if expanded:
                # A selected lock applies to the original bytes only. Check the
                # rewrite independently before offering editable source.
                rewritten = explicit_source(root)
                candidate = _SourceReview(rewritten, dependencies, None).check
                before = [(q["comparison_identity"], q["procedure_identity"]) for q in records]
                after = [(q["comparison_identity"], q["procedure_identity"])
                         for q in candidate.get("questions", ())]
                if before != after or _graph_identity(status) != _graph_identity(candidate):
                    raise LanguageError("QUESTION_EXPANSION", "cannot express defaults within this source",
                                        questions[0].span)
                return rewritten.decode()
            text = question_view(root, records, details=True, locked=expected_lock is not None)
            return "\n".join([text, *_explain_graph(review)])
        if expanded:
            problem = status["diagnostic"]
            error = LanguageError(problem["code"], problem["message"], Span(**problem["span"]))
            for key in ("source_sha256", "related"):
                if key in problem:
                    setattr(error, key, problem[key])
            raise error
        if review.original_lock_sha256 is not None:
            lines.append(f"Selected module lock: {review.original_lock_sha256}")
    if questions:
        lines = [f"Source {root.name}@{root.version} (language {root.language})"]
    lines.append(f"Static review: {status['status']}")
    if "evidence_study" in status:
        from .studies.stage_inspection import describe_stages

        lines.append("Staged forecast and assessment checked without data access.")
        lines.extend(describe_stages(status["evidence_study"]))
        spec = status["evidence_study"]["specification"]
        for role in ("issue_compilation", "assessment_compilation"):
            lines.append(f"  {role} {spec[role]}")
    if "diagnostic" in status:
        diagnostic = status["diagnostic"]
        span = diagnostic["span"]
        lines.append(f"  {diagnostic['code']} at line {span['line']}, column {span['column']}: {diagnostic['message']}")
        if diagnostic.get("related"):
            lines.append("  Source " + diagnostic.get("source_sha256", root.source_sha256))
            for site in diagnostic["related"]:
                position = site["span"]
                lines.append(f"  Related source {site['source_sha256']} at line {position['line']}, "
                             f"column {position['column']}")
    for declaration in root.declarations:
        line = declaration.span.line
        category = declaration.get("category", declaration.kind)
        name = declaration["name"]
        lines.append(f"{category} {name} (line {line})")
        text = root.source[declaration.span.start:declaration.span.end].decode("utf-8")
        lines.extend(f"  {row}" for row in text.splitlines())
        if review is not None and declaration.kind != "import":
            references = review.edges[f"{root.name}@{root.version}.{name}"]
            if references:
                lines.append("  Depends on " + ", ".join(sorted(references)))
        if category == "claim":
            lines.append("  Evidence obligations remain open in this source view.")
    interface = status.get("interface")
    if interface is not None:
        lines.append(f"Typed study interface {interface['profile']}")
        lines.append(f"Selected hydrology dependency: {interface['provider_sha256']}")
        for label, signatures in (("Input signatures", interface["inputs"]),
                                  ("ValidationProtocol signatures", interface["protocol"])):
            lines.append(label)
            for name, description in signatures.items():
                lines.append(f"  {name}: {description}")
        for name, signatures in interface["blocks"].items():
            lines.append(f"Ports of {name}")
            for port, description in signatures.items():
                lines.append(f"  {port}: {description}")
        for name, signatures in interface["outputs"].items():
            lines.append(f"Outputs of {name}")
            for port, description in signatures.items():
                lines.append(f"  {port}: {description}")
        for name, signatures in interface["protocol_records"].items():
            lines.append(f"Protocol fields of {name}")
            for field, description in signatures.items():
                lines.append(f"  {field}: {description}")
        lines.append("Hydrology constructor signatures")
        for name, description in interface["constructors"].items():
            lines.append(f"  {name}: {description}")
    lines.append("Source inspection does not run the study or verify its evidence.")
    return "\n".join(lines)
