"""Static study view. No asset provider, numerical run, proof installation or held reader."""
from collections import defaultdict

from scicert.core.codec import raw_digest
from ..ast import LanguageError, export
from ..compiler import compile_source, digest
from ..modules import source_digest
from ..physical_source import _text
from ..source_review import _SourceReview, _reachable, _review_graph, diff_sources
from . import REVIEW, _base, _source
from .balance import require
from . import evidence_program, forecast

from .profile_registry import GRAPH, INVESTIGATION

PROFILE = "scicert-author-study-plan/1"
GRAPH_PROFILES = (INVESTIGATION, GRAPH)


def _slice(module, n):
    return module.source[n.span.start:n.span.end].decode("utf-8")


def _staged_model(module):
    if evidence_program.selected(module) is not None:
        from ..scientific_proposals import study_model_source

        prefix = study_model_source(module.source, root=module)
        if prefix != module.source:
            return _source(prefix)
    return module


def _model(module):
    # An investigation is a declaration in its own right. A mixed profile
    # must reach the compiler intact for its original span diagnostic.
    for node in module.declarations:
        if node.get("category") == "investigation":
            return INVESTIGATION, module.source, {}, node
    studies = [n for n in module.declarations if n.get("category") == "study"]
    require(len(studies) <= 1, "Select one scientific study")
    if not studies:
        return "exact-computation/1", module.source, {}, None
    node, = studies
    fields = {m["name"]: m["value"] for m in node["members"] if m.kind == "property"}
    require("assurance" in fields, "Specify the assurance profile", node)
    profile = _text(fields["assurance"])
    prefix = module.source[:node.span.start] if node is module.declarations[-1] else module.source
    if profile == "scientific-rsi/1":
        from ..scientific_proposals import study_model_source

        prefix = study_model_source(module.source, root=module)
    return profile, prefix, {name: _slice(module, value) for name,value in fields.items()}, node


def _impact(source, prior, review, edges, current, previous, *, graph=False,
            expected_lock=None, parent_lock=None):
    compare = diff_sources(prior, source, preview=True, before_dependencies=previous, after_dependencies=current,
                           before_lock=parent_lock, after_lock=expected_lock)
    if graph:
        # The full source diff includes removed prerequisites and member
        # addresses that cannot be recovered from current declarations alone.
        rows = compare["recomputation"]["nodes"]
        return dict(delta=compare, stale=[r["address"] for r in rows if r["action"] == "REVISIT"],
                    retained_source_only=[r["address"] for r in rows if r["action"] == "UNCHANGED_DEPENDENCIES"],
                    scope="Source dependencies only. No prior evidence or read permission transfers.")
    reverse = defaultdict(set)
    for key, items in edges.items():
        for other in items:
            reverse[other].add(key)
    change = {row["declaration"] for row in compare["changed_declarations"]}
    full = (compare["import_scope_changed"] or compare["declaration_order_changed"]
            or any(k not in review.nodes for k in change)
            or "OPEN" in (compare["before"]["static_check"]["status"], review.check["status"]))
    stale = set(edges) if full else change | _reachable(change, reverse)
    return dict(delta=compare, stale=sorted(stale), retained_source_only=sorted(set(edges)-stale),
                scope="No retained evidence without unchanged inputs, authority, implementation and method")


def _study_parts(authored):
    model = _staged_model(authored)
    return model, authored.source if model is not authored else None


def _decision_changed(module, spec, edited, edges):
    """Changing a helper in an eligibility or scoring rule changes the comparison.

    A changed prediction reaching the score through result alone leaves
    the decision rule intact. Keep the independent control in scope.
    """
    prefix = module.name + "@" + module.version + "."
    fixed = set(spec["dependencies"]) - {"result"}
    if "series" in spec:
        fixed.add(spec["series"]["header"])
    if "cohort" in spec:
        fixed.update(spec["cohort"][key] for key in ("enable", "contribution"))
    reached = _reachable([prefix + key for key in fixed], {**edges, prefix + "result": set()})
    reached.discard(prefix + "result")
    return bool(edited & reached)


def _graph_plan(profile, body, dependencies):
    """Use the ordinary graph compiler and scheduler without an asset provider."""
    if profile == INVESTIGATION:
        from ..scheduler import schedule_investigation

        schedule = schedule_investigation(body, dependencies=dependencies)
        graph = schedule.pop("graph")
        return {"graph": graph, "schedule": schedule, "compilation": schedule["compilation"]}
    compiled = compile_source(body, dependencies)
    return {"graph": compiled["scientific"], "compilation": compiled["identity"]}


def _graph_change(before, after):
    """Compare semantic identities independently of locations and raw source pins."""
    prior, current = before["graph"], after["graph"]
    left, right = ({node["name"]: node["identity"] for node in g["nodes"]} for g in (prior, current))
    identity = "identity" if "identity" in current else "study"
    return {"previous_compilation": before["compilation"], "previous": prior[identity],
            "current": current[identity], "removed": sorted(left.keys() - right.keys()),
            "changed": sorted(k for k in right if left.get(k) != right[k]),
            "unchanged": sorted(k for k in right if left.get(k) == right[k])}


def inspect_study(source, *, parent=None, dependencies=(), parent_dependencies=None,
                  expected_lock=None, parent_lock=None):
    authored = _source(source)
    module, controlled = _study_parts(authored)
    profile, body, fields, study = _model(module)
    from ..research_record import note_originals, note_origin
    from . import documentary

    require(parent is not None or (parent_dependencies is None and parent_lock is None),
            "Supply the previous source with its modules and lock")
    graph_profile = profile in GRAPH_PROFILES
    if expected_lock is not None or parent_lock is not None:
        require(graph_profile and all(lock is None or type(lock) is bytes for lock in (expected_lock, parent_lock)),
                "Supply original module lock bytes with a scientific graph plan", study)
    # Capture each provider once. Omission inherits only explicit originals.
    # An empty tuple deliberately resets them. Resolve the installed editions
    # requested by each source separately, including when adding an import.
    explicit = evidence_program.module_sources(dependencies)
    previous = explicit if parent_dependencies is None else evidence_program.module_sources(parent_dependencies)
    packaged = profile in (evidence_program.PROFILE, documentary.PROFILE)
    require(not (explicit or previous) or packaged or graph_profile,
            "Only evidence, documentary and scientific graph plans admit explicit source dependencies", study)
    dependencies = evidence_program.selected_sources(module, explicit) if packaged else explicit
    note_originals(authored.source, dependencies)
    steps = ["compile", "predict", "evaluate", "review change"]
    extras = {"extension": {
        "source": authored.source_sha256, "status": "ONLY_IF_UNSUPPORTED",
        "task": "Identify the first unsupported process or observation",
        "register": "Physical laws, numerical methods and proof obligations",
        "required": ["diagnostic and source span", "state and operator units", "domain and boundary",
                     "conservation and changing assumptions", "admissible numerical method and error",
                     "proof generator", "adverse source and unchanged controls"]}}
    from . import enclosed
    if profile == enclosed.PROFILE:
        from .proof_premises import preview

        extras["proof_premises"] = preview(module)
        extras["proof_requests"] = [r["theorem"] for r in extras["proof_premises"]["arguments"]
                                    if r["route"] != "unmatched"]
        steps = ["inspect the physical roles and SI conversions", "review domain and boundary assumptions",
                 "admit the observations independently", "enclose each trial and audit the selected theorem"]
    elif profile == documentary.PROFILE:
        spec, _, _ = documentary.lower(module, study, dependencies)
        extras["contract"] = spec
        extras["phases"] = {"plan": [], "review": sorted(spec["records"])}
        extras["proof_requests"] = ["record authenticity", "documentary scope and independent review"]
        steps = ["inspect source", "read historical records", "compare documentary accounts"]
    elif profile == evidence_program.PROFILE:
        spec, *_ = evidence_program.lower_stages(
            module, study, dependencies=dependencies, authored_source=controlled)
        extras["contract"] = spec
        extras["decision_rule"] = spec["decision_rule"]
        extras["phases"] = {"plan": [], "issue-only": sorted(spec["inputs"]),
                            "issued": sorted(spec["inputs"] | spec["observations"])}
        extras["proof_requests"] = [spec["options"]["proof"], "physical applicability", "measurement support"]
        extras["proof_subject"] = {key: spec[key] for key in
                                   ("model", "issue_compilation", "prediction_lock", "libraries") if key in spec}
        if spec.get("cohort", {}).get("enabled") and "block" in spec.get("module_locks", {}):
            extras["proof_subject"]["block_lock"] = digest(spec["module_locks"]["block"])
        if "checkpoints" in spec:
            from .checkpoints import access_order

            extras["access_order"] = access_order(spec)
            available = set(spec["inputs"])
            phase = "issued"
            steps = ["issue the prediction and control"]
            for checkpoint in spec["checkpoints"]:
                available.update(checkpoint["opens"])
                extras["phases"][phase] = sorted(available)
                phase = "after-" + checkpoint["binding"]
                steps.append("match the previous issue and freeze " + checkpoint["binding"])
            extras["phases"][phase] = sorted(available | set(spec["final_observations"]))
            steps.append("match all checkpoints before final observation access")
            extras["proof_requests"].append("independent custody and actual release chronology")
        if "series" in spec:
            extras["proof_requests"].extend(["complete ordered registration and independent units",
                                             "member projection and sufficient aggregate statistics"])
            steps = ["match each unit to the registered order", "issue every prediction and control",
                     "reconstruct the complete issue before observation access",
                     "pair every assessment by unit", "reduce the contributions with the shared header"]
        if spec.get("cohort", {}).get("enabled"):
            for phase in ("issue-only", "issued"):
                extras["phases"][phase].append(spec["cohort"]["roster"])
            extras["proof_requests"].extend(["roster completeness and group independence",
                                             "partition invariance and powered whole-cohort reduction"])
            steps = ["check complete roster", "issue matched blocks", "reconcile entire issue",
                     "check common support", "score registered blocks", "reduce in enrolled order"]
    elif graph_profile:
        extras.update(_graph_plan(profile, body, dependencies))
        extras.update(phases={"plan": []}, authorized_reads=[], execution_established=False,
                      execution_authorized=False)
        steps = ["inspect declared dependencies", "select the authorized method and scoped evidence"]
    elif profile == forecast.PROFILE:
        from .forecast_model import compile_model
        model = compile_model(body)
        extras["physical_source"] = model.source_sha256
        extras["phases"] = {"issue-only": ["basins", "weather"], "issued": ["frozen issue", "events", "observations"]}
        extras["proof_requests"] = ["mass closure", "nonnegative stocks", "law derivative and step limit",
                                    "hourly numerical budget", "threshold bracket", "lead and harm"]
        extras["propagation"] = ["storage change", "transfers", "outlet flow", "first crossing",
                                 "warning probability", "action and suppression", "scoring population"]
        properties = {n["name"]: n["value"] for n in study["members"]}
        basin_node = properties["basins"]
        if basin_node.kind != "string":
            from .forecast_regional import configuration, _prefix
            from .forecast_history import FORWARD, HISTORY, RESTARTS
            from .forecast_regional import NETWORK, TARGETS, REGIONAL
            _prefix(model)
            names, controls = configuration(basin_node)
            extras["regional"] = {"inputs": names, **controls,
                                   "columns": {k: list(v) for k, v in (
                                       ("basins", TARGETS), ("partitions", NETWORK), ("evidence", REGIONAL),
                                       ("restarts", RESTARTS), ("antecedent", HISTORY), ("checkpoints", FORWARD))}}
            if "masks" in names:
                from .forecast_conditions import columns
                extras["regional"]["columns"] = {k: list(c) for k, c in columns().items()}
                extras["regional"]["schedule"] = "Six ordered hourly values per forward rate or volume, joined by |"
                extras["proof_requests"][:0] = ["fractional mask area and support", "snow supply and losses",
                                                "downstream datum and outlet attenuation",
                                                "issued lateral and managed volume balance"]
                extras["propagation"][:0] = ["stage_release", "snow partition", "scheduled boundary jumps"]
            extras["phases"]["issue-only"] = [*names, "forward bounds", "weather"]
            extras["proof_requests"][:0] = ["independent partition roster", "physical control section",
                                            "prior parameter support", "dated restart and spin-up",
                                            "boundary jumps and withdrawal stock", "antecedent error transport"]
            extras["propagation"][:0] = ["regionalize", "dated initial stocks", "history by parameter scenario"]
        if "campaign" in properties:
            from .forecast_campaign import contract as campaign_contract
            from .forecast_sources import gauge_rules
            gauge = gauge_rules(properties)
            require("processes" in properties and "warning" in properties
                    and gauge is not None and gauge.source_declared,
                    "Declare the physical design, warning ledger and independent gauge rules", study)
            extras["campaign"] = campaign_contract(properties["campaign"], model)
            extras["proof_requests"].extend(["complete pre-score summary and matched sealed journal",
                                             "measurement box for earliest peak, mean discharge and volume",
                                             "disjoint prospective populations and first-release authority"])
        if "warning" in properties:
            from .forecast_warning import specification, COLUMNS
            from .forecast_sources import gauge_rules, paths
            from .forecast_policy import StormAllocation, LEGACY_CLOCK
            sites, _ = forecast._schedule(properties)
            _, _, storm = paths(properties, sites)
            clock = storm.clock if type(storm) is StormAllocation else LEGACY_CLOCK
            extras["warning"] = specification(properties["warning"], clock, gauge_rules(properties))
            extras["warning"]["ledger_columns"] = list(COLUMNS)
            extras["proof_requests"].extend(["complete chronological deadline and event populations",
                                            "sample continuity and delivery uncertainty",
                                            "one-send matching and information-class feasibility"])
        if "processes" in properties:
            from .forecast_process import REFERENCE, contract
            require(_text(properties["reference"]) == REFERENCE and basin_node.kind != "string" and "masks" in names,
                    "Process comparisons need source-derived balance and masks", study)
            extras["processes"] = contract(properties["processes"], model)
            extras["phases"]["issue-only"].append("eligibility")
            extras["proof_requests"][:0] = ["process domain, exposure and independent measurement",
                                            "effective dependence of transfer on its declared source law",
                                            "head-response Bernstein coefficients and derivative",
                                            "recompute storage and stage generators for every joint alternative"]
    elif study is None:
        artifact = compile_source(body)
        extras["execution"] = artifact["execution_plan"]
        extras["typed_inputs"] = artifact["inputs"]
        extras["proof_requests"] = [n["name"] for n in module.declarations
                                    if n["name"].endswith(("_requires", "_ensures", "_example"))]
        steps = ["inspect typed equations", "bind qualified original inputs", "review outstanding premises"]
    else:
        steps = ["inspect declared profile", "use the matching study execution route"]
    if not body.strip():
        raise LanguageError("STUDY_EMPTY", "Declare the calculation before the study", study.span)
    review = _SourceReview(body, dependencies, expected_lock)
    if graph_profile:
        extras.update(module_lock=review.lock, module_lock_sha256=digest(review.lock),
                      module_lock_original_sha256=review.original_lock_sha256)
    sources = {source_digest(raw): raw for raw in (body, *dependencies)}
    _, edges = _review_graph(review)
    nodes = {}
    for key, row in review.nodes.items():
        span = row.span
        pin = review.symbols[key]["source_sha256"]
        nodes[key] = dict(kind=row.get("category", row.kind), span=export(span), source_sha256=pin,
                          expression=sources[pin][span.start:span.end].decode("utf-8"),
                          dependencies=sorted(edges[key]), checked_type=review.types.get(key))
    extras["input_sites"] = [key for key,n in nodes.items() if n["kind"] in ("input", "dataset")]
    extras["method_sites"] = [key for key,n in nodes.items() if n["kind"] in ("function", "assurance", "inference")]
    extras["obligations"] = [key for key,n in nodes.items() if n["kind"] in
                             ("observation", "validation", "claim", "assurance", "submission")]
    if profile == INVESTIGATION:
        graph = extras["graph"]
        from ..measurement_clock import information

        if timing := information(graph["nodes"]):
            extras["decision_information"] = timing
        # Keep the original source map and all open obligations in graph.nodes.
        # Read slots describe later requirements and do not authorize access.
        extras["input_sites"] = [n["name"] for n in graph["nodes"] if n["reads"]]
        extras["method_sites"] = [n["name"] for n in graph["nodes"] if n["local_effect"] == "solver"]
        extras["obligations"] = [n["name"] for n in graph["nodes"] if n["obligations"]]
        steps = ["inspect the question and its bindings", "review scheduled work and open obligations"]
    elif study is None:
        extras["proof_requests"].extend(["parameter and validity domain", "preservation of declared invariants",
                                         "numerical enclosure relative to each decision threshold"])
        extras["phases"] = {"plan": [], "issue-only": sorted(extras["typed_inputs"])}
    if parent is not None:
        prior_authored = _source(parent)
        prior_module, prior_controlled = _study_parts(prior_authored)
        other, before, prior, prior_study = _model(prior_module)
        require(other == profile, "Compare the same study profile", study)
        if graph_profile:
            # A malformed parent must fail its own checks even when all of
            # the edited declarations are valid in the current program.
            prior_plan = _graph_plan(profile, before, previous)
        if packaged:
            previous = evidence_program.selected_sources(prior_module, previous)
        if profile == documentary.PROFILE:
            documentary.lower(prior_module, prior_study, previous)
        if profile == evidence_program.PROFILE:
            old, *_ = evidence_program.lower_stages(
                prior_module, prior_study, dependencies=previous, authored_source=prior_controlled)
        note_origin("asset-origin", prior_authored.source, slot="previous-source", span=module.declarations[0].span)
        for i, raw in enumerate(previous):
            note_origin("asset-origin", raw, slot=f"previous-module-{i}")
        changed_libraries = sorted(map(source_digest, dependencies)) != sorted(map(source_digest, previous))
        changes = _impact(body, before, review, edges, dependencies, previous,
                          graph=graph_profile, expected_lock=expected_lock, parent_lock=parent_lock)
        # The physical prefix deliberately excludes staged declarations and
        # the procedure. Compare those contracts on both complete originals.
        if profile == evidence_program.PROFILE:
            full = diff_sources(prior_authored.source, authored.source, preview=True,
                                before_dependencies=previous, after_dependencies=dependencies)
            changes["evidence_impact"] = full["evidence_impact"]
        else:
            changes["evidence_impact"] = changes["delta"]["evidence_impact"]
        changed_fields = sorted(name for name in set(fields) | set(prior) if fields.get(name) != prior.get(name))
        changes.update(previous=prior_authored.source_sha256, changed_contract=changed_fields,
                       prior_receipts_stale=authored.source != prior_authored.source or changed_libraries,
                       changed_libraries=changed_libraries,
                       paired_comparison_requires_readoption=bool(changed_fields) or changed_libraries)
        if graph_profile:
            changes["graph"] = _graph_change(prior_plan, extras)
            lock_changed = ((expected_lock is not None or parent_lock is not None)
                            and expected_lock != parent_lock)
            changes["prior_receipts_stale"] |= lock_changed
            changes["paired_comparison_requires_readoption"] |= (
                lock_changed or changes["graph"]["previous"] != changes["graph"]["current"])
        if dependencies or previous:
            changes["module_sources_changed"] = changed_libraries
        if profile == evidence_program.PROFILE:
            spec = extras["contract"]
            procedure_changed = (authored.source[len(module.source):]
                                 != prior_authored.source[len(prior_module.source):])
            policy_changed = (old.get("proposal_control", {}).get("procedure")
                              != spec.get("proposal_control", {}).get("procedure"))
            changes["changed_procedure"] = procedure_changed
            if controlled or prior_controlled:
                changes["proposal_policy_changed"] = policy_changed
            delta = changes["delta"]
            edited = {row["declaration"] for row in delta["changed_declarations"]}
            site = module.name + "@" + module.version + "." + spec["charter"]["edit"]
            changes["paired_comparison_requires_readoption"] |= (
                policy_changed or procedure_changed or delta["import_scope_changed"]
                or delta["declaration_order_changed"] or _decision_changed(module, spec, edited, edges))
            changes["only_proposed_law_changed"] = (
                edited == {site} and not changes["paired_comparison_requires_readoption"])
        if "processes" in extras:
            edits = {row["declaration"].split(".")[-1] for row in changes["delta"]["changed_declarations"]}
            claims = extras["processes"]["processes"]
            single = (len(edits) == 1 and not changed_fields
                      and not changes["delta"]["declaration_order_changed"]
                      and not changes["delta"]["import_scope_changed"])
            matches = [key for key, row in claims.items() if row["law"] in edits]
            changes["physical_contrast"] = {
                "edited_processes": matches, "isolated_source_edit": single and len(matches) == 1,
                "same_declared_input_and_policy_fields": not changed_fields,
                "same_original_bytes": "requires_independent_input_comparison",
                "rebuild": ["eligibility", "generator", "opening states", "hourly means", "crossings",
                            "action", "error bounds", "calibration", "independent comparison"],
                "fixed_reference_applicable": False}
        extras["change"] = changes
    result = {**_base(authored, REVIEW), "command": "study", "profile": PROFILE, "target": profile,
              "status": "SOURCE_ONLY", "static": review.check, "contract_source": fields,
              "nodes": nodes, "steps": steps, "reads": [], "promotion_authorized": False,
              "open": ["independent data and support", "validation", "cost and transfer", "authority"],
              **extras}
    if controlled is not None:
        result.update(authored_source_sha256=authored.source_sha256, model_source_sha256=module.source_sha256,
                      procedure_sha256=raw_digest(controlled[len(module.source):]))
    result["identity"] = digest(result)
    return result


def describe(report):
    yield "Study  "+report["target"]
    yield "Source inspection only. No data access or proof execution."
    for key,value in report["contract_source"].items():
        yield f"  {key} = {value}"
    if report["target"] == INVESTIGATION:
        yield "Planned work only. No calculation or decision established."
        from ..measurement_clock import description
        from ..affine_selection import describe as describe_method
        for selection in report["graph"].get("method_selections", ()):
            yield "  " + describe_method(selection)
        from ..error_budgets import describe as describe_budget
        for budget in report["graph"].get("error_budgets", ()):
            for line in describe_budget(budget):
                yield "  " + line
        for node in report["graph"]["nodes"]:
            if timing := description(node):
                yield "  " + timing
            yield f'  L{node["span"]["line"]}  {node["name"]}  {node["operation"]}'
            if node["roles"]:
                yield "    roles " + ", ".join(node["roles"])
            if node["requires"]:
                yield "    open " + ", ".join(node["requires"])
    if premises := report.get("proof_premises"):
        yield "Host premise selection only. No theorem has been checked."
        if first := premises["first_unmet"]:
            yield "  First unmet premise " + first["premise"] + ". " + first["remedy"]
            yield "  Unavailable conclusions " + ", ".join(premises["lost_conclusions"])
        for row in premises["arguments"]:
            yield "  " + row["theorem"] + "  " + row["route"]
    if "contract" in report:
        if "proposal_control" in report["contract"]:
            control = report["contract"]["proposal_control"]
            yield "Proposal policy  "+control["procedure"]+"  (type checked only)"
            yield "Editable prediction switch  "+report["contract"]["charter"]["edit"]
        contract = report["contract"]
        for original in ([contract["standard_source"]] if "standard_source" in contract
                         else contract.get("standard_sources", [])):
            yield f"Shared equations  {original['module']}@{original['version']}  {original['source_sha256']}"
            yield original["source"].rstrip()
        if "decision_rule" in contract:
            yield "Evidence rule  "+contract["decision_rule"]
        if "checkpoints" in contract:
            for group in report.get("access_order", ()):
                yield "New files for "+group["phase"]+" in read order  "+", ".join(group["files"])
            for row in contract["checkpoints"]:
                yield ("Open "+", ".join(row["opens"])+" after matching the previous issue. Check "
                       +row["guard"]+" and freeze "+row["binding"]+".")
            yield "Final comparison opens "+", ".join(contract["final_observations"])
        for group in ("inputs", "observations", "records"):
            for name, original in report["contract"].get(group, {}).items():
                if "types" in original:
                    clock = (f", {original['available']} <= {original['cutoff']}"
                             if "available" in original else "")
                    yield (f"  {group} {name} from {original['file']} as {original['types'][0]['kind']}"
                           f" (up to {original['maximum']} values{clock})")
        for key, value in report["contract"]["options"].items():
            yield f'  {key} = {value} (default {report["contract"]["defaults"][key]})'
    for key,node in report["nodes"].items():
        yield f'  L{node["span"]["line"]}  {key}  {node["kind"]}'
        if node["dependencies"]:
            yield "    uses "+", ".join(node["dependencies"])
    for key in ("input_sites", "method_sites", "obligations", "proof_requests", "propagation", "open"):
        if key in report:
            yield key+"  "+", ".join(report[key])
    yield "Unsupported process  "+report["extension"]["task"]+" · "+report["extension"]["register"]
    if "change" in report:
        if evidence := report["change"].get("evidence_impact"):
            yield (f'{evidence["review_units"]} definitions to revisit, '
                   f'{evidence["reusable_definitions"]} definitions retained. No receipts transferred.')
            for row in evidence["nodes"]:
                if row["action"] == "REUSE_DEFINITION":
                    continue
                cause = "requires " + row["via"] if row["via"] else ", ".join(row["reasons"])
                yield f'  {row["action"]}  {row["address"]}  {cause}'
        if "graph" in report["change"]:
            impact = report["change"]["graph"]
            yield "Changed graph nodes  " + ", ".join(impact["changed"])
            if impact["removed"]:
                yield "Removed graph nodes  " + ", ".join(impact["removed"])
        if report["change"].get("proposal_policy_changed"):
            yield "Proposal policy changed. Reissue predictions and readopt the comparison."
        if report["change"].get("module_sources_changed"):
            yield "Module originals changed. Reopen prior receipts and adopt the revised comparison."
        yield "Revisit  "+", ".join(report["change"]["stale"])
        yield "Changed study fields  "+", ".join(report["change"]["changed_contract"])
