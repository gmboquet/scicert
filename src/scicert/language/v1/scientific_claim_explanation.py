"""Explain source-bound scientific failures without acquiring or scoring data."""

from collections import defaultdict

from .ast import LanguageError
from .compiler import compile_source, digest, validate_compilation
from .modules import resolve, validate_resolution
from .scientific_study_graph import FORMAT as GRAPH

FORMAT = "scicert-scientific-claim-explanation/1"

_DISCRIMINATORS = {
    "integration": "Repeat the same observable on its frozen inputs with a justified time-discretization bound.",
    "iteration": "Recover a checked solve residual and inverse error bound on the same branch.",
    "roundoff": "Bind the arithmetic error to the executed precision and trace.",
    "spatial": "Compare nested spatial supports with conservative transfer and an applicable spatial error bound.",
    "within_step_projection": "Verify the within-step projection on every piece of the original sampling kernel.",
    "publication": "Reconstruct the outward enclosure under the declared publication rule.",
    "decoding": "Reopen the exact source representation and bound the decoder and aggregation image.",
    "forcing": "Recover authenticated forcing available by the cutoff and propagate its joint support.",
    "initial": "Measure or independently enclose the opening state at the declared clock and footprint.",
    "boundary": "Resolve the physical boundary mode and compare independent interface observations on the same support.",
    "parameter": "Admit identifiable parameter combinations and propagate their joint uncertainty.",
    "reduction": "Compare against an independently supported model or observations that can resolve neglected processes.",
    "closure": "Use independent measurements that distinguish the proposed constitutive relationships.",
    "instrument": "Reopen independent readings and justify the instrument response and calibration on their support.",
    "threshold": "Bind the decision threshold, units and policy to the forecast opportunity.",
}
_DEEPER = {"claim", "requirement", "question_decision", "submission", "validation"}


def _walk(starts, edges):
    reached = set(starts)
    pending = list(reached)
    while pending:
        for item in edges[pending.pop()]:
            if item not in reached:
                reached.add(item)
                pending.append(item)
    return reached


def _sites(row, field):
    return [site for site in row["reference_sites"] if site["field"] == field]


def _entry(row, code, discriminator, *, support=None, evidence=None, at=None, status="OPEN"):
    return {"operation": row["identity"], "code": code, "status": status, "discriminator": discriminator,
            "support": support, "evidence": evidence, "at": at}


def _findings(row):
    kind = row["category"]
    if kind == "dataset":
        material = row.get("source_contract")
        return [_entry(row, reason, "Authenticate the exact original and its independent receipt at the required clock.",
                       support=row["dataset"].get("measurement"), evidence=None if material is None else material["original"])
                for reason in row["provenance"]["reasons"]]
    if kind == "assurance":
        return [_entry(row, item["estimate"]["status"],
                       "Reconstruct the named operation and check its bound under the declared regime and support.",
                       support=item["support"], evidence=item["identity"], at=item["at"])
                for item in row["method"]["work"]["requests"] if item["estimate"]["status"].startswith("OPEN")]
    if kind == "observation":
        return [_entry(row, "OPEN_INSTRUMENT_APPLICABILITY", _DISCRIMINATORS["instrument"],
                       support=row["observation"]["measurement"])]
    if kind == "validation":
        item = row["comparison"]
        return [_entry(row, item["observable"]["adoption"], _DISCRIMINATORS["instrument"],
                       support=item["observable"]["reference_support"], at=item["at"])]
    if kind == "experiment":
        item = row["experiment"]
        open_inputs = [_entry(row, "OPEN_INPUT_BINDING", _DISCRIMINATORS["forcing"], evidence=port)
                       for port in item["unresolved_ports"]]
        if row["availability"]["status"] != "AVAILABLE":
            open_inputs.append(_entry(row, "OPEN_FORECAST_AVAILABILITY",
                                      "Bind every necessary forecast input and the execution to the declared issue cutoff.",
                                      support={"cutoff_utc_s": row["availability"]["cutoff_utc_s"]}))
        return open_inputs
    if kind == "inference":
        return [_entry(row, "OPEN_INFERENCE_CUSTODY",
                       "Adopt the fit-only population, the feasible family and an independently held confirmation design.",
                       evidence=next((row[key]["identity"] for key in ("regional_inverse", "layered_shapes", "shape")
                                      if key in row), None))]
    if kind == "claim":
        return [_entry(row, "OPEN_CLAIM_ADOPTION",
                       "Establish the stated proposition for the selected observable and declared decision scope.")]
    return []


class _Explanation:
    def __init__(self, artifact):
        graph = artifact.get("scientific", {})
        if graph.get("format") != GRAPH:
            raise LanguageError("SCI_RSI_EXPLANATION_PROFILE", "Select a checked scientific study")
        self.artifact = artifact
        self.rows = {row["identity"]: row for row in graph["nodes"]}
        self.study = self.rows[graph["study"]]
        self.modules = {row["source_sha256"]: {"name": row["name"], "version": row["version"]}
                        for row in artifact["lock"]["modules"]}
        self.vertices, self.dependencies, self.dependants = {}, defaultdict(set), defaultdict(set)
        self.edges = []
        self.claims = {self.rows[site["producer"]]["name"]: site["producer"] for site in _sites(self.study, "claims")}
        scope = defaultdict(set, {key: {edge["identity"] for edge in row["dependencies"]}
                                  for key, row in self.rows.items()})
        enrolled = _walk((self.study["identity"],), scope)
        for row in graph["nodes"]:
            if row["identity"] not in enrolled or row is self.study:
                continue
            key = row["identity"]
            findings = _findings(row)
            gate = self.study.get("method_gate", {})
            if row["category"] == "claim" and row["name"] in gate.get("blocked", ()):
                findings.append(_entry(row, gate["status"], "Adopt an applicable method under the declared selection rule.",
                                       evidence=gate["selection"]))
            for item in findings:
                item["location"] = self.location(row, item.pop("at"))
            details = {}
            if row["category"] == "claim":
                target, = _sites(row, "target")
                details = {"target": {**target, "location": self.location(row, target["at"])},
                           "proposition": row["proposition"]}
            self.add(key, row["name"], row["category"], self.location(row), findings=findings, **details)
            producers = set()
            for site in row["reference_sites"]:
                producer = site["producer"]
                self.edge(key, producer, site["field"], self.location(row, site["at"]), site["select"])
                producers.add(producer)
            for edge in row["dependencies"]:
                if edge["identity"] not in producers:
                    self.edge(key, edge["identity"], "dependency", self.location(row, edge["at"]))
        self.requirements = {}
        self._requirements()
        self._proof_obligations()

    def location(self, row, span=None):
        origin = row["origin"]
        source = origin["source_sha256"]
        return {"source_sha256": source, "module": self.modules[source], "span": span or origin["span"]}

    def add(self, key, name, kind, location, *, findings=None, **details):
        self.vertices[key] = {"identity": key, "name": name, "kind": kind, "location": location,
                              "findings": findings or [], **details}

    def edge(self, consumer, producer, relation, location, select=None):
        self.dependencies[consumer].add(producer)
        self.dependants[producer].add(consumer)
        self.edges.append({"consumer": consumer, "producer": producer, "relation": relation,
                           "location": location, "select": select or []})

    def _requirements(self):
        contract = self.study.get("requirements")
        if contract is None:
            return
        self.requirements = {name: digest({"contract": contract["contract"], "requirement": name})
                             for name in contract["order"]}
        for name, key in self.requirements.items():
            group = contract["groups"].get(name)
            claim = contract["claims"].get(name)
            at = group["at"] if group is not None else claim["at"]
            location = self.location(self.study, at)
            allocations = {label: item for label, item in contract["allocations"].items() if item["target"] == name}
            findings = [{"operation": key, "code": item["status"], "status": "REFUTED_ALLOCATION",
                         "discriminator": "Choose a feasible declared allocation or justify changed local and joint contributions.",
                         "support": contract["limits"][name], "evidence": label,
                         "location": self.location(self.study, item["at"])}
                        for label, item in allocations.items() if item["status"] == "INFEASIBLE_DECLARED_ALLOCATION"]
            self.add(key, name, "requirement", location, findings=findings,
                     rule=None if group is None else group["operator"], limits=contract["limits"].get(name),
                     allocations=allocations)
            if claim is not None:
                self.edge(key, claim["identity"], "leaf_claim", location)
            if group is not None:
                for child in group["members"]:
                    self.edge(key, self.requirements[child], "all_member" if group["operator"] == "all" else "any_alternative",
                              location)
            for child in contract["prerequisites"][name]:
                self.edge(key, self.requirements[child["node"]], "necessary_prerequisite",
                          self.location(self.study, child["at"]))
        key = digest({"contract": contract["contract"], "decision": contract["decision"]})
        at = self.location(self.study, contract["decision_at"])
        self.add(key, contract["decision"], "question_decision", at, question=contract["question"])
        self.edge(key, self.requirements[contract["ultimate"]], "ultimate_requirement", at)

    def _proof_obligations(self):
        for proof in self.study.get("proof_work", {}).get("obligations", ()):
            if not proof["status"].startswith(("OPEN", "PENDING")):
                continue
            subject = proof["subject"]
            owner = next((subject[role] for role in ("claim", "experiment", "method", "model", "system")
                          if role in subject and type(subject[role]) is str and subject[role] in self.vertices), None)
            if owner is None:
                continue
            row = self.rows[owner]
            span = subject.get("at")
            if isinstance(span, dict) and "span" in span:
                span = span["span"]
            finding = _entry(row, proof["status"], "Reopen the exact proof request and check its named premises.",
                             support=subject.get("support"), evidence=proof["identity"], at=span)
            finding["goal"] = proof["goal"]
            finding["premises"] = proof["formal_premises"]
            finding["empirical_assumptions"] = proof["empirical_assumptions"]
            finding["location"] = self.location(row, finding.pop("at"))
            self.vertices[owner]["findings"].append(finding)

    def select(self, query):
        if type(query) is not str or not query.strip():
            raise LanguageError("SCI_RSI_EXPLANATION_SUBJECT", "Name one enrolled claim or requirement")
        qualifier, _, value = query.partition(":")
        name = value if qualifier in {"claim", "requirement"} else query
        registries = {"claim": self.claims, "requirement": self.requirements}
        if qualifier in registries:
            registries = {qualifier: registries[qualifier]}
        exact = {key for roster in registries.values() for key in roster.values() if key == name}
        if not exact:
            # Leaf requirements and claims may share an authored name. The visible
            # claim is the default while requirement:name keeps its logical guards.
            for roster in registries.values():
                if name in roster:
                    return roster[name]
            raise LanguageError("SCI_RSI_EXPLANATION_SUBJECT", "Choose an enrolled claim or requirement name or identity")
        return next(iter(exact))

    def _claim_contexts(self, reached):
        observations, ports, experiments, validations, selected_outputs = set(), set(), set(), set(), set()
        for key in reached:
            row = self.rows.get(key)
            if row is None or row["category"] != "claim":
                continue
            for site in row["reference_sites"]:
                original = self.rows[site["producer"]]
                kind = original["category"]
                if kind == "observation":
                    observations.add(site["producer"])
                elif kind == "experiment":
                    if site["select"]:
                        selected_outputs.update(
                            (site["producer"], output["producer"]) for output in _sites(original, "observables")
                            if [self.rows[output["producer"]]["name"]] == site["select"]
                        )
                    else:
                        experiments.add(site["producer"])
                elif kind == "validation":
                    validations.add(site["producer"])
                elif kind == "model" and site["field"] == "target" and site["select"]:
                    ports.add((site["producer"], tuple(site["select"])))
        return observations, ports, experiments, validations, selected_outputs

    def comparisons(self, reached):
        observations, ports, experiments, explicit_validation, outputs = self._claim_contexts(reached)
        for key in self.vertices:
            row = self.rows.get(key)
            if row is not None and row["category"] == "observation" and any(
                (site["producer"], tuple(site["select"])) in ports for site in _sites(row, "target")
            ):
                observations.add(key)
        registered = {site["producer"] for site in _sites(self.study, "validation")}
        registered_predictions = {site["producer"] for site in _sites(self.study, "prediction")} | experiments
        registered_predictions.update(prediction for prediction, _ in outputs)
        registered_predictions.update(self.rows[key]["comparison"]["prediction"] for key in registered | explicit_validation)
        matched = defaultdict(list)
        for key in registered | explicit_validation:
            item = self.rows[key]["comparison"]
            pair = item["prediction"], item["operator"]
            if key in explicit_validation or pair in outputs or pair[1] in observations or pair[0] in experiments:
                matched[pair].append(key)
        for key in registered_predictions:
            for site in _sites(self.rows[key], "observables"):
                pair = key, site["producer"]
                if (pair in outputs or key in experiments or pair[1] in observations) and pair not in matched:
                    matched[pair] = [None]
        return [self._comparison(prediction, observation, validation)
                for (prediction, observation), roster in sorted(matched.items())
                for validation in sorted(roster, key=lambda key: key or "")]

    def _comparison(self, prediction, observation, validation):
        row = self.rows[observation]
        experiment = self.rows[prediction]
        operator = row["observation"]
        measurement = operator["measurement"] or {}
        budget = next((target for target in experiment["experiment"].get("uncertainty", {}).get("targets", ())
                       if target["observation"] == observation), None)
        reference = None if validation is None else self.rows[validation]["comparison"]
        original = None if reference is None else self.rows[reference["reference"]]
        observable = {} if reference is None else reference["observable"]
        reference_contract = {} if original is None else original["dataset"]
        material = {} if original is None else original.get("source_contract", {})
        location = self.location(row)
        refinement = _refinement(experiment["experiment"], observation)
        numeric = (budget or {}).get("numerical") or {}
        numerical = numeric.get("numerical_enclosure_si")
        if budget is None and len(refinement) == 1 and refinement[0]["levels"]:
            selected_level = refinement[0]["levels"][-1]
            if selected_level["status"] == "CONDITIONAL_SOURCE_MEAN_ENCLOSURE":
                numerical = selected_level["numerical_enclosure_si"]
        return {"prediction": prediction, "prediction_name": experiment["name"],
                "observation": observation, "observation_name": row["name"], "validation": validation,
                "location": location, "operator": measurement.get("method"),
                "unit": measurement.get("unit"), "predicted_support": measurement.get("support"),
                "predicted_sampling": measurement.get("sampling"), "reference": None if original is None else {
                    "dataset": original["identity"], "name": original["name"], "data_role": original["data_role"],
                    "location": self.location(original),
                    "source_contract": {k: material[k] for k in ("event", "validity", "publication", "version_available")
                                        if k in material},
                    "measurement": reference_contract["measurement"], "accuracy": observable["reference_accuracy"],
                    "adoption": observable["adoption"]},
                "comparison_support": None if reference is None else {
                    "phase": reference["phase"], "status": observable["status"], "map": reference["map"],
                    "location": self.location(self.rows[validation], reference["at"]),
                    "predicted_sampling": observable["predicted_sampling"], "reference_sampling": observable["reference_sampling"],
                    "metrology": observable.get("metrology"), "shared_calibration": observable.get("shared_calibration")},
                "uncertainty": budget, "refinement": refinement,
                "forecast_inputs": self._inputs(experiment), "numerical_threshold_margin_si": numeric.get("threshold_margin_si"),
                "intervals_si": {"conditional_numerical": numerical,
                    "authorized_input": None, "full_physical_prediction": None, "independent_observation": None,
                },
                "observed_gap": {"status": "OPEN_INDEPENDENT_MATCHED_EVIDENCE",
                                 "signed_bounds_si": None, "minimum_separation_si": None,
                                 "joint_feasibility": "UNESTABLISHED", "attribution": "UNRESOLVED"}}

    def _inputs(self, experiment):
        contract = experiment["experiment"]
        rows = []
        for binding in contract["inputs"]:
            row = self.rows[binding["dataset"]]
            declared = row["dataset"]
            rows.append({"dataset": row["identity"], "name": row["name"], "port": binding["port"],
                         "binding_status": binding["status"], "location": self.location(experiment, binding["at"]),
                         "original_declaration": self.location(row), "measurement": declared["measurement"],
                         "declared_uncertainty": declared["uncertainty"], "map": binding["mapping"]})
        return {"cutoff_utc_s": experiment["availability"]["cutoff_utc_s"], "bindings": rows,
                "nominal_only": contract["untyped_data"], "unresolved_ports": contract["unresolved_ports"]}

    def decisions(self, selected):
        affected = _walk((selected,), self.dependants) & self.vertices.keys()
        required = defaultdict(set)
        for edge in self.edges:
            if edge["relation"] != "any_alternative":
                required[edge["producer"]].add(edge["consumer"])
        necessary_paths = _walk((selected,), required)
        result = []
        for key in self.ordered(affected - {selected}):
            row = self.vertices[key]
            if row["kind"] not in _DEEPER:
                continue
            depends = _walk((key,), self.dependencies) & affected
            via = [edge for edge in self.edges if edge["consumer"] in depends and edge["producer"] in depends]
            result.append({"identity": key, "name": row["name"], "kind": row["kind"], "location": row["location"],
                           "via": via,
                           "relationship": "DECLARED_DEPENDENCY_PATH" if key in necessary_paths else "DECLARED_ALTERNATIVE_PATH",
                           "decision_outcome": "UNESTABLISHED"})
        return result

    def ordered(self, keys):
        return sorted(keys, key=lambda key: (self.vertices[key]["location"]["source_sha256"],
                                             self.vertices[key]["location"]["span"]["start"], key))

    def report(self, selected):
        reached = _walk((selected,), self.dependencies)
        relevant = self.ordered(reached)
        open_nodes = {key for key in reached if any(
            finding["status"] == "OPEN" for finding in self.vertices[key]["findings"]
        )}
        upstream = set().union(*(self.dependants[key] for key in open_nodes))
        frontier = self.ordered(open_nodes - _walk(upstream, self.dependants))
        comparisons = self.comparisons(reached)
        focus = self.vertices[selected]
        body = {"format": FORMAT, "compilation_identity": self.artifact["identity"],
                "source_sha256": self.study["origin"]["source_sha256"],
                "study": self.study["identity"], "module": self.location(self.study)["module"],
                "subject": focus, "status": "OPEN", "scope": "compiled_scientific_declarations",
                "first_unsupported_dependency": frontier[0] if frontier else None, "frontier": frontier,
                "nodes": [self.vertices[key] for key in relevant],
                "edges": [edge for edge in self.edges if edge["consumer"] in reached and edge["producer"] in reached],
                "affected_decisions": self.decisions(selected), "comparison_subjects": comparisons,
                "candidate_causes": _causes([self.vertices[key] for key in relevant], comparisons),
                "execution_authorized": False, "empirical_evidence_read": False}
        return {**body, "identity": digest(body)}


def _refinement(experiment, observed):
    items = []
    for series in experiment.get("refinement", {}).get("series", ()):
        subject, result = series["subject"], series["result"]
        selected = next((row for row in subject["outputs"] if row["observation"] == observed), None)
        if selected is None:
            continue
        levels = []
        for level in result["levels"]:
            val = level.get("outputs", {}).get(selected["identity"], {})
            levels.append({"settings": level["settings"], "status": val.get("status", level.get("status")),
                           "enclosure_si": val.get("enclosure_si"),
                           "numerical_enclosure_si": val.get("numerical_enclosure_si", val.get("enclosure_si")),
                           "error_terms_si": val.get("error_terms_si"), "reason": val.get("reason"),
                           "identity": level.get("identity")})
        items.append({"identity": subject["identity"], "axis": subject["axis"], "status": result["status"],
                      "observable_support": selected["support"], "threshold_si": selected["threshold_si"],
                      "levels": levels, "differences": result.get("per_output", {}).get(selected["identity"])})
    return items


def _causes(nodes, comparisons):
    causes = [finding for row in nodes for finding in row["findings"]]
    for item in comparisons:
        budget = item["uncertainty"]
        if budget is None:
            for category in ("integration", "forcing", "reduction", "instrument"):
                causes.append({"operation": item["prediction"], "comparison": item["validation"],
                               "observation": item["observation"], "code": category, "status": "OPEN_NO_DECLARED_BUDGET",
                               "support": item["predicted_support"], "unit": item["unit"], "bounds_si": None,
                               "dependence_group": None, "evidence": None, "location": item["location"],
                               "discriminator": _DISCRIMINATORS[category]})
            continue
        for term in budget["terms"]:
            category = term["category"]
            causes.append({"operation": item["prediction"], "comparison": item["validation"],
                           "observation": item["observation"], "code": category, "status": term["status"],
                           "support": term["support"], "unit": term["unit"], "bounds_si": term["bounds_si"],
                           "dependence_group": term["dependence_group"], "evidence": term["evidence"],
                           "location": item["location"], "discriminator": _DISCRIMINATORS.get(category)})
    return causes


def explain_scientific_claim(source, artifact, subject, *, dependencies=(), expected_lock=None):
    """Return one structured explanation using only validated source declarations."""
    dependencies = tuple(dependencies)
    if artifact is None:
        compiled = compile_source(source, dependencies, expected_lock=expected_lock)
    else:
        if expected_lock is not None:
            validate_resolution(resolve(source, dependencies), expected_lock)
        compiled = validate_compilation(source, artifact, dependencies)
    view = _Explanation(compiled)
    return view.report(view.select(subject))


def render_scientific_claim_explanation(report):
    """Render the same selected subject, frontier and decisions as the JSON view."""
    focus = report["subject"]
    rows = {row["identity"]: row for row in report["nodes"]}

    def location(item):
        where = item["location"]
        span = where["span"]
        return f'{where["module"]["name"]}:{span["line"]}:{span["column"]}'

    lines = [f'{focus["kind"]} {focus["name"]}  {report["status"]}',
             f'  {location(focus)}  {focus["identity"]}']
    for key in report["frontier"]:
        row = rows[key]
        lines.append(f'  Unsupported {row["name"]} at {location(row)}')
        for finding in row["findings"]:
            if finding["status"] == "OPEN":
                lines.extend((f'    {finding["code"]} at {location(finding)}', f'    {finding["discriminator"]}'))
    for item in report["comparison_subjects"]:
        unit = (item["unit"] or {}).get("expression", "SI")
        numeric = item["intervals_si"]["conditional_numerical"]
        band = " to ".join(numeric) if numeric else "open"
        lines.append(f'  Comparison {item["observation_name"]} at {location(item)}  numerical enclosure {band} ({unit} in SI)')
        lines.append(f'    Predicted support {_support(item["predicted_support"])}')
        reference = item["reference"]
        if reference is None:
            lines.append("    Independent reference open")
        else:
            measured = reference["measurement"] or {}
            accuracy = reference["accuracy"]
            lines.append(f'    Independent reference {reference["name"]} at {location(reference)}  {_support(measured.get("support"))}')
            corrections = accuracy["terms_si"] or {}
            bounds = ", ".join(f'{name} {" to ".join(term) if term is not None else "open"}'
                               for name, term in corrections.items())
            lines.append(f'    Declared measurement corrections {bounds or accuracy["status"]}')
        lines.append(f'    Authorized input interval open  cutoff {item["forecast_inputs"]["cutoff_utc_s"]}')
        lines.append(f'    Observed gap {item["observed_gap"]["status"]}')
    for row in report["nodes"]:
        for finding in row["findings"]:
            if finding["status"] == "REFUTED_ALLOCATION":
                lines.append(f'  Declared allocation {finding["evidence"]} is infeasible at {location(finding)}')
    for cause in report["candidate_causes"]:
        if cause.get("observation") and cause["bounds_si"] is None:
            lines.append(f'  Open {cause["code"]} at {location(cause)}  {cause["discriminator"]}')
    for item in report["affected_decisions"]:
        lines.append(f'  Affected {item["kind"]} {item["name"]} at {location(item)}  {item["relationship"]}')
    return "\n".join(lines)



def _support(raw):
    if raw is None:
        return "open"
    space = raw.get("space") or {}
    clock = raw.get("time") or {}
    bounds = clock.get("seconds", ())
    footprint = space.get("id", space.get("kind", "space open"))
    if bounds:
        return f'{footprint}, {clock.get("clock", "clock open")} {clock.get("epoch", "")} {" to ".join(bounds)} s'
    return f'{footprint}, clock {clock.get("clock", "open")}'
