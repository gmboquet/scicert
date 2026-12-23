"""Check and lower the versioned flood-study declaration graph."""

from dataclasses import replace

from scicert.core.language_types import (
    FORMAL_AUTHORITY, assumption_set_type, claim_target_type, evidence_type, proposition_type,
)

from .ast import LanguageError, Node
from .checker import Checker, Symbol
from .types import STRING, Type, array_type, nominal_arguments, quantity_type


PROFILE = "flood-study-interface/v1"
EXECUTION = "checked-linked-flood-study-ast/1"
ROOT = ("examples.flood_study", "1.0")
PROVIDER = ("scicert.hydrology", "1.0")
PRELUDE = frozenset(("Dataset", "SolverMethod", "ValidationProtocol"))
BLOCKS = frozenset(("assurance", "dataset", "observation", "model", "experiment", "validation", "claim", "study"))


def _fail(message, node):
    raise LanguageError("FLOOD_STUDY_INTERFACE", message, node.span)


def _fields(nodes, names, owner, *, kind="property"):
    fields = {}
    for node in nodes:
        if node.kind != kind or node["name"] in fields:
            _fail("Expected distinct named members of the flood interface", node)
        fields[node["name"]] = node["value"]
    if fields.keys() != names:
        missing = sorted(names - fields.keys())
        unknown = sorted(fields.keys() - names)
        _fail(f"Flood interface fields differ. Missing {missing}. Unknown {unknown}.", owner)
    return fields


def _record(**fields):
    return Type("Record", (tuple(fields.items()),))


def _named(node, name):
    return node.kind == "name" and node["name"] == name


def _member_of(node, owner, member):
    return node.kind == "field" and node["name"] == member and _named(node["value"], owner)


def _text(node, value):
    return node.kind == "string" and node["value"] == value


def _annotation(node, prelude):
    if node.kind != "type":
        return node
    args = tuple(_annotation(arg, prelude) if isinstance(arg, Node) else arg for arg in node["args"])
    return Node("type", {"name": prelude.get(node["name"], node["name"]), "args": args}, node.span)


def _evidence_port(kind):
    statement = proposition_type(PROFILE, kind)
    assumptions = assumption_set_type((proposition_type(PROFILE, "adopted target and method premises"),))
    return evidence_type(claim_target_type(statement, assumptions), FORMAL_AUTHORITY)


def _render_type(value, written):
    if value.name == "Array":
        return f"Array<{_render_type(value.args[0], written)}>"
    if value.name == "Quantity":
        dimensions = value.args[0]
        unit = "*".join(base if exp == 1 else f"{base}^{exp}"
                        for base, exp in zip(("m", "kg", "s", "A", "K", "mol", "cd"), dimensions, strict=True)
                        if exp)
        return f'Quantity<"{unit or "1"}">'
    if value.name == "Function":
        parameters, result, _, _ = value.args
        return f'({", ".join(_render_type(item, written) for item in parameters)}) -> {_render_type(result, written)}'
    if value.name == "Record":
        return "{" + ", ".join(f"{k}: {_render_type(v, written)}" for k, v in value.args[0]) + "}"
    label = written.get(value.name, value.name)
    if label.endswith(".Dataset"):
        row_type, = nominal_arguments(value)
        return f"{label}<{_render_type(row_type, written)}>"
    if value.name in ("Proposition", "AssumptionSet", "ClaimTarget", "Evidence"):
        return str(value)
    return label


def _check_interface(resolution, *, bindings=None):
    root = resolution.root
    if (root.name, root.version) != ROOT or not any(n.kind == "import" and
        (n["name"], n["version"]) == PROVIDER for n in root.declarations):
        return None

    provider_rows = {row["original_name"]: row for row in resolution.lock["symbols"]
                     if (row["module"], row["version"]) == PROVIDER}
    provider = {name: row["linked_name"] for name, row in provider_rows.items()}
    root_inputs = {node["name"] for node in root.declarations if node.kind == "input"}
    for node in root.declarations:
        if node.kind in ("record", "enum", "type_alias") and node["name"] in PRELUDE:
            _fail("A source declaration shadows a selected flood interface type", node)
    scientific = [node for node in resolution.module.declarations if node.kind == "scientific"]
    anchor = scientific[0] if scientific else root.declarations[0]
    functions = ("shallow_water", "depth_at_gauge", "run_study_experiment", "compare_study_experiment",
                 "study_procedure", "observed_skill_decision")
    required = {**dict.fromkeys(PRELUDE | {"RainRecord", "DepthRecord"}, "record"),
                **dict.fromkeys(functions, "function")}
    if any(provider_rows.get(name, {}).get("kind") != kind for name, kind in required.items()):
        _fail("Selected hydrology original lacks the declared study inputs or functions", anchor)
    aliases = {name: provider[name] for name in PRELUDE}
    pure = []
    for node in resolution.module.declarations:
        if node.kind == "scientific":
            continue
        if node.kind == "input" and node["name"] in root_inputs:
            node = Node("input", {**node.fields, "type": _annotation(node["type"], aliases)}, node.span)
        pure.append(node)
    checker = Checker(replace(resolution.module, declarations=tuple(pure)), bindings=bindings)
    checked = checker.run()

    def nominal(name, *params):
        if name not in provider:
            _fail(f"Selected hydrology original lacks {name}", anchor)
        return checker.resolve_type(Node("type", {"name": provider[name], "args": params}, anchor.span))

    rain_type = Node("type", {"name": provider["RainRecord"], "args": ()}, anchor.span)
    gauge_type = Node("type", {"name": provider["DepthRecord"], "args": ()}, anchor.span)
    rain = nominal("Dataset", rain_type)
    gauges = nominal("Dataset", gauge_type)
    expected_dataset = {"original": STRING, "role": nominal("DatasetRole"), "clock": STRING, "lineage_original": STRING}
    for dataset, row in ((rain, nominal("RainRecord")), (gauges, nominal("DepthRecord"))):
        if dict(checker.record_fields(dataset)) != {**expected_dataset, "rows": array_type(row)}:
            _fail("Selected Dataset must retain its typed rows, role, clock and lineage", anchor)
    protocol = nominal("ValidationProtocol")
    ports = dict(checker.record_fields(protocol))
    gauge_operator = checked.binding_types.get(provider.get("depth_at_gauge"))
    if gauge_operator is None or gauge_operator.name != "Function":
        _fail("Selected hydrology original lacks the gauge operator signature", anchor)
    parameters, target, effects, _ = gauge_operator.args
    if parameters != (nominal("ModelDepth"), nominal("GaugeSupport")) or target != nominal("GaugeProjection") or effects != ("pure",):
        _fail("Expected a pure model-depth to gauge-support operator", anchor)
    selected_types = {
        "original": STRING, "intended_use": nominal("IntendedUse"), "phenomena": nominal("EvidenceSelection"),
        "validation_hierarchy": array_type(nominal("HierarchyEntry")),
        "code_verification": nominal("EvidenceSelection"), "solution_verification": nominal("EvidenceSelection"),
        "uncertainty_contract": nominal("UncertaintyContract"), "qualification_policy": nominal("QualificationPolicy"),
        "layer_applicability": nominal("LayerApplicability"), "verification_coverage": array_type(nominal("AspectSelection")),
        "clock": STRING, "measurement_errors": nominal("MeasurementErrors"), "forecast_interval": nominal("TimeInterval"),
        "forcing_law": nominal("ForcingLaw"), "sampling": nominal("SamplingPlan"), "failure_policy": nominal("FailurePolicy"),
        "resource_limits": nominal("ResourceLimits"), "numerical_tolerance": quantity_type((1, 0, 0, 0, 0, 0, 0)),
        "coverage_statement": nominal("CoverageStatementSelection"), "risk_budget": nominal("RiskBudget"),
    }
    if ports != selected_types:
        _fail("Selected validation protocol differs from the declared flood port signatures", anchor)
    protocol_inputs = [name for name, value in checked.input_types.items() if name in root_inputs and value == protocol]
    if len(protocol_inputs) != 1:
        _fail("Select exactly one declared ValidationProtocol for this study", anchor)
    protocol_name = protocol_inputs[0]

    experiment_result = nominal("StudyExperiment")
    validation = nominal("StudyValidationOutcome")
    reference = nominal("ReferenceForecast")
    solver = nominal("SolverMethod")
    boundaries = nominal("BoundaryConditions")
    opening = nominal("State")
    shallow_water = nominal("ShallowWater")
    execution_signatures = {
        "run_study_experiment": ((shallow_water, solver, opening, rain, boundaries, protocol), experiment_result),
        "compare_study_experiment": ((experiment_result, gauges, reference, protocol), validation),
        "study_procedure": ((experiment_result,), nominal("StudyProcedureOutcome")),
        "observed_skill_decision": ((validation, protocol), nominal("ObservedSkillDecision")),
    }
    for name, (parameters, result) in execution_signatures.items():
        signature = checked.binding_types[provider[name]]
        if signature.name != "Function" or signature.args[:3] != (parameters, result, ("pure",)):
            _fail(f"Expected the declared pure flood execution signature for {name}", anchor)

    model_depth = Type("FloodDepthTarget")
    ensemble = nominal("DepthEnsemble")
    procedure = nominal("ForecastProcedure")
    model = _record(definition=shallow_water, depth=model_depth)
    experiment = _record(depth=ensemble, procedure=procedure, error_certificate=_evidence_port("numerical depth bound"),
                         statistical_certificate=_evidence_port("forecast procedure coverage"))
    observation = _record(source=gauges, operator=gauge_operator, errors=ports["measurement_errors"], role=STRING)
    assurance_fields = {
        "use": ports["intended_use"], "phenomena": ports["phenomena"], "hierarchy": ports["validation_hierarchy"],
        "code": ports["code_verification"], "solution": ports["solution_verification"], "validation": protocol,
        "uncertainty": ports["uncertainty_contract"], "adequacy": ports["qualification_policy"],
        "applicability": ports["layer_applicability"], "coverage": ports["verification_coverage"],
    }
    schemas = {
        "assurance": assurance_fields,
        "dataset": {"source": rain, "schema": nominal("RainRecord"), "role": STRING, "clock": STRING},
        "observation": dict(observation.args[0]),
        "model": {"definition": shallow_water},
        "experiment": {
            "model": model, "solver": solver, "inputs": _record(rain=rain, boundaries=boundaries),
            "initial": opening, "interval": ports["forecast_interval"], "target": model_depth,
            "uncertainty": ports["forcing_law"], "sampling": ports["sampling"], "failure": ports["failure_policy"],
            "resources": ports["resource_limits"],
        },
        "validation": {"prediction": ensemble, "observation": observation, "reference": reference, "protocol": protocol},
        "study": {"assurance": _record(**assurance_fields), "use": ports["intended_use"], "report": STRING},
    }
    claims = {
        "numerical": {"subject": experiment, "target": model_depth, "bound": ports["numerical_tolerance"],
                      "evidence": dict(experiment.args[0])["error_certificate"]},
        "statistical": {"subject": experiment, "procedure": procedure, "law": ports["forcing_law"],
                        "statement": ports["coverage_statement"], "risk": ports["risk_budget"],
                        "evidence": dict(experiment.args[0])["statistical_certificate"]},
        "empirical": {"subject": validation, "protocol": protocol},
    }
    exports = {"assurance": _record(**assurance_fields), "dataset": rain, "observation": observation,
               "model": model, "experiment": experiment, "validation": validation,
               "claim": Type("FloodClaim"), "study": Type("FloodStudy")}
    categories = {name: [] for name in BLOCKS}
    env = dict(checker.environment)
    for node in scientific:
        category = node["category"]
        if category not in categories or node["name"] in env:
            _fail("Unknown or shadowed scientific declaration in the flood profile", node)
        categories[category].append(node["name"])
        env[node["name"]] = Symbol(exports[category])
    if any(len(names) != (3 if category == "claim" else 1) for category, names in categories.items()):
        _fail("Expected one declaration per flood role and all three distinct claims", anchor)

    model_name, = categories["model"]
    experiment_name, = categories["experiment"]
    validation_name, = categories["validation"]
    observation_name, = categories["observation"]
    data_name, = categories["dataset"]
    assurance_name, = categories["assurance"]
    checked_rows = {}
    graph = {}
    claim_names = {}
    protocol_links = {
        "assurance": {
            "use": "intended_use", "phenomena": "phenomena", "hierarchy": "validation_hierarchy",
            "code": "code_verification", "solution": "solution_verification", "uncertainty": "uncertainty_contract",
            "adequacy": "qualification_policy", "applicability": "layer_applicability", "coverage": "verification_coverage",
        },
        "dataset": {"clock": "clock"},
        "observation": {"errors": "measurement_errors"},
        "experiment": {"interval": "forecast_interval", "uncertainty": "forcing_law", "sampling": "sampling",
                       "failure": "failure_policy", "resources": "resource_limits"},
        "study": {"use": "intended_use"},
        "numerical": {"bound": "numerical_tolerance"},
        "statistical": {"law": "forcing_law", "statement": "coverage_statement", "risk": "risk_budget"},
    }
    written = {value: f"{PROVIDER[0]}@{PROVIDER[1]}.{key}" for key, value in provider.items()}

    def render(value):
        return _render_type(value, written)

    def need(value, expected):
        checker.need(checker.expr(value, env, expected=expected), expected, value)

    for node in scientific:
        category = node["category"]
        kind = None
        if category == "claim":
            kinds = [row["value"] for row in node["members"] if row.kind == "property" and row["name"] == "kind"]
            if len(kinds) != 1 or kinds[0].kind != "string" or kinds[0]["value"] not in claims:
                _fail("Select a named numerical, statistical or empirical claim", node)
            kind = kinds[0]["value"]
            if kind in claim_names:
                _fail(f"Duplicate {kind} claim", node)
            claim_names[kind] = node["name"]
            schema = {**claims[kind], "kind": STRING}
        else:
            schema = schemas[category]
        special = {"execute", "claims"} if category == "study" else set()
        fields = _fields(node["members"], schema.keys() | special, node)
        for field, expected in schema.items():
            value = fields[field]
            if category == "dataset" and field == "schema":
                if not _named(value, provider["RainRecord"]):
                    _fail("The forcing row schema must name the selected RainRecord", value)
            elif category == "experiment" and field == "inputs":
                if value.kind != "record_value":
                    _fail("The experiment must expose named rain and boundary inputs", value)
                members = _fields(value["members"], dict(expected.args[0]).keys(), value)
                for role, member in members.items():
                    need(member, dict(expected.args[0])[role])
                if not _named(members["rain"], data_name):
                    _fail("The experiment must select its declared forcing dataset", members["rain"])
            else:
                need(value, expected)
        for field, port in protocol_links.get(kind or category, {}).items():
            if not _member_of(fields[field], protocol_name, port):
                _fail(f"Bind {field} to the selected protocol's {port} port", fields[field])
        if category in ("assurance", "validation") or kind == "empirical":
            protocol_field = "validation" if category == "assurance" else "protocol"
            if not _named(fields[protocol_field], protocol_name):
                _fail("Use the selected study ValidationProtocol", fields[protocol_field])
        if category in ("dataset", "observation") and not _text(fields["role"], "forcing" if category == "dataset" else "confirmation"):
            _fail("The source must declare the exact forcing or confirmation role", fields["role"])
        if category == "model" and (fields["definition"].kind != "call" or
                not _named(fields["definition"]["callee"], provider["shallow_water"])):
            _fail("The model definition must use the selected shallow-water constructor", fields["definition"])
        if category == "observation" and not _named(fields["operator"], provider["depth_at_gauge"]):
            _fail("Use the declared model-to-gauge observation operator", fields["operator"])
        if category == "experiment" and not (_named(fields["model"], model_name)
                and _member_of(fields["target"], model_name, "depth")):
            _fail("Use the depth target from the selected flood model", node)
        if category == "validation" and not (_member_of(fields["prediction"], experiment_name, "depth")
                and _named(fields["observation"], observation_name)):
            _fail("Compare the declared experiment prediction and held observation", node)
        if category == "claim":
            subject = validation_name if kind == "empirical" else experiment_name
            if not _named(fields["subject"], subject):
                _fail(f"Use the declared {kind} claim subject", fields["subject"])
            if kind == "numerical" and not (_member_of(fields["target"], model_name, "depth")
                    and _member_of(fields["evidence"], experiment_name, "error_certificate")):
                _fail("Retain the model depth target and numerical evidence port", node)
            if kind == "statistical" and not (_member_of(fields["procedure"], experiment_name, "procedure")
                    and _member_of(fields["evidence"], experiment_name, "statistical_certificate")):
                _fail("Retain the declared procedure and matching statistical evidence port", node)
        checked_rows[node["name"]] = {field: render(value) for field, value in schema.items()}
        graph[kind or category] = node, fields
        if special:
            if not _named(fields["assurance"], assurance_name):
                _fail("The study must select its declared assurance plan", fields["assurance"])
            for field, expected in (("execute", categories["experiment"] + categories["validation"]),
                                    ("claims", categories["claim"])):
                value = fields[field]
                if value.kind != "array" or any(item.kind != "name" for item in value["items"]):
                    _fail(f"The study must use declared names for {field}", value)
                actual = [item["name"] for item in value["items"]]
                matched = actual == expected if field == "execute" else (
                    len(actual) == len(expected) and set(actual) == set(expected)
                )
                if not matched:
                    _fail(f"The study must select its declared {field} roster", value)
                checked_rows[node["name"]][field] = ", ".join(actual)

    claim_types = {}
    for kind in ("numerical", "statistical"):
        evidence = claims[kind]["evidence"]
        proposition, assumptions = evidence.args[0].args
        claim_types[claim_names[kind]] = {
            "kind": kind,
            "proposition": proposition.export(),
            "assumptions": assumptions.export(),
            "evidence": evidence.export(),
        }
    provider_module, = (row for row in resolution.lock["modules"] if (row["name"], row["version"]) == PROVIDER)
    interface = {
        "profile": PROFILE,
        "provider_sha256": provider_module["source_sha256"],
        "constructors": {key: render(checked.binding_types[provider[key]])
                         for key in functions},
        "inputs": {name: render(value) for name, value in checked.input_types.items() if name in root_inputs},
        "protocol": {name: render(value) for name, value in ports.items()},
        "blocks": checked_rows,
        "outputs": {name: {port: render(typ) for port, typ in value.args[0]}
                    for name, value in ((model_name, model), (experiment_name, experiment))},
        "claim_types": claim_types,
        "protocol_records": {
            field: {name: render(typ) for name, typ in checker.record_fields(ports[field])}
            for field in ("qualification_policy", "coverage_statement", "risk_budget")
        },
    }
    return interface, checked.module.declarations, provider, graph


def review_interface(resolution):
    """Type-check the original declarations for public source review."""
    admitted = _check_interface(resolution)
    return None if admitted is None else admitted[0]


def lower_study(resolution, *, bindings=None):
    """Lower the checked graph using expressions from the original linked declarations."""
    admitted = _check_interface(resolution, bindings=bindings)
    if admitted is None:
        return None
    interface, pure, provider, graph = admitted

    def bind(category, value):
        declaration, _ = graph[category]
        return Node("let", {"name": declaration["name"], "type": None, "value": value}, declaration.span)

    def call(category, function, *values):
        declaration, _ = graph[category]
        callee = Node("name", {"name": provider[function]}, declaration.span)
        arguments = tuple(Node("argument", {"value": value, "name": None}, value.span) for value in values)
        return Node("call", {"callee": callee, "arguments": arguments}, declaration.span)

    def record(category, values):
        declaration, _ = graph[category]
        members = tuple(Node("property", {"name": name, "value": value}, value.span)
                        for name, value in values.items())
        return Node("record_value", {"members": members}, declaration.span)

    def member(value, name):
        return Node("field", {"value": value, "name": name}, value.span)

    def literal(value, source):
        return Node("string", {"value": value}, source.span)

    _, assurance = graph["assurance"]
    _, dataset = graph["dataset"]
    _, observation = graph["observation"]
    _, model = graph["model"]
    experiment, experiment_fields = graph["experiment"]
    inputs = experiment_fields["inputs"]
    forcing = _fields(inputs["members"], {"rain", "boundaries"}, inputs)
    solve = call("experiment", "run_study_experiment", experiment_fields["model"], experiment_fields["solver"],
                 experiment_fields["initial"], forcing["rain"], forcing["boundaries"], assurance["validation"])
    validation, fields = graph["validation"]
    compare = call("validation", "compare_study_experiment", fields["prediction"]["value"], fields["observation"],
                   fields["reference"], fields["protocol"])
    _, numerical = graph["numerical"]
    model_ref = numerical["target"]["value"]
    solver_ref = numerical["subject"]
    bound_request = record("numerical", {
        "bound": numerical["bound"],
        "norm": literal("absolute-terminal-depth-error", numerical["target"]),
        "gauge": member(assurance["use"], "gauge"),
        "domain": member(model_ref, "domain"),
        "interval": experiment_fields["interval"],
        "terrain_original": member(member(model_ref, "terrain"), "original"),
        "roughness_original": member(member(model_ref, "roughness"), "original"),
        "boundary_original": member(solver_ref, "boundary_original"),
        "solver_original": member(solver_ref, "solver_original"),
        "initial_original": member(experiment_fields["initial"], "original"),
        "forcing_original": member(forcing["rain"], "original"),
        "evidence_status": literal("OPEN", numerical["evidence"]),
    })
    _, statistical = graph["statistical"]
    coverage_request = record("statistical", {
        "procedure": call("statistical", "study_procedure", statistical["procedure"]["value"]),
        "law": statistical["law"],
        "statement": statistical["statement"],
        "risk": statistical["risk"],
        "evidence_status": literal("OPEN", statistical["evidence"]),
    })
    _, empirical = graph["empirical"]
    skill = call("empirical", "observed_skill_decision", empirical["subject"], empirical["protocol"])
    study, fields = graph["study"]
    claim_refs = fields["claims"]["items"]
    claims = tuple(literal(claim["name"], claim) for claim in claim_refs)
    executed_experiment, executed_validation = fields["execute"]["items"]
    result = record("study", {
        "assurance": fields["assurance"],
        "experiment": executed_experiment,
        "validation": executed_validation,
        "claims": Node("array", {"items": claims}, fields["claims"].span),
        "claim_results": record("study", {claim["name"]: claim for claim in claim_refs}),
        "use": fields["use"],
        "report": fields["report"],
    })
    interface["execution"] = {
        "study_binding": study["name"],
        "experiment_binding": experiment["name"],
        "validation_binding": validation["name"],
        "input_nominal_names": {
            f"{PROVIDER[0]}@{PROVIDER[1]}.{row['original_name']}": row["linked_name"]
            for row in resolution.lock["symbols"]
            if (row["module"], row["version"]) == PROVIDER and row["kind"] in ("record", "enum")
        },
        "claim_obligations": [{"claim": claim["name"], "status": "OPEN"} for claim in fields["claims"]["items"]],
    }
    return pure + (
        bind("assurance", record("assurance", assurance)),
        bind("dataset", dataset["source"]),
        bind("observation", observation["source"]),
        bind("model", model["definition"]),
        bind("experiment", solve),
        bind("validation", compare),
        bind("numerical", bound_request),
        bind("statistical", coverage_request),
        bind("empirical", skill),
        bind("study", result),
    ), interface


def link_input_nominals(value, names):
    """Translate exact nominal value tags using a checked source/runtime name map."""
    def descriptor(part):
        if isinstance(part, dict):
            return {"name": names.get(part["name"], part["name"]), "arguments": descriptor(part["arguments"])}
        if isinstance(part, list):
            return [descriptor(item) for item in part]
        return part

    def visit(encoded):
        kind = encoded["kind"]
        if kind == "array":
            return {**encoded, "items": [visit(item) for item in encoded["items"]]}
        if kind not in ("enum", "record"):
            return encoded
        result = dict(encoded)
        if "type" in encoded:
            result["type"] = names.get(encoded["type"], encoded["type"])
        if "type_arguments" in encoded:
            result["type_arguments"] = descriptor(encoded["type_arguments"])
        if kind == "record":
            result["fields"] = {name: visit(item) for name, item in encoded["fields"].items()}
        else:
            result["values"] = [visit(item) for item in encoded["values"]]
        return result

    return visit(value)
