"""Lower the scientific study profile to source-bound dependency records."""

from dataclasses import replace
from graphlib import CycleError

from scicert.campaign.scientific_provenance import (
    HELD as HELD_ROLES, ROLES as DATA_ROLES, ClockWindow, Provenance, declared, derive, eligibility,
)

from .ast import LanguageError, Node, export
from .checker import BUILTINS, Symbol
from .compiler import _typed_tree, digest
from .dependency_order import dependency_waves
from .modules import _Linker, _expression_path
from .questions import semantic_tree
from .scientific_archive_contract import lower_archive
from .scientific_contracts import (
    dataset_contract, experiment_contract, model_port_contracts, observation_contract, validation_contract,
)
from .scientific_exchange import lower_group
from .scientific_mesh_transfer import lower_mesh_transfer
from .scientific_requirements import compile_requirements
from .scientific_roles import forecast_cutoff, known_roles, source_contract
from .scientific_score_archive_contract import lower_score_archive
from .scientific_splits import lower_splits
from .scientific_support import annotation_unit, budget, label, need as _need
from .types import BOOL, compatible, quantity_type, unit_info


PROFILE = "scientific-rsi/1"
FORMAT = "scicert-scientific-study-graph/1"
# Define reserved graph references separately from language value expressions.
# The latter remain positioned and available to each operation's type checker.
_FIELDS = {
    "study": ("assurance question prediction validation claims revisions", "requirements splits"),
    "model": ("domain frame time initial boundary conserves transfers",
              "assumptions port_supports parameter_ranges boundary_transitions"),
    "coupling": ("models interfaces order", "iteration transfer_method"),
    "dataset": ("role source layout frame time partition uncertainty", "transforms chronology"),
    "observation": ("target operator footprint clock calibration error", "response censoring frame"),
    "claim": ("target predicate scope requires", "tolerance"),
    "inference": ("parameters data criterion method budget", "prior diagnostics domain regional"),
    "distribution": ("value family parameters support", "dependence"),
    "assurance": ("method model mesh step budget bounds", "refinement proofs boundary_handling boundary_characteristics boundary_guard_checks boundary_normal_forms coupling_exchange temporal"),
    "experiment": ("system inputs method observables schedule availability",
                   "inference policy alternatives archive mesh_transfer refinement uncertainty compartment"),
    "validation": ("prediction reference operator comparison partition custody", "discrepancy controls transform phase archive records"),
    "submission": ("kind parent change evidence hypothesis discriminator budget controls", "stop"),
}
_LINKS = {
    "study": {"question": "question", "prediction": "experiment", "validation": "*validation",
              "claims": "*claim", "revisions": "*submission"},
    "coupling": {"models": "*model"},
    "observation": {"target": "model coupling experiment", "calibration": "dataset"},
    "claim": {"target": "question model observation validation inference experiment",
              "requires": "*assurance validation claim"},
    "inference": {"data": "*dataset", "prior": "distribution", "domain": "model"},
    "assurance": {"model": "model coupling"},
    "experiment": {"system": "model coupling", "method": "assurance",
                   "observables": "*observation", "inference": "inference"},
    "validation": {"prediction": "experiment", "reference": "dataset",
                   "operator": "observation", "controls": "*experiment"},
    "submission": {"parent": "experiment", "evidence": "*claim validation assurance", "controls": "*experiment"},
}
_EFFECTS = {
    "dataset": ("read",),
    "assurance": ("solver",),
    "coupling": ("solver",),
    "experiment": ("read", "solver", "write"),
    "inference": ("read", "solver"),
    "validation": ("read",),
}


def selected_study(module):
    """Recognize an explicitly selected profile, leaving legacy studies alone."""
    studies = [
        block for block in module.declarations
        if block.kind == "scientific" and block["category"] == "study"
    ]
    for block in studies:
        for member in block["members"]:
            value = member.get("value")
            if member.get("name") == "assurance" and isinstance(value, Node) and value.kind == "string":
                name = value["value"]
                if name.startswith("scientific-rsi/"):
                    _need(len(studies) == 1 and name == PROFILE, "PROFILE",
                          "Select exactly one supported scientific study profile", value)
                    return block
    return None


def _properties(block):
    category = block["category"]
    _need(category in _FIELDS, "UNSUPPORTED", f"unsupported study declaration {category}", block)
    required, optional = map(str.split, _FIELDS[category])
    allowed = set(required) | set(optional)
    found = {}
    for member in block["members"]:
        if member.kind != "property":
            continue
        name = member["name"]
        _need(name in allowed and name not in found, "FIELD", f"unexpected or repeated field {name}", member)
        found[name] = member["value"]
    missing = set(required) - found.keys()
    _need(not missing, "FIELD", f"missing required fields: {', '.join(sorted(missing))}", block)
    return found


def _selector(node, declarations, allowed, *, field):
    path = _expression_path(node)
    _need(path is not None and path[0] in declarations, "REFERENCE", "select a declared graph node", node)
    producer = declarations[path[0]]
    _need(producer["category"] in allowed, "REFERENCE", f"wrong declaration kind for {'.'.join(path)}", node)
    _need(len(path) == 1 or field == "target", "REFERENCE", f"{field} selects a declaration, not one of its fields", node)
    if len(path) > 1:
        producer_kind = producer["category"]
        if producer_kind == "model":
            ports = {member["name"] for member in producer["members"] if member.kind != "property"}
        elif producer_kind == "experiment":
            candidates = next((member["value"] for member in producer["members"]
                               if member.get("name") == "observables"), None)
            ports = {item["name"] for item in candidates["items"] if item.kind == "name"} if (
                candidates is not None and candidates.kind == "array"
            ) else set()
        else:
            ports = set()
        _need(len(path) == 2 and path[1] in ports, "REFERENCE",
              f"unknown output selector {'.'.join(path)}", node)
    return path


def _ports(block, checker):
    env, names, rows = {}, set(), []
    for member in block["members"]:
        if member.kind == "property":
            continue
        name = member["name"]
        _need(name not in names, "FIELD", f"ambiguous model member {name}", member)
        names.add(name)
        if member.kind == "model_variable":
            typ = checker.resolve_type(member["type"])
            checker.validate_type(typ, member["type"])
            env[name] = Symbol(typ)
    for member in block["members"]:
        if member.kind == "property":
            continue
        name, kind = member["name"], member.kind
        row = {"name": name, "kind": kind, "span": export(member.span)}
        if kind == "model_variable":
            typ = env[name].type
            row.update(role=member["role"], type=typ.export(), unit=annotation_unit(member["type"]))
            if member["value"] is not None:
                initial = checker.expr(member["value"], env, expected=typ)
                _need(compatible(initial, typ), "UNIT" if typ.name == "Quantity" else "TYPE",
                      f"initializer for {name} has incompatible type or dimensions", member["value"])
        elif kind == "equation":
            left, right = [checker.expr(member[key], env) for key in ("left", "right")]
            matches = compatible(left, right) or compatible(right, left)
            _need(matches, "UNIT" if "Quantity" in {left.name, right.name} else "TYPE",
                  f"equation {name} compares incompatible types or dimensions", member["right"])
            row.update(left_type=left.export(), right_type=right.export())
        elif kind == "constraint":
            typ = checker.expr(member["value"], env)
            _need(compatible(typ, BOOL), "TYPE", "model constraint must be Boolean", member["value"])
            row["type"] = typ.export()
        row["term"] = _typed_tree(member, checker.expression_types)
        rows.append(row)
    return rows, env.keys()


class _GraphReferences(_Linker):
    """Use existing lexical scopes and retain the original reference spans."""

    def __init__(self, module, symbols):
        super().__init__(module, {name: name for name in symbols}, {}, {})
        self.symbols = symbols
        self.references = []
        self.unknown = []

    def reference(self, name, locals, node):
        path = tuple(name.split("."))
        if path[0] not in locals:
            if path[0] in self.symbols:
                self.references.append((path, node))
            elif path[0] not in BUILTINS and node.kind in {"name", "field"}:
                self.unknown.append((name, node))
        return name


def _helper_edges(module, ordinary, declarations):
    links = {}
    symbols = ordinary.keys() | declarations.keys()
    for name, declaration in ordinary.items():
        scan = _GraphReferences(module, symbols)
        scan.declaration(declaration)
        links[name] = {path[0]: location for path, location in scan.references}
    return links


def _require_source_closed(references, ordinary, helpers, declarations):
    # Pure call syntax alone does not exclude a private input captured by a helper.
    checked, pending = set(), list(references)
    while pending:
        name, node = pending.pop()
        if name in checked:
            continue
        checked.add(name)
        _need(name not in declarations, "EFFECT",
              "pass graph values through explicit ports instead of capturing them in helpers", node)
        declaration = ordinary[name]
        _need(declaration.kind not in {"input", "foreign"}
              and declaration.get("effects", ("pure",)) == ("pure",), "EFFECT",
              "declare scientific input reads as dataset dependencies and use source-defined pure helpers", node)
        pending.extend(helpers[name].items())


def lower(resolution, root, checker, questions):
    """Check the static graph without opening sources or asserting phase authority."""
    declarations = {
        node["name"]: node for node in resolution.module.declarations if node.kind == "scientific"
    }
    ordinary = {node["name"]: node for node in resolution.module.declarations if node.kind != "scientific"}
    helper_links = _helper_edges(resolution.module, ordinary, declarations)
    symbol_origins = {origin["linked_name"]: origin for origin in resolution.lock["symbols"]}
    question_records = {row["name"]: row for row in questions}
    rows, edges, roles, effects, definitions, properties = {}, {}, {}, {}, {}, {}
    locations, ports, sources, provenance = {}, {}, {}, {}
    for name, block in declarations.items():
        origin = symbol_origins[name]
        _need(origin["source_sha256"] == resolution.root.source_sha256, "UNSUPPORTED",
              "scientific graphs are declared in the root source", block)
        category = block["category"]
        data_role = None
        fields = {} if category == "question" else _properties(block)
        properties[name] = fields
        members, bound = _ports(block, checker) if category == "model" else ([], frozenset())
        org = {"source_sha256": origin["source_sha256"], "span": export(block.span)}
        graph_references, ordinary_references = [], []
        bound = frozenset(bound)
        for field, allowed in _LINKS.get(category, {}).items():
            if field not in fields:
                continue
            term = fields[field]
            array = allowed.startswith("*")
            _need(not array or term.kind == "array", "REFERENCE", f"{field} needs an array of references", term)
            inputs = term["items"] if array else [term]
            selection = [_selector(item, declarations, allowed.lstrip("*").split(), field=field) for item in inputs]
            _need(len(set(selection)) == len(selection), "REFERENCE", f"repeated reference in {field}", term)
            graph_references.extend((field, path, item) for path, item in zip(selection, inputs, strict=True))

        expressions = [(key, term) for key, term in fields.items() if key not in _LINKS.get(category, {})]
        if category == "model":
            expressions.extend((member["name"], value) for member in block["members"] if member.kind != "property"
                               for attr in ("value", "left", "right") if (value := member.get(attr)) is not None)
        if category == "question":
            expressions.extend((member["binding"]["name"], member["value"])
                               for member in block["members"] if "value" in member.fields)
            bound = frozenset(member["binding"]["name"] for member in block["members"])
        target = _expression_path(fields["target"]) if category == "claim" else None
        target_is_quantity = target and len(target) == 2 and any(
            item.kind == "model_variable" and item["name"] == target[1] and annotation_unit(item["type"]) is not None
            for item in declarations[target[0]]["members"]
        )
        for key, term in expressions:
            scan = _GraphReferences(resolution.module, declarations.keys() | ordinary.keys())
            local = bound | {"target"} if target_is_quantity and key == "predicate" else bound
            scan.expression(term, local)
            for symbol, location in scan.unknown:
                _need(category == "dataset" and key == "chronology" and symbol == "null", "REFERENCE",
                      f"unknown scientific operand {symbol}", location)
            for path, location in scan.references:
                if path[0] in declarations:
                    _need(category != "question", "EFFECT", "a symbolic question cannot read scientific results", location)
                    graph_references.append((key, path, location))
                else:
                    ordinary_references.append((path[0], location))
        _require_source_closed(ordinary_references, ordinary, helper_links, declarations)
        dependencies = {path[0]: node for _, path, node in graph_references}
        if category == "dataset":
            value = fields["role"]
            data_role = value["value"] if value.kind == "string" else None
            _need(data_role in DATA_ROLES, "ROLE", "declare one enumerated data role", value)
            if (material := source_contract(fields, data_role)) is not None:
                sources[name] = material
        if category == "submission":
            value = fields["kind"]
            _need(value.kind == "string" and value["value"] == "revision", "FIELD",
                  "scientific submission kind must be revision", value)
        edges[name], definitions[name], locations[name] = dependencies, block, graph_references
        roles[name] = {data_role} if data_role is not None else set()
        effects[name] = set(_EFFECTS.get(category, ()))
        rows[name] = {"name": origin["original_name"], "category": category, "origin": org,
                      "fields": {key: export(item) for key, item in fields.items()},
                      "model_members": members, "data_role": data_role,
                      "effects": list(_EFFECTS.get(category, ("pure",)))}
        if category == "question":
            rows[name]["problem"] = question_records[name]["question_identity"]
        elif category == "model":
            initializers = {member["name"]: member["value"] for member in block["members"]
                            if member.kind == "model_variable" and member["role"] == "parameter"}
            rows[name]["model"] = model_port_contracts(fields, members, initializers, block=block, ordinary=ordinary,
                                                        links=helper_links, origins=symbol_origins)
            ports[name] = {port["name"]: port for port in rows[name]["model"]["ports"]}

    # The ordinary pure prefix is included conservatively. No result survives
    # a changed helper closure until finer-grained method dependencies exist.
    helper_identity = digest(semantic_tree(tuple(
        node for node in resolution.module.declarations if node.kind != "scientific"
    )))
    try:
        waves = dependency_waves(edges)
    except CycleError as error:
        loop = error.args[1]
        site = edges[loop[1]][loop[0]]
        raise LanguageError("SCI_RSI_CYCLE", "circular scientific dependency: " + " -> ".join(loop), site.span) from None

    for name, inherited in known_roles(sources).items():
        roles[name].update(inherited)

    for wave in waves:
        for name in wave:
            row = rows[name]
            dependencies = edges[name]
            for ref, node in dependencies.items():
                roles[name].update(roles[ref])
                effects[name].update(effects[ref])
                if row["category"] in {"experiment", "inference"}:
                    _need(not roles[ref] & (HELD_ROLES | {"development"}), "ROLE",
                          "protected or post-issue findings cannot enter fitting or prediction", node)
                if row["category"] == "submission":
                    _need(not roles[ref] & HELD_ROLES, "ROLE", "held evidence cannot enter an author proposal", node)
            category, props = row["category"], properties[name]
            if category == "coupling":
                from .scientific_conservation import coupled_conservation

                row["solve"] = lower_group(props, ports, checker)
                ledger = coupled_conservation(row["solve"], rows)
                if ledger is not None:
                    row["solve"]["conservation"] = ledger
            elif category == "dataset":
                row["dataset"] = dataset_contract(props)
            elif category == "observation":
                row["observation"] = observation_contract(props, rows, checker=checker, ordinary=ordinary,
                                                          origins=symbol_origins)
            elif category == "assurance":
                from .scientific_boundary_transitions import boundary_method_contract
                from .scientific_conservation import conservation_method

                step = checker.expr(props["step"], {})
                _need(step == quantity_type(unit_info("s")[0]), "UNIT", "a method step is a duration", props["step"])
                model = _expression_path(props["model"])[0]
                row["method"] = {"system": rows[model]["identity"], "budget": budget(props["budget"], positive=True)}
                preflight = boundary_method_contract(model, rows, props.get("boundary_handling"),
                                                     characteristics=props.get("boundary_characteristics"),
                                                     guard_checks=props.get("boundary_guard_checks"),
                                                     normal_forms=props.get("boundary_normal_forms"))
                if preflight is not None:
                    row["method"]["boundary_admissibility"] = preflight
                ledger = conservation_method(rows[model], rows)
                if ledger is not None:
                    row["method"]["conservation_admissibility"] = ledger
                if "coupling_exchange" in props:
                    from .scientific_coupling_method import coupling_method_contract

                    row["method"]["coupling_admissibility"] = coupling_method_contract(
                        props["coupling_exchange"], rows[model], rows, declarations)
                from . import scientific_column_method, scientific_spatial_method

                if scientific_column_method.selected(props["mesh"]):
                    _need("temporal" not in props, "COLUMN_TIME",
                          "a lumped update cannot qualify a spatial trajectory", props["mesh"])
                    row["method"]["spatial"] = scientific_column_method.lower(
                        props["mesh"], model, rows[model], props["step"])
                elif scientific_spatial_method.selected(props["mesh"]):
                    _need("temporal" not in props, "SPATIAL_TIME",
                          "a shared time and spatial applicability contract is open", props["mesh"])
                    row["method"]["spatial"] = scientific_spatial_method.lower(props["mesh"], model, rows)
                if "temporal" in props:
                    from .scientific_temporal_method import lower as temporal_method

                    update = temporal_method(props["temporal"], props["step"], model, rows, row["method"], props["mesh"])
                    if "selection" in update:
                        row["method"]["selection"] = update["selection"]
                        update = update["time"]
                    if update is not None:
                        row["method"]["temporal"] = update
                from . import scientific_affine_method

                if scientific_affine_method.selected(props["method"]):
                    mesh = props["mesh"]
                    _need(mesh.kind == "array" and not mesh["items"] and "temporal" not in props, "METHOD_AFFINE_SUPPORT",
                          "the joint affine method applies to the selected lumped IVP and owns its time grid", props["method"])
                    row["method"]["numerical_work"] = scientific_affine_method.lower(
                        props["method"], props["step"], row["method"])
                from .scientific_method_work import work as method_work

                row["method"]["work"] = method_work(props, rows[model], rows, row["method"])
            elif category == "experiment":
                row["experiment"] = experiment_contract(props, rows, properties)
                if "refinement" in props:
                    from .scientific_refinement import lower as refinement_series

                    row["experiment"]["refinement"] = refinement_series(props["refinement"], row["experiment"], props, rows)
                if "uncertainty" in props:
                    from .scientific_uncertainty import lower as lower_uncertainty

                    row["experiment"]["uncertainty"] = lower_uncertainty(props["uncertainty"], row["experiment"], props, rows)
                if "inference" in props:
                    inference = rows[_expression_path(props["inference"])[0]]
                    if "regional_inverse" in inference:
                        plan = inference["regional_inverse"]
                        request = plan["request"]
                        cutoff = forecast_cutoff(props["availability"])
                        _need(row["experiment"]["system"] == plan["model"], "REGIONAL_MODEL",
                              "use the regional inverse declared for this physical model", props["inference"])
                        _need(type(cutoff) is int and request["fit_cutoff_utc_s"] <= cutoff <= request["issue_utc_s"],
                              "REGIONAL_CUTOFF", "bind the regional fit and issue to the adopted forecast cutoff",
                              props["availability"])
                        row["experiment"]["regional_inverse"] = inference["identity"]
                    if "shape" in inference:
                        _need(row["experiment"]["system"] == inference["shape"]["model"], "SHAPE",
                              "the inference and experiment must share one layered system", props["system"])
                        row["experiment"]["shape_inference"] = inference["identity"]
            elif category == "claim":
                target = _expression_path(props["target"])
                local = {}
                if len(target) == 2 and target[0] in ports and target[1] in ports[target[0]]:
                    unit = ports[target[0]][target[1]]["unit"]
                    if unit is not None:
                        local["target"] = Symbol(quantity_type(tuple(unit["dimension"])))
                predicate = checker.expr(props["predicate"], local)
                _need(predicate.name in {"Bool", "Proposition"}, "TYPE",
                      "a claim needs a typed proposition over its target", props["predicate"])
                row["proposition"] = _typed_tree(props["predicate"], checker.expression_types)
            elif category == "study" and "requirements" in props:
                question = _expression_path(props["question"])[0]
                claims = [_expression_path(entry)[0] for entry in props["claims"]["items"]]
                claim_rows = {}
                for claim in claims:
                    subject = next(ref for ref in rows[claim]["reference_sites"] if ref["field"] == "target")
                    path = _expression_path(properties[claim]["target"])
                    declared_port = ports.get(path[0], {}).get(path[1]) if len(path) == 2 else None
                    observation = rows[path[0]].get("observation", {}).get("measurement")
                    observable = declared_port if declared_port is not None else observation
                    claim_rows[rows[claim]["name"]] = {
                        "identity": rows[claim]["identity"], "at": rows[claim]["origin"]["span"], "target": subject,
                        "observable_unit": None if observable is None else observable["unit"],
                    }
                row["requirements"] = compile_requirements(props["requirements"], question_records[question], claim_rows)
            elif category == "validation":
                ref = _expression_path(props["reference"])[0]
                phase = label(props["phase"]) if "phase" in props else "held"
                _need(phase in {"development", "held"}, "ROLE", "select development or held validation",
                      props.get("phase", props["reference"]))
                allowed_roles = {"development"} if phase == "development" else HELD_ROLES
                _need(roles[ref] <= allowed_roles, "ROLE", "reference role must match the validation phase",
                      props["reference"])
                row["comparison"] = {**validation_contract(props, rows, properties), "phase": phase}
                if "records" in props:
                    from .scientific_archival_records import lower as lower_records

                    row["record_scope"] = lower_records(props, rows[ref], row["comparison"])
                if "archive" in props:
                    row["score_archive"] = lower_score_archive(props["archive"], rows, comparison=row["comparison"],
                                                               reference=props["reference"])
            elif category in {"inference", "submission"}:
                row["budget"] = budget(props["budget"], positive=True)
                if category == "inference":
                    from .scientific_causal import METHOD as CONTRAST, lower as lower_causal
                    from .scientific_layered_shapes import METHOD as LAYERED_SHAPE, lower as lower_layered_shape
                    from .scientific_regional_inverse import METHOD as REGIONAL, lower as lower_regional
                    from .scientific_shape import METHOD as SHAPE, lower as lower_shape

                    choice = props["method"]["value"] if props["method"].kind == "string" else None
                    _need(choice == SHAPE or "domain" not in props, "SHAPE",
                          "an inference domain requires layer_search/1", props["method"])
                    if choice == CONTRAST:
                        row["causal"] = lower_causal(props, rows)
                    if choice == SHAPE:
                        row["shape"] = lower_shape(props, rows)
                    if choice == LAYERED_SHAPE:
                        row["layered_shapes"] = lower_layered_shape(props, rows)
                    _need(choice == REGIONAL or "regional" not in props, "REGIONAL_METHOD",
                          "a regional declaration requires the regional inverse method", props["method"])
                    if choice == REGIONAL:
                        row["regional_inverse"] = lower_regional(props, rows)
                        row["effects"].append("solver")
                        effects[name].add("solver")
            if category == "study":
                if "splits" in props:
                    row["splits"] = lower_splits(props["splits"], rows, properties)
                from .scientific_method_selection import bind_claims

                prediction = _expression_path(props["prediction"])[0]
                selection = bind_claims(prediction, rows, properties, [
                    _expression_path(entry)[0] for entry in props["claims"]["items"]])
                if selection is not None:
                    row["method_gate"] = selection
                    if "requirements" in row:
                        row["requirements"]["method_gate"] = selection
                selected = properties[prediction].get("inference")
                if selected is not None:
                    inference = rows[_expression_path(selected)[0]]
                    if (shape := inference.get("layered_shapes")) is not None:
                        from .scientific_layered_shapes import bind_split

                        experiment = rows[prediction]
                        _need(experiment["experiment"]["system"] in shape["alternatives"], "SHAPE_SYSTEM",
                              "select one of the registered shape alternatives as the experiment system", selected)
                        row["layered_shape_inference"] = {
                            "experiment": experiment["identity"], "inference": inference["identity"],
                            "split": bind_split(shape, row.get("splits"), selected),
                        }
            parents = [provenance[key] for key in dependencies]
            if category == "dataset":
                material = sources.get(name)
                if material is None:
                    own = Provenance(frozenset(roles[name]), frozenset(), None, ("source_contract_missing",))
                else:
                    own = replace(declared(material), roles=frozenset(roles[name]))
                    row["source_contract"] = material.wire()
                provenance[name] = derive([own, *parents], completed=None) if parents else own
            else:
                provenance[name] = derive(parents, completed=None if parents else ClockWindow(0, 0))
            row["provenance"] = provenance[name].wire()
            if category == "experiment":
                cutoff = forecast_cutoff(props["availability"])
                row["availability"] = {"cutoff_utc_s": cutoff, **eligibility(provenance[name], cutoff=cutoff, phase="predict")}
                if "archive" in props:
                    observables = [rows[_expression_path(item)[0]]["identity"] for item in props["observables"]["items"]]
                    row["archive"] = lower_archive(props["archive"], rows, cutoff, system=row["experiment"]["system"],
                                                   method=row["experiment"]["method"], observables=observables)
                observed = [rows[_expression_path(item)[0]] for item in props["observables"]["items"]]
                mapped_outlets = {item["identity"] for item in observed if "outlet_map" in item["observation"]}
                _need(not mapped_outlets or "compartment" in props, "OUTLET_CORRESPONDENCE",
                      "qualify a conserved outlet through the typed compartment forecast", props["observables"])
                if "compartment" in props:
                    from .scientific_compartment_contract import RETROSPECTIVE, lower_compartment

                    observables = [item["identity"] for item in observed]
                    comp = lower_compartment(props["compartment"], rows, experiment=row["experiment"],
                                             cutoff=cutoff, observables=observables)
                    _need(not mapped_outlets or mapped_outlets == {comp["measurement"]["operator"]},
                          "OUTLET_CORRESPONDENCE", "map exactly the selected compartment readout", props["observables"])
                    if comp["opening_mode"] == "reviewed_antecedent":
                        from .scientific_forecast_opening import ANTECEDENT_FORMAT

                        enrolled = row.get("archive", {}).get("opening_state", {})
                        _need(enrolled.get("format") == ANTECEDENT_FORMAT
                              and enrolled["contract"]["mode"] == comp["input_mode"]
                              and enrolled["contract"]["model_sha256"] == comp["model"]
                              and enrolled["contract"]["opening_utc_s"] == comp["issue_utc_s"],
                              "COMPARTMENT_OPENING", "select the matching independently reviewed archive opening",
                              props["compartment"])
                    if comp["format"] == RETROSPECTIVE:
                        _need(not {"archive", "inference"} & props.keys(), "COMPARTMENT_OPENING",
                              "keep prepared replay separate from the ordinary archive and inference lanes",
                              props["compartment"])
                        row["experiment"]["retrospective_compartment"] = comp
                    else:
                        row["experiment"]["compartment"] = comp
                if "mesh_transfer" in props:
                    row["mesh_transfer"] = lower_mesh_transfer(props["mesh_transfer"], rows, cutoff)
            row["effective_roles"] = sorted(roles[name])
            row["effective_effects"] = sorted(effects[name] or {"pure"})
            row["dependencies"] = [{"identity": rows[ref]["identity"], "at": export(node.span)}
                                   for ref, node in sorted(dependencies.items())]
            row["reference_sites"] = [
                {"field": key, "producer": rows[path[0]]["identity"], "select": list(path[1:]), "at": export(node.span)}
                for key, path, node in locations[name]
            ]
            row["identity"] = digest({"format": FORMAT, "name": row["name"],
                                      "source": semantic_tree(definitions[name]),
                                      "helpers": helper_identity,
                                      "dependencies": [rows[ref]["identity"] for ref in sorted(dependencies)]})
    selected_study = root["name"]
    study_props = properties[selected_study]
    candidate = _expression_path(study_props["prediction"])[0]
    method = _expression_path(properties[candidate]["method"])[0]
    proof_choice = properties[method].get("proofs")
    if proof_choice is not None and proof_choice.kind == "string":
        from .scientific_proof_work import CHOICE, lower as proof_work

        if proof_choice["value"] == CHOICE:
            claims = [rows[_expression_path(term)[0]] for term in study_props["claims"]["items"]]
            validation = [rows[_expression_path(term)[0]] for term in study_props["validation"]["items"]]
            rows[selected_study]["proof_work"] = proof_work(rows[selected_study], rows[candidate], claims, validation)
    return {"format": FORMAT, "profile": PROFILE, "status": "OPEN", "execution_authorized": False,
            "study": rows[root["name"]]["identity"], "helper_identity": helper_identity,
            "waves": [[rows[name]["identity"] for name in wave] for wave in waves],
            "nodes": [rows[name] for wave in waves for name in wave]}
