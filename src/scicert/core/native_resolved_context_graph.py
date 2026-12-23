"""Original W38 declaration contexts and typed reference FEM graph dependencies."""
from .codec import canonical, ingress, raw_digest
from .errors import VerificationError, require
from .identity import build_identity
from .proof_program import fields, identity
from .scientific_context import resolved_fem_scope_pins as prepared_scope_pins


PROFILE = "closed-scientific-context/v1"
SOURCE_FORMAT = "scicert-native-closed-context-source/1"
CLAIM_FORMAT = "scicert-native-resolved-qoi-claim/1"
REVISED_CLAIM_FORMAT = "scicert-native-resolved-qoi-claim/2"
DENOTATION_REVISION = "resolved-denotation-preimage/2"
FEM_RELATION = "uses-resolved-fem-context/v1"
REPORT_ROLE = "resolved-fem-report"
SOLVER_SELECTION_ROLE = "resolved-fem-solver-selection"
SOLVER_ORIGINAL_PREFIX = "resolved-fem-solver-original:"
FEM_PUBLICATION_FORMAT = "scicert-resolved-fem-original-publication/1"
FEM_SOLVER_PUBLICATION_FORMAT = "scicert-resolved-fem-original-publication/2"


def is_solver_role(role):
    return role == SOLVER_SELECTION_ROLE or role.startswith(SOLVER_ORIGINAL_PREFIX)


def _original_bytes(encoded):
    code = "NATIVE_GRAPH_CONTEXT_ORIGINAL_BYTES"
    require(type(encoded) is str and encoded, code)
    try:
        raw = bytes.fromhex(encoded)
    except ValueError as error:
        raise VerificationError(code) from error
    require(raw.hex() == encoded, code)
    return raw


def read_context_claim(raw, limits, *, code="NATIVE_GRAPH_CONTEXT_CLAIM"):
    """Select the declared context preimage and approved checker on revised claims."""
    selected = ingress(raw, limits)
    require(type(selected) is dict and selected.get("format") in (CLAIM_FORMAT, REVISED_CLAIM_FORMAT), code)
    fields_required = ("format", "qoi", "ingress", "target")
    if selected["format"] == REVISED_CLAIM_FORMAT:
        fields(selected, (*fields_required, "context", "checker_build", "denotation_revision"), code)
        require(selected["denotation_revision"] == DENOTATION_REVISION, code + "_REVISION")
        identity(selected["context"])
        require(selected["checker_build"] == build_identity(), code + "_CHECKER")
    else:
        fields(selected, fields_required, code)
    require(type(selected["qoi"]) is str and selected["qoi"], code)
    identity(selected["ingress"])
    identity(selected["target"])
    return selected


def replay_context(node, source, claim, attachments, installation, budget, *, restricted=frozenset()):
    from .general_verifier import _replay_context_ingress

    require(not attachments and not node["dependencies"], "NATIVE_GRAPH_CONTEXT_INPUT_ROLES")
    adopted = read_context_claim(claim, budget.limits)
    revised = adopted["format"] == REVISED_CLAIM_FORMAT
    if revised:
        pins = {adopted[key] for key in ("context", "checker_build", "ingress", "target")}
        require(restricted.isdisjoint(pins), "NATIVE_GRAPH_CONTEXT_WITHDRAWN_OR_ADVISED")
    code = "NATIVE_GRAPH_CONTEXT_SOURCE"
    archive = fields(ingress(source, budget.limits), ["format", "records"], code)
    require(archive["format"] == SOURCE_FORMAT and type(archive["records"]) is list and archive["records"], code)
    records = []
    for record in archive["records"]:
        budget.tick()
        fields(record, ["source_hex", "request_hex"], code)
        records.append({
            "source": _original_bytes(record["source_hex"]),
            "request": _original_bytes(record["request_hex"]),
        })

    context_pin = {"expected_context": adopted["context"]} if revised else {}
    context = _replay_context_ingress(records, proof_backend=installation, budget=budget, **context_pin)
    view = context.consumer_view(
        adopted["qoi"], "qoi", expected_ingress=adopted["ingress"], expected_target=adopted["target"], **context_pin,
    )
    selected = {
        "status": "OPEN",
        "qoi": adopted["qoi"],
        "ingress": view["ingress"],
        "context": view["context"],
        "target": view["model_target_binding"]["identity"],
        "assumptions": view["context_assumptions"],
        "context_obligations": view["context_obligations"],
    }
    receipt = context.receipt()
    if revised:
        revision = {"format": adopted["denotation_revision"], "checker_build": adopted["checker_build"]}
        selected["context_revision"] = revision
        receipt["context_revision"] = revision

    originals = {}
    for record in records:
        budget.tick()
        roles = {name: _index(raw) for name, raw in record.items()}
        key = roles["source"]["sha256"], roles["request"]["sha256"]
        require(key not in originals, "NATIVE_GRAPH_CONTEXT_ORIGINAL_DUPLICATE")
        originals[key] = roles
    return context, selected, receipt, originals


def prepare_fem_dependency(context, selected, node, source, request, attachments, budget):
    from .scientific_context import _prepare_resolved_fem_request

    roles = {entry["kind"]: entry["digest"] for entry in node["attachments"]}
    report = roles.get(REPORT_ROLE)
    solver_roles = {role: pin for role, pin in roles.items() if is_solver_role(role)}
    proof_roles = [entry for entry in node["attachments"]
                   if entry["kind"] != REPORT_ROLE and not is_solver_role(entry["kind"])]
    if report is not None:
        require(sum(pin == report for pin in roles.values()) == 1, "NATIVE_GRAPH_FEM_REPORT_ROLE")
    proof_node = {**node, "attachments": proof_roles}
    proof_attachments = {entry["digest"]: attachments[entry["digest"]] for entry in proof_roles}
    scoped, numerical = _prepare_resolved_fem_request(
        source, request, proof_attachments, context, selected["qoi"],
        expected_request=node["claim_sha256"], expected_ingress=selected["ingress"],
        expected_target=selected["target"], report=attachments.get(report), expected_report=report, budget=budget,
    )
    if solver_roles:
        from ..evidence.resolved_fem_solver_intake import _check_resolved_fem_solves, _solver_selection

        code = "NATIVE_GRAPH_FEM_SOLVER_ORIGINALS"
        require(SOLVER_SELECTION_ROLE in solver_roles, code)
        solver_pin = solver_roles[SOLVER_SELECTION_ROLE]
        originals = set(solver_roles.values()) - {solver_pin}
        require(len(originals) + 1 == len(solver_roles)
                and all(role == SOLVER_ORIGINAL_PREFIX + pin
                        for role, pin in solver_roles.items() if role != SOLVER_SELECTION_ROLE)
                and not set(solver_roles.values()).intersection(entry["digest"] for entry in proof_roles), code)
        scope = _solver_selection(attachments[solver_pin], solver_pin, budget)
        require(scope["qoi"] == selected["qoi"], "NATIVE_GRAPH_FEM_SOLVER_QOI")
        used = set()

        def read(pin):
            require(pin in originals, code, pin)
            used.add(pin)
            return attachments[pin]

        solver = _check_resolved_fem_solves(scope, scoped, numerical, read, budget, solver_pin)
        require(used == originals, code)
        # Keep the common reference scope once in the receipt.
        scoped["coefficient_solver"] = {key: value for key, value in solver.items() if key != "reference"}
    return proof_node, proof_attachments, scoped


def _index(raw):
    return {"sha256": raw_digest(raw), "bytes": len(raw)}


def fem_original_publication(scoped, declarations, *, graph_sha256, context_node, reference_node,
                             context_source, context_request, proof_source, proof_request, attachments, budget):
    """Freeze the exact correspondence input roster apart from the native and intended-use receipts."""
    code = "NATIVE_GRAPH_FEM_ORIGINAL_PUBLICATION"
    bridge = scoped["bridge_inputs"]
    original_context, adopted_context = _index(context_source), _index(context_request)
    require((original_context["sha256"], adopted_context["sha256"])
            == (context_node["source_sha256"], context_node["claim_sha256"]), code)
    source, request = _index(proof_source), _index(proof_request)
    scope = scoped["scope"]
    require((source["sha256"], request["sha256"]) == (scope["source"], scope["request"]), code)
    selected = {}
    for name, row in sorted(bridge["selected_declarations"].items()):
        budget.tick()
        key = row["source"], row["request"]
        require(key in declarations, code, name)
        selected[name] = declarations[key]

    proof_material, solver_material, finite_record = {}, {}, None
    for entry in reference_node["attachments"]:
        budget.tick()
        obligation, pin = entry["kind"], entry["digest"]
        original = _index(attachments[pin])
        require(original["sha256"] == pin, code, obligation)
        if obligation == REPORT_ROLE:
            finite_record = original
        elif is_solver_role(obligation):
            solver_material[obligation] = original
        else:
            proof_material[obligation] = original
    realized = scoped.get("realized_report")
    require((finite_record is None and realized is None) or (finite_record is not None and realized is not None
            and finite_record["sha256"] == realized["source"]), code)
    body = {
        "format": FEM_PUBLICATION_FORMAT,
        "status": "PREPARED_PENDING_FORMAL_INTAKE",
        "graph_sha256": graph_sha256,
        "context_node": context_node["node_id"],
        "reference_node": reference_node["node_id"],
        "approved_backend": reference_node["backend"], "context_backend": context_node["backend"],
        "scope_identity": scoped["scope_identity"],
        "targets": {"model": scope["model_target"], "reference_problem": bridge["reference_problem_identity"],
                    "integral": scope["reference_integral_target"], "reference_root": scope["reference_root_target"],
                    "unit_reading": scope.get("unit_reading", {}).get("target")},
        "coverage": scope["coverage"],
        "originals": {
            "context_archive": original_context, "context_request": adopted_context,
            "declarations": selected, "proof_program": source, "proof_request": request,
            "proof_attachments": proof_material,
        },
        "conditional_report": finite_record,
        "formal_intakes": ["GEOLEAN-IN-W39-A04", "GEOLEAN-IN-W48-A05"],
        "open_correspondence_obligations": bridge["obligations"],
    }
    solver = scoped.get("coefficient_solver")
    require(bool(solver_material) == (solver is not None), code)
    if solver is not None:
        require(SOLVER_SELECTION_ROLE in solver_material
                and solver["selection_sha256"] == solver_material[SOLVER_SELECTION_ROLE]["sha256"]
                and solver["mesh_sha256"] in {file["sha256"] for file in solver_material.values()}, code)
        body["format"] = FEM_SOLVER_PUBLICATION_FORMAT
        body["coefficient_solver"] = {
            "originals": solver_material,
            "projection": _index(canonical(solver, budget.limits)),
            "formal_intakes": solver["formal_intakes"],
        }
    return {**body, "publication_sha256": raw_digest(canonical(body, budget.limits))}


def intended_use_selections(selection, graph_sha256, reviewed):
    """The host selects an exact graph and the reference nodes to assess."""
    if selection is None:
        return {}
    code = "NATIVE_GRAPH_FEM_USE_SELECTION"
    fields(selection, ["graph_sha256", "nodes"], code)
    require(selection["graph_sha256"] == graph_sha256, code)
    nodes = selection["nodes"]
    require(type(nodes) is dict and nodes and nodes.keys() <= reviewed.keys(), code)
    require(all(any(edge.get("relation") == FEM_RELATION for edge in reviewed[node]["dependencies"])
                for node in nodes), code)
    return dict(nodes)


def assess_intended_use(scoped, evidence, context, selection, *, originals, trust, budget):
    from ..policy.resolved_fem_requirement import assess
    from .scientific_context import resolved_fem_context_pins

    dependencies = set(originals) | resolved_fem_context_pins(context.receipt())
    return assess(scoped, evidence, selection, original_dependencies=dependencies,
                  expected_trust=trust.identity(), budget=budget)
