"""Prepare the original DF01 claim and study for independent evidence intake."""

from dataclasses import replace

from scicert.core.codec import raw_digest
from scicert.core.errors import require

from .ast import LanguageError, Node, export
from .checker import check
from .modules import Resolution, _expression_path, digest, resolve, validate_resolution


SOURCE_SHA256 = "sha256:d4487373e8cad988c963790820e10068b0ec0964cdd65bffae523c3e558d92d0"
FORMAT = "scicert-df01-relativity-admission/1"
_INPUT_ROLES = {
    "checked_evidence": ("Certificate", "invariance.evidence"),
    "assumptions": ("AssumptionSet", "invariance.assumptions"),
    "assurance_plan": ("AssurancePlan", "relativity_check.assurance"),
    "protocol": ("ValidationProtocol", "relativity_check.use.intended_use"),
}
STATEMENT_BINDING = "_df01_statement_type"


def _properties(block, category, expected):
    require(block["category"] == category, "DF01_SCIENTIFIC_BLOCK")
    properties = {member["name"]: member["value"] for member in block["members"] if member.kind == "property"}
    require(len(properties) == len(block["members"]) and properties.keys() == expected,
            "DF01_SCIENTIFIC_PROPERTIES")
    return properties


def _expect_name(node, name):
    require(node.kind == "name" and node["name"] == name, "DF01_SOURCE_REFERENCE")


def _source_roles(original):
    inputs = {node["name"]: node for node in original.declarations if node.kind == "input"}
    require(inputs.keys() == _INPUT_ROLES.keys(), "DF01_INPUT_ROLES")
    roster = {}
    for name, (expected_type, binding) in _INPUT_ROLES.items():
        declaration = inputs[name]
        annotation = declaration["type"]
        require(annotation.kind == "type" and annotation["name"] == expected_type and not annotation["args"],
                "DF01_INPUT_ANNOTATION")
        roster[name] = {
            "declared_type": expected_type,
            "source_binding": binding,
            "source_span": export(declaration.span),
            "original_sha256": None,
            "status": "ORIGINAL_REQUIRED",
        }
    return roster


def _check_logic_projection(module, exports):
    declarations = {node["name"]: node for node in module.declarations}

    relation = declarations[exports["Relation"]]
    if (relation.kind != "enum" or relation["generics"]
            or tuple((case["name"], case["types"]) for case in relation["cases"]) != (("Equal", ()), ("Less", ()))):
        raise LanguageError("DF01_LOGIC_LAYOUT", "Relation must retain the Equal and Less tags", relation.span)

    for name, fields in (
        ("Comparison", (("relation", exports["Relation"]), ("left", "Rational"), ("right", "Rational"))),
        ("Conjunction", (("left", exports["Comparison"]), ("right", exports["Comparison"]))),
    ):
        record = declarations[exports[name]]
        members = record["members"] if record.kind == "record" else ()
        actual = []
        for member in members:
            annotation = member["type"]
            type_name = annotation["name"] if annotation.kind == "type" and not annotation["args"] else None
            actual.append((member["name"], type_name))
        if tuple(actual) != fields or record["generics"]:
            raise LanguageError("DF01_LOGIC_LAYOUT", f"{name} must retain its ordered named fields", record.span)

    for name, result, tag in (("equal", "Comparison", "Equal"), ("less", "Comparison", "Less"),
                              ("and", "Conjunction", None)):
        function = declarations[exports[name]]
        body = function["body"] if function.kind == "function" else ()
        if len(body) != 1 or body[0].kind != "return":
            raise LanguageError("DF01_LOGIC_CONSTRUCTOR", f"{name} must return the registered projection", function.span)
        value = body[0]["value"]
        arguments = value["arguments"] if value.kind == "call" else ()
        parameters = function["parameters"]
        if len(parameters) != 2:
            raise LanguageError("DF01_LOGIC_CONSTRUCTOR", f"{name} requires two operands", function.span)
        expected = tuple((item["name"],) for item in parameters)
        if tag is not None:
            expected = ((exports["Relation"], tag), *expected)
        if (value.kind != "call" or _expression_path(value["callee"]) != (exports[result],)
                or any(argument["name"] is not None for argument in arguments)
                or tuple(_expression_path(argument["value"]) for argument in arguments) != expected):
            raise LanguageError("DF01_LOGIC_CONSTRUCTOR", f"{name} must preserve its tag and operand order", value.span)


def _statement_projection(module, statement):
    pure = tuple(node for node in module.declarations if node.kind not in {"input", "scientific"})
    require(all(node["name"] != STATEMENT_BINDING for node in pure), "DF01_INTERNAL_BINDING")
    projected = Node("let", {"name": STATEMENT_BINDING, "type": None, "value": statement}, statement.span)
    return replace(module, declarations=(*pure, projected))


def linked_claim_projection(resolution):
    """Project the admitted original's checked claim expression with its original byte spans."""
    block = next(node for node in resolution.module.declarations
                 if node.kind == "scientific" and node["name"] == "invariance")
    statement = next(member["value"] for member in block["members"] if member["name"] == "statement")
    return _statement_projection(resolution.module, statement)


def _typed_statement(module, logic_exports, claim, study):
    _expect_name(claim["subject"], "transformed")
    _expect_name(claim["evidence"], "checked_evidence")
    _expect_name(claim["assumptions"], "assumptions")
    _expect_name(study["assurance"], "assurance_plan")
    intended_use = study["use"]
    require(intended_use.kind == "field" and intended_use["name"] == "intended_use",
            "DF01_VALIDATION_PROTOCOL")
    _expect_name(intended_use["value"], "protocol")
    selected_claims = study["claims"]
    require(selected_claims.kind == "array" and len(selected_claims["items"]) == 1, "DF01_STUDY_CLAIM")
    _expect_name(selected_claims["items"][0], "invariance")
    require(study["execute"].kind == "array" and not study["execute"]["items"], "DF01_STUDY_EXECUTION")

    statement = claim["statement"]
    require(statement.kind == "call" and len(statement["arguments"]) == 2, "DF01_STATEMENT_SHAPE")
    _expect_name(statement["callee"], logic_exports["and"])
    for argument, relation in zip(statement["arguments"], ("equal", "less"), strict=True):
        atom = argument["value"]
        require(argument["name"] is None and atom.kind == "call" and len(atom["arguments"]) == 2,
                "DF01_STATEMENT_SHAPE")
        _expect_name(atom["callee"], logic_exports[relation])

    # Typecheck the exact linked expression without supplying any of the
    # evidence inputs or running any of the scientific study.
    checked = check(_statement_projection(module, statement))
    subject_type = checked.binding_types["transformed"]
    statement_type = checked.binding_types[STATEMENT_BINDING]
    require(subject_type.name == "Separation" and statement_type.name == logic_exports["Conjunction"],
            "DF01_TYPED_STATEMENT")
    return subject_type.export(), statement_type.export()


def prepare_relativity_study(source: bytes, provider: bytes, *, provider_sha256: str,
                             module_lock: bytes | None = None,
                             module_lock_sha256: str | None = None) -> dict:
    """Bind typed source and the requested evidence roles before any artifact intake."""
    admission, _ = prepare_relativity_study_with_resolution(
        source, provider, provider_sha256=provider_sha256,
        module_lock=module_lock, module_lock_sha256=module_lock_sha256,
    )
    return admission


def prepare_relativity_study_with_resolution(
    source: bytes, provider: bytes, *, provider_sha256: str, module_lock: bytes | None = None,
    module_lock_sha256: str | None = None,
) -> tuple[dict, Resolution]:
    """Return the admission and the exact resolution used to type-check it."""
    require(type(source) is bytes and raw_digest(source) == SOURCE_SHA256, "DF01_ORIGINAL_SOURCE")
    require(type(provider) is bytes and raw_digest(provider) == provider_sha256, "DF01_PROVIDER_PIN")
    require((module_lock is None) == (module_lock_sha256 is None), "DF01_MODULE_LOCK_SELECTION")
    if module_lock is not None:
        require(type(module_lock) is bytes and raw_digest(module_lock) == module_lock_sha256,
                "DF01_MODULE_LOCK_PIN")

    resolution = resolve(source, (provider,))
    lock = resolution.lock
    if module_lock is not None:
        validate_resolution(resolution, module_lock)
    provider_row, root_row = lock["modules"]
    require((provider_row["name"], provider_row["version"], provider_row["source_sha256"], provider_row["imports"])
            == ("scicert.logic", "1.0", provider_sha256, []), "DF01_LOGIC_PROVIDER")
    require(root_row["imports"] == [{
        "namespace": "logic", "name": "scicert.logic", "version": "1.0", "source_sha256": provider_sha256,
    }], "DF01_LOGIC_IMPORT")
    provider_symbols = {row["original_name"]: row for row in lock["symbols"] if row["source_sha256"] == provider_sha256}
    require(provider_symbols.keys() == {"Relation", "Comparison", "Conjunction", "equal", "less", "and"},
            "DF01_LOGIC_EXPORTS")
    imports = {row["linked_name"] for row in provider_symbols.values()}
    require(all(node.kind in {"record", "enum"} or (node.kind == "function" and node["effects"] == ("pure",))
                for node in resolution.module.declarations if node["name"] in imports), "DF01_LOGIC_EFFECTS")
    logic_exports = {name: row["linked_name"] for name, row in provider_symbols.items()}
    _check_logic_projection(resolution.module, logic_exports)
    roles = _source_roles(resolution.root)

    blocks = {node["name"]: node for node in resolution.module.declarations if node.kind == "scientific"}
    require(blocks.keys() == {"invariance", "relativity_check"}, "DF01_SCIENTIFIC_ROSTER")
    claim = _properties(blocks["invariance"], "claim", {"kind", "subject", "statement", "assumptions", "evidence"})
    study = _properties(blocks["relativity_check"], "study", {"assurance", "execute", "claims", "use", "report"})
    require(claim["kind"].kind == "string" and claim["kind"]["value"] == "mathematical", "DF01_CLAIM_KIND")
    require(study["report"].kind == "string", "DF01_STUDY_REPORT")
    subject_type, statement_type = _typed_statement(resolution.module, logic_exports, claim, study)
    lock_digest = digest(lock)
    target = {
        "source_sha256": SOURCE_SHA256,
        "logic_source_sha256": provider_sha256,
        "resolved_module_lock_sha256": lock_digest,
        "claim": "invariance",
        "subject_type": subject_type,
        "statement_type": statement_type,
        "statement": export(claim["statement"]),
    }
    return {
        "format": FORMAT,
        "status": "OPEN",
        "scope": "SOURCE_BOUND_STATIC_TYPING",
        "target": target,
        "target_sha256": digest(target),
        "study": {
            "name": "relativity_check",
            "claims": ["invariance"],
            "report": study["report"]["value"],
            "source_span": export(blocks["relativity_check"].span),
        },
        "module_lock": {
            "reconstructed": lock,
            "resolved_sha256": lock_digest,
            "selected_original_sha256": module_lock_sha256,
            "supplied_original_matches": module_lock is not None,
        },
        "required_originals": roles,
        "authority": {
            "scientific_execution_established": False,
            "native_proof_established": False,
            "evidence_roles_authenticated": False,
            "empirical_qualification_established": False,
            "intended_use_approved": False,
        },
    }, resolution
