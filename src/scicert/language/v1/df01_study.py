"""Admit the independently selected DF01 mathematical study originals."""

from collections.abc import Mapping
from dataclasses import replace

from scicert.core.codec import canonical, ingress, raw_digest
from scicert.core.errors import require
from scicert.core.language_types import (
    FORMAL_AUTHORITY, assumption_set_type, claim_target_type, evidence_type, proposition_type,
)
from scicert.numerics.rational import rational

from . import compiler
from .assurance import ASPECTS
from .ast import LanguageError, Span, export
from .checker import check
from .df01_admission import (
    STATEMENT_BINDING, linked_claim_projection, prepare_relativity_study_with_resolution,
)


REQUEST = "scicert-df01-mathematical-study-request/1"
FORMAT = "scicert-df01-mathematical-study-preparation/1"
FOUNDATION = "exact-rational-flat-spacetime/1"
CLAIM = "dogfood.relativity@1.0.invariance"
EXECUTION = "checked-linked-df01-claim-ast/1"
ROLE_FORMATS = {
    "assumptions": "scicert-df01-assumption-set/1",
    "assurance_plan": "scicert-df01-assurance-plan/1",
    "protocol": "scicert-df01-validation-protocol/1",
}
MAX_ORIGINAL_BYTES = 16_384


def _document(raw, expected, fields, format_name, part):
    require(type(raw) is bytes and 0 < len(raw) <= MAX_ORIGINAL_BYTES and raw_digest(raw) == expected,
            "DF01_STUDY_ORIGINAL", part)
    value = ingress(raw)
    require(type(value) is dict and value.keys() == fields and value["format"] == format_name,
            "DF01_STUDY_DOCUMENT", part)
    return value


def _requested_statement(proposition):
    require(type(proposition) is dict and proposition.keys() == {"operator", "operands"}
            and proposition["operator"] == "and" and type(proposition["operands"]) is list
            and len(proposition["operands"]) == 2, "DF01_STUDY_PROPOSITION")
    for operand, relation in zip(proposition["operands"], ("Equal", "Less"), strict=True):
        require(type(operand) is dict and operand.keys() == {"relation", "left", "right"}
                and operand["relation"] == relation, "DF01_STUDY_PROPOSITION")
        rational(operand["left"], 256)
        rational(operand["right"], 256)
    return proposition


def _original_roles(request, originals, proposition_sha256):
    selections = request["roles"]
    require(isinstance(originals, Mapping) and type(selections) is dict and selections.keys() == ROLE_FORMATS.keys()
            and all(type(pin) is str for pin in selections.values()) and len(set(selections.values())) == len(ROLE_FORMATS),
            "DF01_STUDY_ROLES")
    fields = {
        "assumptions": {"format", "foundation", "hypotheses", "physical_interpretation"},
        "assurance_plan": {"format", "intended_use", "proposition_sha256", "coverage"},
        "protocol": {"format", "intended_use", "proposition_sha256", "method"},
    }
    documents = {role: _document(originals.get(pin), pin, fields[role], ROLE_FORMATS[role], role)
                 for role, pin in selections.items()}
    assumptions = documents["assumptions"]
    require(assumptions["foundation"] == FOUNDATION and assumptions["hypotheses"] == []
            and assumptions["physical_interpretation"] == {
                "coordinate_dimension": 2, "speed_of_light": "1/1", "interval_convention": "space^2-time^2",
            }, "DF01_STUDY_FOUNDATION")
    plan, protocol = documents["assurance_plan"], documents["protocol"]
    use = protocol["intended_use"]
    require(type(use) is str and use and use == request["intended_use"] == plan["intended_use"]
            and plan["proposition_sha256"] == protocol["proposition_sha256"] == proposition_sha256
            and protocol["method"] == "exact-rational-conjunction/1", "DF01_STUDY_INTENDED_USE")
    coverage = plan["coverage"]
    require(type(coverage) is dict and coverage.keys() == ASPECTS
            and all(status in ("REQUIRED", "UNRESOLVED") for status in coverage.values())
            and all(coverage[aspect] == "REQUIRED" for aspect in ("CLAIM_MEANING", "FORMAL_MATHEMATICS", "IMPLEMENTATION")),
            "DF01_STUDY_ASSURANCE")
    return documents


def _compile_and_evaluate(resolution, scientific):
    before = compiler._unchanged_implementation()
    projection = linked_claim_projection(resolution)
    checked = check(projection)
    artifact = compiler._emit_compilation(
        resolution, checked, before, scientific_evidence=scientific, plan_fields={"semantics": EXECUTION},
    )
    executable = replace(projection, declarations=compiler._runtime_tree(artifact["typed_ir"]))
    execution = compiler._execution_receipt(executable, artifact, {}, STATEMENT_BINDING, None, None)
    require(execution["outcome"] == "SUCCESS", "DF01_STUDY_EXECUTION",
            (execution["diagnostic"] or {}).get("code"))
    comparisons = []
    for name in ("left", "right"):
        atom = execution["value"]["fields"][name]["fields"]
        comparisons.append({
            "relation": atom["relation"]["case"],
            "left": atom["left"]["value"],
            "right": atom["right"]["value"],
        })
    return {"operator": "and", "operands": comparisons}, artifact, execution


def prepare_study(source, provider, module_lock, request, *, provider_sha256, module_lock_sha256,
                  approved_request_sha256, originals):
    """Bind the original claim, evidence interfaces and exact independently chosen target."""
    fields = {"format", "claim", "study", "source_sha256", "provider_sha256", "module_lock_sha256",
              "proposition", "intended_use", "roles"}
    selected = _document(request, approved_request_sha256, fields, REQUEST, "request")
    require((selected["claim"], selected["study"]) == (CLAIM, "relativity_check"), "DF01_STUDY_CLAIM")
    require(type(module_lock) is bytes, "DF01_STUDY_MODULE_LOCK")
    admission, resolution = prepare_relativity_study_with_resolution(
        source, provider, provider_sha256=provider_sha256,
        module_lock=module_lock, module_lock_sha256=module_lock_sha256,
    )
    require((selected["source_sha256"], selected["provider_sha256"], selected["module_lock_sha256"])
            == (admission["target"]["source_sha256"], provider_sha256, module_lock_sha256),
            "DF01_STUDY_SOURCE_SELECTION")
    proposition = _requested_statement(selected["proposition"])
    proposition_sha256 = raw_digest(canonical(proposition))
    documents = _original_roles(selected, originals, proposition_sha256)
    statement_type = proposition_type(CLAIM, proposition_sha256)
    assumptions = assumption_set_type(())
    target = claim_target_type(statement_type, assumptions)
    selected_evidence = evidence_type(target, FORMAL_AUTHORITY)
    scientific = {
        "profile": FORMAT, "request_sha256": approved_request_sha256,
        "original_inputs": selected["roles"], "statement": target.export(),
        "required_evidence": selected_evidence.export(),
        "source_blocks": [export(node) for node in resolution.root.declarations if node.kind == "scientific"],
    }
    actual, compiled, execution = _compile_and_evaluate(resolution, scientific)
    span = admission["target"]["statement"]["span"]
    if actual != proposition:
        raise LanguageError("DF01_STUDY_TARGET_MISMATCH", "The source conjunction differs from the adopted proposition",
                            Span(**span))

    roles = admission["required_originals"]
    for role, pin in selected["roles"].items():
        roles[role].update(original_sha256=pin, status="BOUND")
    roles["checked_evidence"]["status"] = "MATCHING_CERTIFICATE_REQUIRED"
    return {
        "format": FORMAT,
        "status": "OPEN",
        "source": {"source_sha256": selected["source_sha256"], "provider_sha256": provider_sha256,
                   "module_lock_sha256": module_lock_sha256},
        "request_sha256": approved_request_sha256,
        "study": {**admission["study"], "intended_use": documents["protocol"]["intended_use"]},
        "statement": {"proposition": actual, "type": statement_type.export(), "assumptions": assumptions.export(),
                      "evidence_type": selected_evidence.export(),
                      "source_span": span},
        "inputs": roles,
        "compilation": compiled,
        "execution": execution,
        "authority": {"mathematical_proof_established": False, "intended_use_approved": False,
                      "physical_qualification_established": False, "verified_compilation_established": False},
    }
