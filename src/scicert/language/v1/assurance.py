"""Original-source assurance planning for one coupled, observable regime."""
from __future__ import annotations

from collections.abc import Mapping
import re

from scicert.core.budget import Limits
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.evidence.quantitative_validation import PIRT_HIERARCHY_LEVELS, evaluate_pirt_coverage
from scicert.numerics.rational import rational


PROFILE = "coupled-assurance-plan/v1"
REQUEST = "scicert-coupled-assurance-plan-request/1"
EVIDENCE = "scicert-coupled-assurance-original-role/1"
ASPECTS = frozenset({
    "CLAIM_MEANING", "FORMAL_MATHEMATICS", "MODEL_ADEQUACY", "IMPLEMENTATION",
    "INSTANCE_ERROR", "MEASUREMENT", "DATA_LINEAGE", "STUDY_DESIGN",
    "STATISTICAL_INFERENCE", "CAUSAL_IDENTIFICATION", "EMPIRICAL_VALIDATION",
    "UNCERTAINTY_COMPOSITION", "SENSITIVITY_IDENTIFIABILITY", "TRANSFER_GENERALIZATION",
    "REPRODUCIBILITY_REPLICATION", "EVIDENCE_DEPENDENCE", "AUTHORITY_APPLICABILITY",
    "OPERATIONAL_RESOURCES", "DECISION_ADEQUACY", "LIFECYCLE",
})
LAYERS = ("code", "solution", "validation", "uncertainty", "adequacy")
FIELDS = frozenset(("use", "phenomena", "hierarchy", *LAYERS, "applicability", "coverage"))
_STATES = ("REQUIRED", "UNRESOLVED")
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}\Z")
_LIMITS = Limits(bytes=131_072, nodes=4_096, depth=24, string_chars=4_096)
_MAX_ORIGINAL_BYTES = 16_000_000


def _is_digest(value):
    return type(value) is str and _DIGEST.fullmatch(value) is not None


def validate_plan(plan):
    """Admit the complete plan without approving applicability or evidence."""
    require(type(plan) is dict and plan.keys() == FIELDS, "ASSURANCE_PLAN_FIELDS")
    use = plan["use"]
    require(type(use) is dict and use.keys() == {
        "id", "regime", "question", "target_sha256", "conceptual_model", "omissions", "useful_error",
    }, "ASSURANCE_USE_FIELDS")
    require(all(type(use[name]) is str and use[name].strip() for name in ("id", "regime", "question", "conceptual_model"))
            and _is_digest(use["target_sha256"]), "ASSURANCE_USE")
    require(type(use["omissions"]) is list and len(use["omissions"]) <= 32
            and all(type(reason) is str and reason.strip() for reason in use["omissions"]),
            "ASSURANCE_MODEL_OMISSIONS")
    error = use["useful_error"]
    require(type(error) is dict and error.keys() == {"unit", "metric", "limit"}
            and all(type(error[name]) is str and error[name].strip() for name in ("unit", "metric"))
            and rational(error["limit"]) >= 0, "ASSURANCE_USEFUL_ERROR")

    require(plan["hierarchy"] == list(PIRT_HIERARCHY_LEVELS), "ASSURANCE_HIERARCHY")
    phenomena = evaluate_pirt_coverage(plan["phenomena"])
    require((phenomena["intended_use"], phenomena["regime"]) == (use["id"], use["regime"]),
            "ASSURANCE_PIRT_USE")
    for name, fields in (("applicability", frozenset(LAYERS)), ("coverage", ASPECTS)):
        table = plan[name]
        require(type(table) is dict and table.keys() == fields and all(value in _STATES for value in table.values()),
                "ASSURANCE_" + name.upper())
    refs = set()
    for role in LAYERS:
        selected = plan[role]
        require(type(selected) is list and len(selected) <= 16 and all(map(_is_digest, selected)),
                "ASSURANCE_LAYER_ORIGINALS", role)
        require(refs.isdisjoint(selected) and len(set(selected)) == len(selected), "ASSURANCE_ROLE_REUSE", role)
        refs.update(selected)
    return phenomena


def review_plan(plan, *, source_sha256, binding, request, attachments):
    """Reopen independently selected originals without granting evidence authority."""
    phenomena = validate_plan(plan)
    selected = {"format": REQUEST, "source_sha256": source_sha256, "binding": binding, "plan": plan}
    require(type(request) is bytes and decode(request, _LIMITS) == selected, "ASSURANCE_REQUEST_BINDING")
    use = plan["use"]
    store = {} if attachments is None else attachments
    require(isinstance(store, Mapping), "ASSURANCE_ORIGINALS")
    originals = {}
    missing = set()

    def original(pin):
        if pin not in originals:
            if pin not in store:
                missing.add(pin)
                originals[pin] = None
            else:
                raw = store[pin]
                require(type(raw) is bytes and 0 < len(raw) <= _MAX_ORIGINAL_BYTES and raw_digest(raw) == pin,
                        "ASSURANCE_ORIGINAL_IDENTITY", pin)
                originals[pin] = raw
        return originals[pin]

    use_target = use["target_sha256"]
    original(use_target)
    for entry in plan["phenomena"]["entries"]:
        original(entry["rationale_digest"])
        for source in entry["evidence"]:
            original(source["digest"])

    roles = {}
    role_wrappers = {pin for role in LAYERS for pin in plan[role]}
    referenced_artifacts = {use_target} | role_wrappers
    for role in LAYERS:
        bound = []
        for pin in plan[role]:
            raw = original(pin)
            if raw is None:
                continue
            evidence = decode(raw, _LIMITS)
            require(type(evidence) is dict and evidence.keys() == {
                "format", "role", "use", "regime", "target_sha256", "artifact_sha256",
            } and evidence["format"] == EVIDENCE and evidence["role"] == role
                and (evidence["use"], evidence["regime"], evidence["target_sha256"])
                == (use["id"], use["regime"], use_target)
                and _is_digest(evidence["artifact_sha256"]), "ASSURANCE_EVIDENCE_ROLE", role)
            artifact = evidence["artifact_sha256"]
            require(artifact not in referenced_artifacts, "ASSURANCE_ARTIFACT_REUSE", role)
            referenced_artifacts.add(artifact)
            if original(artifact) is not None:
                bound.append({"record_sha256": pin, "artifact_sha256": artifact})
        roles[role] = {"declared_applicability": plan["applicability"][role], "bound_originals": bound,
                       "evidence_status": "NOT_ESTABLISHED"}
    return {
        "status": "OPEN",
        "assurance_plan": {
            "format": "scicert-coupled-assurance-plan-review/1",
            "request_sha256": raw_digest(request),
            "use": use,
            "hierarchy": plan["hierarchy"],
            "declared_pirt": phenomena,
            "layers": roles,
            "coverage": plan["coverage"],
            "missing_originals": sorted(missing),
            "independent_review_established": False,
            "external_certification_established": False,
        },
    }
