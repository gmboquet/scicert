"""Immutable task/reward contracts and bounded training-feedback export.

This module consumes verification receipts; it does not verify scientific claims.
Eligibility is an exact policy decision over source/request/generation bindings,
not a consequence of CONTRACT_ACCEPTED, kernel_checked or an exploratory score.
"""
from __future__ import annotations

from fractions import Fraction
import re
from typing import Any

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.rational import interval, rational
from . import native_scalar_training as scalar
from . import observed_training as observed
from . import routed_interval_training as routed


CONTRACT_FORMAT = "scicert-rsi-reward-contract/0.1"
AUTHORITY_FORMAT = "scicert-generation-authority/0.1"
EXECUTION_FORMAT = "scicert-execution-observation/0.1"
EXPORT_FORMAT = "scicert-training-export/0.1"
OUTCOMES = {
    "PROVED", "DISPROVED", "CONDITIONAL", "UNSUPPORTED", "INCONCLUSIVE",
    "RESOURCE_LIMITED", "INTERNAL_ERROR",
}


def _fields(value: Any, keys: set[str], code: str) -> dict[str, Any]:
    require(type(value) is dict and set(value) == keys, code)
    return value


def _text(value: Any, code: str) -> str:
    require(type(value) is str and bool(value), code)
    return value


def _digest(value: Any, code: str) -> str:
    require(type(value) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", value) is not None,
            code)
    return value


def _strings(value: Any, code: str) -> list[str]:
    require(type(value) is list and all(type(item) is str and item for item in value)
            and len(set(value)) == len(value), code)
    return value


def _nonnegative(value: Any, code: str) -> Fraction:
    result = rational(value)
    require(result >= 0, code)
    return result


def _contract(value: Any) -> dict[str, Any]:
    value = _fields(value, {
        "format", "contract_id", "version", "task_id", "reward_event_id",
        "request_digest", "source_digest", "root_digest", "required_profile",
        "required_backend", "required_kernel_scope", "credit_scope",
        "permitted_assumptions", "ceilings", "resource_budget", "generation_id",
        "exploratory_feedback",
    }, "REWARD_CONTRACT_FIELDS")
    require(value["format"] == CONTRACT_FORMAT, "REWARD_CONTRACT_FORMAT")
    for name in ("contract_id", "version", "task_id", "reward_event_id",
                 "required_profile", "required_backend", "required_kernel_scope",
                 "generation_id"):
        _text(value[name], "REWARD_CONTRACT_IDENTITY")
    for name in ("request_digest", "source_digest", "root_digest"):
        _digest(value[name], "REWARD_CONTRACT_BINDING")
    require(value["credit_scope"] in {"mathematical-task/v1", "empirical-scientific/v1", observed.CREDIT_SCOPE, routed.CREDIT_SCOPE},
            "REWARD_CREDIT_SCOPE")
    require((value["credit_scope"] == observed.CREDIT_SCOPE) == (value["required_profile"] == observed.PROFILE),
            "OBSERVED_REWARD_SCOPE")
    _strings(value["permitted_assumptions"], "REWARD_CONTRACT_ASSUMPTIONS")
    require((value["credit_scope"] == routed.CREDIT_SCOPE) == (value["required_profile"] == routed.PROFILE),
            "ROUTED_TRAINING_REWARD_SCOPE")
    if value["required_profile"] == routed.PROFILE:
        require(value["required_backend"] == routed.BACKEND and value["required_kernel_scope"] == routed.KERNEL_SCOPE
                and value["permitted_assumptions"] == routed.ASSUMPTIONS and value["source_digest"] == value["root_digest"]
                and type(value["ceilings"]) is dict and set(value["ceilings"]) == {"identified_target_width"},
                "ROUTED_TRAINING_REWARD_SCOPE")
    if value["required_profile"] == scalar.PROFILE:
        require(value["required_backend"] == scalar.BACKEND
                and value["required_kernel_scope"] == scalar.KERNEL_SCOPE,
                "NATIVE_SCALAR_REWARD_SCOPE")
    if value["required_profile"] == observed.PROFILE:
        require(value["required_backend"] == observed.BACKEND and value["required_kernel_scope"] == observed.KERNEL_SCOPE
                and value["permitted_assumptions"] == observed.ASSUMPTIONS and value["root_digest"] == value["source_digest"],
                "OBSERVED_REWARD_SCOPE")
    ceilings = value["ceilings"]
    require(type(ceilings) is dict and ceilings
            and set(ceilings) <= {"numerical_error_upper", "identified_target_width", "risk_upper"},
            "REWARD_CONTRACT_CEILINGS")
    for name, ceiling in ceilings.items():
        bound = _nonnegative(ceiling, "REWARD_CONTRACT_CEILINGS")
        require(name != "risk_upper" or bound <= 1, "REWARD_CONTRACT_CEILINGS")
    budget = _fields(value["resource_budget"], {"maximum_seconds", "maximum_memory_bytes"},
                     "REWARD_RESOURCE_BUDGET")
    _nonnegative(budget["maximum_seconds"], "REWARD_RESOURCE_BUDGET")
    require(type(budget["maximum_memory_bytes"]) is int
            and budget["maximum_memory_bytes"] >= 0, "REWARD_RESOURCE_BUDGET")
    feedback = _fields(value["exploratory_feedback"], {"version", "maximum_score"},
                       "EXPLORATORY_FEEDBACK_CONTRACT")
    _text(feedback["version"], "EXPLORATORY_FEEDBACK_CONTRACT")
    _nonnegative(feedback["maximum_score"], "EXPLORATORY_FEEDBACK_CONTRACT")
    return value


def _authority(value: Any, contract: dict[str, Any]) -> dict[str, Any]:
    value = _fields(value, {
        "format", "generation_id", "contract_digest", "current", "permitted_profiles",
        "permitted_assumptions", "credited_reward_event_ids",
    }, "GENERATION_AUTHORITY_FIELDS")
    require(value["format"] == AUTHORITY_FORMAT, "GENERATION_AUTHORITY_FORMAT")
    _text(value["generation_id"], "GENERATION_AUTHORITY_IDENTITY")
    _digest(value["contract_digest"], "GENERATION_CONTRACT_BINDING")
    require(type(value["current"]) is bool, "GENERATION_AUTHORITY_CURRENT")
    _strings(value["permitted_profiles"], "GENERATION_PROFILES")
    _strings(value["permitted_assumptions"], "GENERATION_ASSUMPTIONS")
    _strings(value["credited_reward_event_ids"], "GENERATION_REWARD_EVENTS")
    return value


def _execution(value: Any) -> dict[str, Any] | None:
    if value is None:
        return None
    value = _fields(value, {
        "format", "backend", "profile", "seconds", "memory_bytes", "timed_out",
    }, "EXECUTION_OBSERVATION_FIELDS")
    require(value["format"] == EXECUTION_FORMAT, "EXECUTION_OBSERVATION_FORMAT")
    _text(value["backend"], "EXECUTION_BACKEND")
    _text(value["profile"], "EXECUTION_PROFILE")
    _nonnegative(value["seconds"], "EXECUTION_SECONDS")
    require(type(value["memory_bytes"]) is int and value["memory_bytes"] >= 0,
            "EXECUTION_MEMORY")
    require(type(value["timed_out"]) is bool, "EXECUTION_TIMEOUT")
    return value


def _normalized_outcome(receipt: Any) -> tuple[str, dict[str, Any]]:
    require(type(receipt) is dict, "VERIFICATION_RECEIPT_REQUIRED")
    outcome = receipt.get("outcome") if type(receipt.get("outcome")) is dict else {}
    status = receipt.get("status")
    local_status = outcome.get("status")
    resolution = outcome.get("resolution")
    if receipt.get("profile") == routed.PROFILE or outcome.get("verified_interval_supervision") is True:
        require(status != "PROVED" and local_status != "PROVED"
                and receipt.get("mathematical_qualification") != "ESTABLISHED" and receipt.get("kernel_checked") is not True
                and all(outcome.get(k) is not True for k in
                        ("native_profile_replay_established", "empirical_validation_established", "actual_study_sampling_established")),
                "ROUTED_TRAINING_REWARD_SCOPE")
    if receipt.get("profile") == observed.PROFILE or outcome.get("signed_original_measurement_replayed") is True:
        require(status != "PROVED" and local_status != "PROVED"
                and receipt.get("mathematical_qualification") != "ESTABLISHED"
                and receipt.get("kernel_checked") is not True
                and outcome.get("native_profile_replay_established") is not True
                and outcome.get("empirical_validation_established") is not True
                and outcome.get("actual_study_sampling_established") is not True, "OBSERVED_RECEIPT_SCOPE")
    if status == "INTERNAL_ERROR" or local_status == "INTERNAL_ERROR":
        normalized = "INTERNAL_ERROR"
    elif status in {"RESOURCE_LIMIT", "RESOURCE_LIMITED"} or local_status in {"RESOURCE_LIMIT", "RESOURCE_LIMITED"}:
        normalized = "RESOURCE_LIMITED"
    elif status == "UNSUPPORTED" or local_status == "UNSUPPORTED":
        normalized = "UNSUPPORTED"
    elif status == "DISPROVED" or local_status == "DISPROVED":
        normalized = "DISPROVED"
    elif (status == "INVALID" or local_status in {"REJECTED", "INVALID"}
          or resolution in {"UNMET_SCIENTIFIC_OBLIGATIONS", "WORLD_CLASS_EMPTY",
                            "OBSERVATION_CONTRADICTION"}
          or outcome.get("unmet_obligations")):
        normalized = "INCONCLUSIVE"
    elif (status == "PROVED" and receipt.get("kernel_checked") is True
          and receipt.get("mathematical_qualification") == "ESTABLISHED"
          and local_status != "OPEN"):
        normalized = "PROVED"
    elif status in {"OPEN", "CONTRACT_ACCEPTED", "CONDITIONAL"}:
        normalized = "CONDITIONAL"
    else:
        normalized = "INCONCLUSIVE"
    return normalized, outcome


def _graph_conditional_targets(profile: Any, outcome: dict[str, Any]) -> list[dict[str, Any]]:
    if profile != "native-evidence-graph/v1":
        return []
    selected = outcome.get("selected_conditional_targets", [])
    dependencies = outcome.get("conditional_target_dependencies", [])
    require(type(selected) is list and type(dependencies) is list,
            "SCIENTIFIC_GRAPH_REWARD_TARGETS")
    return selected + dependencies


def _reward_decision(contract: dict[str, Any], authority: dict[str, Any], receipt: dict[str, Any],
                     execution: dict[str, Any] | None, verification_outcome: str,
                     outcome: dict[str, Any]) -> dict[str, Any]:
    reasons = []
    normalized = "RESOURCE_LIMITED" if execution is not None and execution["timed_out"] else verification_outcome
    source_digest = receipt.get("source_digest")
    root_digest = receipt.get("root_digest", source_digest)
    request_digest = outcome.get("request_digest", outcome.get("request_sha256"))
    profile = receipt.get("profile")
    if source_digest != contract["source_digest"]:
        reasons.append("SOURCE_BINDING_MISMATCH" if source_digest is not None else "SOURCE_IDENTITY_UNAVAILABLE")
    if root_digest != contract["root_digest"]:
        reasons.append("ROOT_BINDING_MISMATCH" if root_digest is not None else "ROOT_IDENTITY_UNAVAILABLE")
    if request_digest != contract["request_digest"]:
        reasons.append("REQUEST_BINDING_MISMATCH" if request_digest is not None else "REQUEST_IDENTITY_UNAVAILABLE")
    if profile != contract["required_profile"]:
        reasons.append("REQUIRED_PROFILE_MISMATCH")
    if outcome.get("request_id") != contract["task_id"]:
        reasons.append("TASK_BINDING_MISMATCH")

    if authority["generation_id"] != contract["generation_id"]:
        reasons.append("GENERATION_IDENTITY_MISMATCH")
    if authority["contract_digest"] != raw_digest(canonical(contract)):
        reasons.append("TASK_CONTRACT_AUTHORITY_MISMATCH")
    if not authority["current"]:
        reasons.append("GENERATION_AUTHORITY_NOT_CURRENT")
    if contract["required_profile"] not in authority["permitted_profiles"]:
        reasons.append("PROFILE_NOT_PERMITTED_BY_GENERATION")
    assumptions = outcome.get("assumptions", [])
    if type(assumptions) is not list or any(type(item) is not str for item in assumptions):
        reasons.append("ASSUMPTION_CLOSURE_UNAVAILABLE")
        assumptions = []
    if not set(assumptions) <= set(contract["permitted_assumptions"]):
        reasons.append("UNPERMITTED_TASK_ASSUMPTION")
    if not set(assumptions) <= set(authority["permitted_assumptions"]):
        reasons.append("UNPERMITTED_GENERATION_ASSUMPTION")
    if contract["reward_event_id"] in authority["credited_reward_event_ids"]:
        reasons.append("DUPLICATE_REWARD_EVENT")
    if _graph_conditional_targets(profile, outcome):
        reasons.append("SCIENTIFIC_GRAPH_REWARD_SCOPE_OPEN")

    if normalized not in {"PROVED", "CONDITIONAL"}:
        reasons.append("OUTCOME_NOT_ELIGIBLE:" + normalized)
    if profile == routed.PROFILE or contract["credit_scope"] == routed.CREDIT_SCOPE or outcome.get("verified_interval_supervision") is True:
        if not (contract["credit_scope"] == routed.CREDIT_SCOPE and profile == routed.PROFILE
                and receipt.get("status") == outcome.get("status") == normalized == "CONDITIONAL"
                and receipt.get("kernel_checked") is False and receipt.get("mathematical_qualification") in (None, "NOT_ESTABLISHED")
                and outcome.get("kernel_scope") == routed.KERNEL_SCOPE and outcome.get("verified_interval_supervision") is True
                and outcome.get("native_profile_replay_established") is False and outcome.get("empirical_validation_established") is False
                and outcome.get("actual_study_sampling_established") is False and assumptions == routed.ASSUMPTIONS
                and outcome.get("identified_target_values") is None and outcome.get("risk_upper") is None
                and outcome.get("numerical_error_upper") is None and outcome.get("not_established") == routed.LIMITATIONS):
            reasons.append("ROUTED_TRAINING_REWARD_SCOPE")
    if contract["credit_scope"] == observed.CREDIT_SCOPE or outcome.get("signed_original_measurement_replayed") is True:
        limitations = outcome.get("not_established")
        values = outcome.get("identified_target_values")
        if not (contract["credit_scope"] == observed.CREDIT_SCOPE and profile == observed.PROFILE
                and receipt.get("status") == outcome.get("status") == "CONDITIONAL"
                and receipt.get("kernel_checked") is False and normalized == "CONDITIONAL"
                and receipt.get("mathematical_qualification") in (None, "NOT_ESTABLISHED")
                and outcome.get("native_profile_replay_established", False) is False
                and outcome.get("kernel_scope") == observed.KERNEL_SCOPE
                and assumptions == observed.ASSUMPTIONS and type(limitations) is list
                and all(s in limitations for s in observed.LIMITATIONS)
                and type(values) is list and len(values) == 1 and type(values[0]) is str
                and outcome.get("identified_target_enclosure") == {"lower": values[0], "upper": values[0]}
                and outcome.get("numerical_error_upper") == "0/1" and outcome.get("risk_upper") is None
                and outcome.get("signed_original_measurement_replayed") is True
                and outcome.get("empirical_validation_established") is False
                and outcome.get("actual_study_sampling_established") is False):
            reasons.append("OBSERVED_SOURCE_CELL_SCOPE_REQUIRED")
    if contract["credit_scope"] == "empirical-scientific/v1":
        empirical_reasons = []
        if normalized != "PROVED":
            empirical_reasons.append("EMPIRICAL_PROVED_OUTCOME_REQUIRED")
        if outcome.get("empirical_validation_established") is not True:
            empirical_reasons.append("EMPIRICAL_VALIDATION_REQUIRED")
        if outcome.get("actual_study_sampling_established") is not True:
            empirical_reasons.append("ACTUAL_STUDY_ACQUISITION_REQUIRED")
        # The receipt's flags describe its outcome. The public evaluator has
        # no authenticated acquisition and review inputs for this credit class.
        reasons.extend(empirical_reasons or ["AUTHENTICATED_EMPIRICAL_REWARD_EVIDENCE_REQUIRED"])
    if outcome.get("task_useful_accuracy_met") is not True:
        reasons.append("USEFUL_ACCURACY_NOT_ESTABLISHED")
    enclosure = outcome.get("identified_target_enclosure")
    width = None
    if enclosure is None:
        reasons.append("EMPTY_OR_VACUOUS_IDENTIFIED_SET")
    else:
        lower, upper = interval(enclosure)
        width = upper - lower
    for name in ("numerical_error_upper", "identified_target_width", "risk_upper"):
        actual = outcome.get(name)
        if actual is not None:
            value = rational(actual)
            if value < 0 or (name == "risk_upper" and value > 1):
                reasons.append("INVALID_ERROR_OR_RISK_OBSERVATION:" + name)
            if name == "identified_target_width" and value != width:
                reasons.append("IDENTIFIED_TARGET_WIDTH_MISMATCH")
    for name, ceiling_raw in contract["ceilings"].items():
        if name == "identified_target_width":
            task_maximum = outcome.get("maximum_useful_width")
            if task_maximum is None or rational(task_maximum) != rational(ceiling_raw):
                reasons.append("TASK_USEFULNESS_CEILING_MISMATCH")
        actual = outcome.get(name)
        if actual is None:
            reasons.append("MISSING_ERROR_OR_RISK_OBSERVATION:" + name)
        else:
            value = rational(actual)
            if value > rational(ceiling_raw):
                reasons.append("ERROR_OR_RISK_CEILING_EXCEEDED:" + name)

    kernel_scope = outcome.get("kernel_scope", receipt.get("kernel_checked_scope"))
    if kernel_scope != contract["required_kernel_scope"]:
        reasons.append("REQUIRED_KERNEL_SCOPE_MISMATCH")
    if contract["required_backend"] in {"strict-lean/approved-native", scalar.BACKEND} and (
        receipt.get("kernel_checked") is not True or outcome.get("native_profile_replay_established") is not True
    ):
        reasons.append("REQUIRED_NATIVE_REPLAY_NOT_ESTABLISHED")
    if execution is None:
        reasons.append("EXECUTION_RESOURCE_EVIDENCE_REQUIRED")
    else:
        if execution["backend"] != contract["required_backend"]:
            reasons.append("REQUIRED_BACKEND_NOT_USED")
        if execution["profile"] != contract["required_profile"]:
            reasons.append("EXECUTION_PROFILE_MISMATCH")
        if rational(execution["seconds"]) > rational(contract["resource_budget"]["maximum_seconds"]):
            reasons.append("EXECUTION_TIME_BUDGET_EXCEEDED")
        if execution["memory_bytes"] > contract["resource_budget"]["maximum_memory_bytes"]:
            reasons.append("EXECUTION_MEMORY_BUDGET_EXCEEDED")
        if execution["timed_out"]:
            reasons.append("EXECUTION_TIMED_OUT")
    reasons = sorted(set(reasons))
    return {
        "eligible": not reasons,
        "outcome": normalized,
        **({"verification_outcome": verification_outcome} if normalized != verification_outcome else {}),
        "credit_scope": contract["credit_scope"],
        "reward_event_id": contract["reward_event_id"],
        "reasons": ["ELIGIBLE_UNDER_ADOPTED_TASK_CONTRACT"] if not reasons else reasons,
        "source_digest": source_digest,
        "root_digest": root_digest,
        "request_digest": request_digest,
        "profile": profile,
        "assumptions": assumptions,
        "kernel_scope": kernel_scope,
        "contract_accepted_alone_used": False,
        "kernel_checked_alone_used": False,
        "duplicate_reward_prevented": "DUPLICATE_REWARD_EVENT" in reasons,
    }


def _admitted_feedback(record: Any, admission: Any, contract: Any, authority: Any,
                       execution: Any) -> dict[str, Any]:
    from .training_admission import TrainingAdmission, validated_admission

    require(type(admission) is TrainingAdmission and contract is None and authority is None
            and execution is None, "REWARD_ADMISSION_HOST_INPUTS")
    original = record if type(record) is bytes else canonical(record)
    capability = TrainingAdmission.admit(admission, original)
    row = decode(original)
    checked = validated_admission(capability, row["record_digest"])
    lock, custody = checked["generation_lock"], checked["custody"]
    require(lock.get("authenticated_reward_policy") is True
            and custody.get("authenticated_training_exposure") is True,
            "REWARD_ADMISSION_AUTHORITY_REQUIRED")
    feedback = row["typed_feedback"]
    decision = feedback["reward_eligibility"]
    require(checked["record_bytes_digest"] == raw_digest(original)
            and lock["contract_digest"] == decision["contract_digest"]
            and lock["generation_id"] == decision["generation_id"]
            and lock["reward_event_id"] == decision["reward_event_id"]
            and checked["decision_scope"] == decision["credit_scope"]
            and checked["fresh_outcome"] == decision["outcome"]
            and decision["eligible"] is True,
            "REWARD_ADMISSION_DECISION_BINDING")
    decision["admission"] = {
        "format": "scicert-reward-fit-admission/1",
        "record": checked["record_digest"],
        "admission_receipt": checked["admission_digest"],
        "generation_manifest": lock["dependencies"]["generation_manifest"],
        "reviewer": lock["reviewer"],
        "trust_snapshot": checked["dependencies"]["trust_snapshot"],
        "partition": custody["partition"],
        "execution_observation_attested": False,
        "credit_granted": False,
    }
    return feedback


def evaluate_reward_eligibility(receipt: Any, contract: Any = None, generation_authority: Any = None,
                                *, execution: Any = None, admission: Any = None) -> dict[str, Any]:
    """Return a reasoned eligibility decision without upgrading its outcome."""
    if admission is not None:
        return _admitted_feedback(receipt, admission, contract, generation_authority, execution)["reward_eligibility"]
    contract = _contract(contract)
    authority = _authority(generation_authority, contract)
    execution = _execution(execution)
    verification_outcome, outcome = _normalized_outcome(receipt)
    decision = _reward_decision(contract, authority, receipt, execution, verification_outcome, outcome)
    decision.update(contract_digest=raw_digest(canonical(contract)),
                    generation_id=contract["generation_id"], qualification_status="NOT_QUALIFIED")
    return decision


def _scientific_exposure(selection, contract):
    from ..campaign.lineage import _exposure_declaration

    code = "SCIENTIFIC_EXPORT_EXPOSURE"
    require(type(selection) is tuple and len(selection) == 2, code)
    raw, pin = selection
    require(type(raw) is bytes and raw_digest(raw) == pin, code)
    record = _exposure_declaration(decode(raw))
    require(record["source"] == contract["source_digest"] == contract["root_digest"]
            and record["generation"] == contract["generation_id"], code)
    return record


def _scientific_chain_export(receipt, outcome, contract, exposure):
    from ..evidence.scientific_chain_handoff import (
        AFFINE_OBLIGATION, AFFINE_RESULT, AFFINE_SCOPE, NATIVE_RESULT, _role_coverage, proof_originals,
    )
    from ..evidence.scientific_chain_replay import NATIVE_SCOPE, PROFILE, SCOPES
    from ..evidence.scientific_chain_semantic import DISCOVERY_LIMITS, UNCERTAINTY_CHANNELS

    if receipt.get("profile") != PROFILE:
        require(exposure is None or receipt.get("status") in {"INVALID", "RESOURCE_LIMIT", "INTERNAL_ERROR"},
                "SCIENTIFIC_EXPORT_EXPOSURE_PROFILE")
        return None
    code = "SCIENTIFIC_EXPORT_SOURCE_SCOPE"
    science = outcome.get("scientific_result")
    scope = outcome.get("scope")
    native_affine = scope == AFFINE_SCOPE
    full_native = scope == NATIVE_SCOPE
    require(type(science) is dict and (scope in SCOPES or native_affine), code)
    uncertainties = science.get("uncertainties")
    require(type(uncertainties) is dict and set(uncertainties) == UNCERTAINTY_CHANNELS, code)
    stable = {key: value for key, value in science.items() if key != "resource_use"}
    require(raw_digest(canonical(stable, DISCOVERY_LIMITS)) == outcome.get("scientific_sha256")
            and outcome.get("packet_sha256") == receipt.get("source_digest")
            and outcome.get("original_source_sha256") == science.get("original_source_sha256")
            and outcome.get("original_claim_sha256") == science.get("original_request_sha256"), code)
    proof = None
    if native_affine or full_native:
        intake = outcome.get("geolean_intake")
        require(outcome.get("format") == (NATIVE_RESULT if full_native else AFFINE_RESULT)
                and outcome.get("requested_scope") == NATIVE_SCOPE
                and receipt.get("status") == outcome.get("status") == "OPEN"
                and outcome.get("kernel_checked") is True
                and outcome.get("unmet_obligations") == ([] if full_native else [AFFINE_OBLIGATION])
                and outcome.get("native_profile_replay_established") is full_native
                and all(outcome.get(key) is False for key in (
                    "empirical_validation_established", "training_credit_authorized",
                    "task_useful_accuracy_met", "training_readiness_established",
                )) and type(intake) is dict and intake.get("local_kernel_replay_established") is True, code)
        local = intake.get("local_conditional_replay")
        require(type(local) is dict and local.get("status") == "VERIFIER_OWNED_CONDITIONAL_REPLAY_CHECKED"
                and intake.get("candidate") == {"checker_build": outcome.get("checker_build"),
                                                "registry_digest": outcome.get("registry_digest")}
                and intake.get("scientific_sha256") == outcome.get("scientific_sha256")
                and local.get("proof_environment_sha256") == intake.get("proof_environment_sha256")
                and local.get("compiler_sha256") == intake.get("compiler_sha256")
                and type(local.get("axiom_audit")) is dict and local["axiom_audit"].get("passed") is True, code)
        for key in ("checker_build", "registry", "runner_sha256"):
            _digest(local.get(key), code)
        proof = {key: _digest(local.get(key), code) for key in (
            "canonical_report_sha256", "proof_environment_sha256", "compiler_sha256", "proof_source_sha256",
        )}
        proof["theorem"] = _text(local.get("theorem"), code)
        coverage = intake.get("original_branch_proofs")
        if full_native or coverage is not None or "proof_coverage" in outcome:
            branches = _role_coverage(local, intake.get("named_axiom_audits"), intake.get("claims"),
                                      science.get("supporting_document_digests"))
            expected = {"original_branch_proofs": branches}
            if full_native:
                require(outcome.get("expected_scientific_digest_matched") is True
                        and intake.get("expected_scientific_sha256") == outcome.get("scientific_sha256"), code)
                expected["proof_originals"] = proof_originals(intake)
            require(coverage == branches and outcome.get("proof_coverage") == expected, code)
            proof["original_branch_proofs"] = branches
            proof["geolean_checker_build"] = local["checker_build"]
            proof["geolean_registry"] = local["registry"]
            proof["geolean_runner_sha256"] = local["runner_sha256"]
            if full_native:
                proof["proof_originals"] = expected["proof_originals"]
    proof_key = "published_native_proof" if full_native else "published_affine_proof"
    require(exposure is not None or (scope != NATIVE_SCOPE and not native_affine), "SCIENTIFIC_EXPORT_EXPOSURE_REQUIRED")
    declaration = _scientific_exposure(exposure, contract) if exposure is not None else None
    return {
        "scope": scope,
        **({proof_key: proof} if proof is not None else {}),
        "scientific_sha256": outcome["scientific_sha256"],
        "original_source_sha256": outcome["original_source_sha256"],
        "original_claim_sha256": outcome["original_claim_sha256"],
        "observations": outcome["observations"],
        "target": science["target"],
        "identified_target_enclosure": science["identified_target_enclosure"],
        "uncertainties": uncertainties,
        "exposure": None if declaration is None else {
            "original_sha256": exposure[1], "declaration": declaration,
            "training_lineage_authenticated": False,
        },
    }


def export_training_feedback(receipt: Any, contract: Any = None, generation_authority: Any = None,
                             *, execution: Any = None, admission: Any = None,
                             scientific_exposure=None) -> dict[str, Any]:
    """Export typed outcome, exact scopes and bounded non-certifying feedback."""
    if admission is not None:
        require(scientific_exposure is None, "REWARD_ADMISSION_HOST_INPUTS")
        return _admitted_feedback(receipt, admission, contract, generation_authority, execution)
    contract = _contract(contract)
    authority = _authority(generation_authority, contract)
    execution = _execution(execution)
    verification_outcome, outcome = _normalized_outcome(receipt)
    decision = _reward_decision(contract, authority, receipt, execution, verification_outcome, outcome)
    normalized = decision["outcome"]
    decision.update(contract_digest=raw_digest(canonical(contract)),
                    generation_id=contract["generation_id"], qualification_status="NOT_QUALIFIED")
    cap = rational(contract["exploratory_feedback"]["maximum_score"])
    if normalized in {"PROVED", "CONDITIONAL"}:
        score = cap if decision["eligible"] else cap / 2
    elif normalized == "INCONCLUSIVE":
        score = cap / 4
    else:
        score = Fraction(0)
    empirical = sorted(set(
        [str(item) for item in outcome.get("not_established", [])]
        + (observed.LIMITATIONS if contract["required_profile"] == observed.PROFILE else [])
        + [str(item) for item in outcome.get("unmet_obligations", [])]
        + ([] if outcome.get("empirical_validation_established") is True
           else ["EMPIRICAL_VALIDATION_NOT_ESTABLISHED"])
    ))
    conditional_targets = _graph_conditional_targets(receipt.get("profile"), outcome)
    scientific_chain = _scientific_chain_export(receipt, outcome, contract, scientific_exposure)
    return {
        "format": EXPORT_FORMAT,
        "contract_id": contract["contract_id"],
        "contract_version": contract["version"],
        "contract_digest": raw_digest(canonical(contract)),
        "generation_id": contract["generation_id"],
        "outcome": normalized,
        "source_digest": receipt.get("source_digest"),
        "root_digest": receipt.get("root_digest", receipt.get("source_digest")),
        "request_digest": outcome.get("request_digest", outcome.get("request_sha256")),
        "profile": receipt.get("profile"),
        "kernel_checked": receipt.get("kernel_checked") is True,
        "kernel_scope": outcome.get("kernel_scope", receipt.get("kernel_checked_scope")),
        "native_profile_replay_established": outcome.get("native_profile_replay_established") is True,
        "empirical_obligations": empirical,
        **({"reported_conditional_targets": conditional_targets} if conditional_targets else {}),
        **({"reported_scientific_chain": scientific_chain} if scientific_chain is not None else {}),
        "reward_eligibility": decision,
        "exploratory_feedback": {
            "version": contract["exploratory_feedback"]["version"],
            "score": score,
            "maximum_score": cap,
            "bounded_by_task_contract": True,
            "certified_scientific_success": False,
        },
        "diagnostics": receipt.get("diagnostics", []),
        "qualification_status": "NOT_QUALIFIED",
    }
