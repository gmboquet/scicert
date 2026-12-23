"""Authenticate scientific adjudication of one prospectively selected held-out study."""

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..evidence.attestations import require_independent_reviewer
from ..evidence.geolean_handoff_common import LIMITS, MAX_ORIGINAL_BYTES, authenticate, fields
from ..evidence.workload_measurement import _digest
from ..numerics.rational import format_q, interval, rational


SELECTION = "scicert-empirical-generation-adjudication-selection/1"
PROTOCOL = "scicert-empirical-generation-adjudication-protocol/1"
DECISION = "scicert-empirical-generation-adjudication/1"
REFERENCE = "scicert-empirical-generation-independent-reference/1"
RESULT = "scicert-empirical-generation-adjudication-result/1"
STATEMENT = "scicert-empirical-generation-adjudication-statement/1"
FULL_SCOPE_SELECTION = "scicert-empirical-full-scope-decision-selection/1"
FULL_SCOPE_DECISION = "scicert-empirical-full-scope-decision/1"
FULL_SCOPE_CALCULATION = "scicert-empirical-full-scope-accuracy-calculation/1"
METRIC = "maximum-absolute-interval-discrepancy/v1"
PINS = ("member_selection_sha256", "protocol_sha256", "protocol_attestation_sha256",
        "decision_sha256", "decision_attestation_sha256")
_CODE = "EMPIRICAL_GENERATION_ADJUDICATION"
_EXECUTION_ROLES = ("selection_sha256", "observation_sha256", "attestation_sha256", "workload_report_sha256",
                    "tree_policy_sha256", "tree_start_sha256", "tree_session_sha256", "tree_terminal_sha256")


def statement(role, pin):
    require(role in ("protocol", "decision", "full-scope-decision") and _digest(pin), _CODE + "_SIGNATURE")
    return {"format": STATEMENT, "role": role, "document_sha256": pin}


def _reserve(occupied, *pins):
    require(all(map(_digest, pins)) and len(set(pins)) == len(pins) and occupied.isdisjoint(pins), _CODE + "_ALIASES")
    occupied.update(pins)


def _authority(pin, attestation, role, signer, purpose, trust, now, max_age, read, occupied):
    issuers = trust.issuers
    require(type(signer) is str and signer in issuers, _CODE + "_ISSUER")
    issuer = issuers[signer]
    require(issuer["valid_from"] <= now <= issuer["valid_until"], _CODE + "_ISSUER")
    clock, refs = authenticate(attestation, statement(role, pin), signer=signer, purpose=purpose, subject=pin,
                               trust=trust, now=now, max_age=max_age, read=read, occupied=occupied, prefix=_CODE)
    return {"signer": signer, "issued_at": clock, **refs}


def prepare_adjudication(selected, *, prospective, acquired, parties, owner, activated_at, acquisition_started_at,
                         reviewed_at, trust, now, max_age, read, occupied):
    """Authenticate the prospective criterion and the exact independent post-resource judgment."""
    _reserve(occupied, *(selected[key] for key in PINS[1:]))
    protocol_pin, decision_pin = selected["protocol_sha256"], selected["decision_sha256"]
    protocol = fields(decode(read(protocol_pin, LIMITS.bytes), LIMITS), (
        "format", "study", "metric", "maximum_absolute_error", "reference_method_sha256",
    ), _CODE + "_PROTOCOL")
    require(protocol["format"] == PROTOCOL and protocol["study"] == prospective and protocol["metric"] == METRIC
            and rational(protocol["maximum_absolute_error"]) >= 0, _CODE + "_PROTOCOL")
    protocol_auth = _authority(protocol_pin, selected["protocol_attestation_sha256"], "protocol", owner,
                               "protocol-commitment", trust, now, None, read, occupied)
    require(activated_at <= protocol_auth["issued_at"] < acquisition_started_at, _CODE + "_CHRONOLOGY")

    decision = fields(decode(read(decision_pin, LIMITS.bytes), LIMITS), (
        "format", "protocol_sha256", "member_selection_sha256", "originals", "reviewer", "disposition",
        "acquisition_independence", "reference_sha256",
    ), _CODE + "_DECISION")
    require(decision["format"] == DECISION and decision["protocol_sha256"] == protocol_pin
            and decision["member_selection_sha256"] == selected["member_selection_sha256"]
            and decision["originals"] == acquired and decision["disposition"] in ("SUPPORT", "DECLINE", "UNRESOLVED")
            and decision["acquisition_independence"] in ("AFFIRMED", "REJECTED", "UNRESOLVED")
            and (decision["disposition"] != "SUPPORT" or decision["reference_sha256"] is not None), _CODE + "_DECISION")
    reviewer = decision["reviewer"]
    decision_auth = _authority(decision_pin, selected["decision_attestation_sha256"], "decision", reviewer, "review",
                               trust, now, max_age, read, occupied)
    require_independent_reviewer(trust.issuers, reviewer, *parties)
    require(reviewed_at <= decision_auth["issued_at"], _CODE + "_CHRONOLOGY")

    method = protocol["reference_method_sha256"]
    reference_pin = decision["reference_sha256"]
    _reserve(occupied, method, *((reference_pin,) if reference_pin is not None else ()))
    read(method, LIMITS.bytes)
    reference = None
    if reference_pin is not None:
        reference = fields(decode(read(reference_pin, LIMITS.bytes), LIMITS), (
            "format", "protocol_sha256", "reference_method_sha256", "target", "source_sha256", "enclosure",
        ), _CODE + "_REFERENCE")
        require(reference["format"] == REFERENCE and reference["protocol_sha256"] == protocol_pin
                and reference["reference_method_sha256"] == method and reference["target"] == prospective["target"],
                _CODE + "_REFERENCE")
        interval(reference["enclosure"])
        _reserve(occupied, reference["source_sha256"])
        read(reference["source_sha256"], MAX_ORIGINAL_BYTES)
    return {"protocol": protocol, "protocol_sha256": protocol_pin, "protocol_authority": protocol_auth,
            "decision": decision, "decision_sha256": decision_pin, "decision_authority": decision_auth,
            "reference": reference}


def _reference_comparison(protocol, reference, projection):
    threshold = rational(protocol["maximum_absolute_error"])
    discrepancy = None
    if reference is not None and projection["target_enclosure"] is not None:
        lower, upper = interval(projection["target_enclosure"])
        ref_lower, ref_upper = interval(reference["enclosure"])
        discrepancy = max(abs(lower - ref_upper), abs(upper - ref_lower))
    comparison = {"metric": METRIC, "maximum_absolute_error": format_q(threshold),
                  "reference_enclosure": None if reference is None else reference["enclosure"],
                  "absolute_discrepancy_upper": None if discrepancy is None else format_q(discrepancy)}
    return comparison, discrepancy, threshold


def _scientific_reasons(decision, projection, discrepancy, threshold):
    reasons = list(projection["reasons"])
    if decision["disposition"] != "SUPPORT":
        reasons.append("INDEPENDENT_EMPIRICAL_REVIEW_" + decision["disposition"])
    if decision["acquisition_independence"] != "AFFIRMED":
        reasons.append("ACTUAL_ACQUISITION_INDEPENDENCE_UNESTABLISHED")
    if discrepancy is None:
        reasons.append("HELDOUT_REFERENCE_ACCURACY_UNAVAILABLE")
    elif discrepancy > threshold:
        reasons.append("HELDOUT_REFERENCE_ACCURACY_LIMIT_EXCEEDED")
    return reasons


def full_scope_accuracy_calculation(conditional, projection, resource):
    """Rebuild the exact calculation for the independent full-scope decision."""
    code = _CODE + "_FULL_SCOPE_RESOURCE"
    require(type(resource) is dict and resource.get("current_type_result_matched") is True, code)
    scope = fields(resource.get("recorded_full_scope"), (
        "request_sha256", "return_sha256", "proposition_approval_sha256", "proof_capture_sha256",
        "type_receipt_sha256", "type_result_sha256",
    ), code)
    require(all(map(_digest, (*scope.values(), *(resource.get(role) for role in _EXECUTION_ROLES)))), code)
    study = {"member_selection_sha256": conditional["decision"]["member_selection_sha256"],
             "protocol_sha256": conditional["protocol_sha256"],
             "protocol_attestation_sha256": conditional["protocol_authority"]["attestation_sha256"],
             "conditional_decision_sha256": conditional["decision_sha256"],
             "conditional_decision_attestation_sha256": conditional["decision_authority"]["attestation_sha256"]}
    execution = {"native_proof": scope, "process_tree": {role: resource[role] for role in _EXECUTION_ROLES}}
    comparison, _, _ = _reference_comparison(conditional["protocol"], conditional["reference"], projection)
    return {"format": FULL_SCOPE_CALCULATION, "study": study, "execution": execution,
            "reference_sha256": conditional["decision"]["reference_sha256"],
            "target_enclosure": projection["target_enclosure"], "comparison": comparison}


def review_full_scope_decision(selection_pin, *, conditional, projection, resource, parties,
                               trust, now, max_age, read, occupied):
    """Authenticate a new scientific decision over one independently measured full proof."""
    code = _CODE + "_FULL_SCOPE_DECISION"
    selection = fields(decode(read(selection_pin, LIMITS.bytes), LIMITS), (
        "format", "member_selection_sha256", "decision_sha256", "decision_attestation_sha256",
    ), code + "_SELECTION")
    calculation = full_scope_accuracy_calculation(conditional, projection, resource)
    require(selection["format"] == FULL_SCOPE_SELECTION
            and selection["member_selection_sha256"] == calculation["study"]["member_selection_sha256"], code + "_SELECTION")
    decision_pin, attestation_pin = (selection[key] for key in ("decision_sha256", "decision_attestation_sha256"))
    _reserve(occupied, decision_pin, attestation_pin)
    decision = fields(decode(read(decision_pin, LIMITS.bytes), LIMITS), (
        "format", "study", "execution", "reference_sha256", "calculation_sha256", "reviewer", "disposition",
        "acquisition_independence",
    ), code)
    require(decision["format"] == FULL_SCOPE_DECISION
            and all(decision[key] == calculation[key] for key in ("study", "execution", "reference_sha256"))
            and decision["disposition"] in ("SUPPORT", "DECLINE", "UNRESOLVED")
            and decision["acquisition_independence"] in ("AFFIRMED", "REJECTED", "UNRESOLVED")
            and (decision["disposition"] != "SUPPORT" or conditional["reference"] is not None), code)
    reviewer = decision["reviewer"]
    signed = _authority(decision_pin, attestation_pin, "full-scope-decision", reviewer, "review", trust, now, max_age,
                        read, occupied)
    require_independent_reviewer(trust.issuers, reviewer, resource["observer"], *parties)
    require(max(resource["issued_at"], conditional["decision_authority"]["issued_at"]) <= signed["issued_at"],
            code + "_CHRONOLOGY")
    calculation_pin = decision["calculation_sha256"]
    _reserve(occupied, calculation_pin)
    require(read(calculation_pin, LIMITS.bytes) == canonical(calculation, LIMITS), code + "_CALCULATION")
    _, discrepancy, threshold = _reference_comparison(conditional["protocol"], conditional["reference"], projection)
    reasons = _scientific_reasons(decision, projection, discrepancy, threshold)
    if projection.get("study_sampling") != "actual" and "NON_ACTUAL_ACQUISITION" not in reasons:
        reasons.append("NON_ACTUAL_ACQUISITION")
    return {"status": "AUTHENTICATED_FULL_SCOPE_SCIENTIFIC_DECISION", "selection_sha256": selection_pin,
            "decision_sha256": decision_pin, "decision_authority": signed, "calculation_sha256": calculation_pin,
            "received_scientific_disposition": decision["disposition"], "scoped_empirical_support": not reasons,
            "reasons": reasons, "reward_event_consumed": False, "training_credit_granted": False}


def full_scope_reward_reasons(verified, observed, decision):
    """Give refusal reasons for the joined full-scope authority over the selected event."""
    reasons = list(decision["reasons"])
    if not (decision["status"] == "AUTHENTICATED_FULL_SCOPE_SCIENTIFIC_DECISION"
            and decision["received_scientific_disposition"] == "SUPPORT" and decision["scoped_empirical_support"] is True):
        if not reasons:
            reasons.append("FULL_SCOPE_EMPIRICAL_SUPPORT_UNESTABLISHED")
    if not (verified["status"] == "VERIFIER_OWNED_EMPIRICAL_THEOREM_TYPES_CHECKED"
            and verified["local_kernel_replay_established"] is True
            and observed["current_type_result_matched"] is True):
        reasons.append("FULL_SCOPE_NATIVE_PROOF_UNESTABLISHED")
    if not (observed["status"] == "PROCESS_TREE_BUDGET_CHECKED" and observed["resource_budget_established"] is True
            and observed["cleanup_complete"] is True and observed["limits_exceeded"] == []):
        reasons.append("FULL_SCOPE_PROCESS_TREE_BUDGET_UNESTABLISHED")
    return reasons


def adjudicated_result(checked, projection, resources, *, member_receipt, received_native_outcome):
    """Compare the original native enclosure with the independent reference and preserve authority."""
    decision, reference = checked["decision"], checked["reference"]
    comparison, discrepancy, threshold = _reference_comparison(checked["protocol"], reference, projection)
    reasons = _scientific_reasons(decision, projection, discrepancy, threshold)
    supported = not reasons
    if not (resources["resource_budget_established"] is True and resources["cleanup_complete"] is True
            and resources["status"] == "PROCESS_TREE_BUDGET_CHECKED" and resources["limits_exceeded"] == []):
        reasons.append("VERIFIER_PROCESS_TREE_BUDGET_UNESTABLISHED")
    if received_native_outcome != "PROVED":
        reasons.append("EMPIRICAL_PROVED_OUTCOME_REQUIRED")
    return {
        "format": RESULT, "eligibility": "REFUSED" if reasons else "ELIGIBLE",
        "received_native_outcome": received_native_outcome,
        "received_scientific_disposition": decision["disposition"], "scoped_empirical_support": supported,
        "reasons": reasons, "member_receipt_sha256": raw_digest(canonical(member_receipt, LIMITS)),
        "member_receipt": member_receipt, "protocol_sha256": checked["protocol_sha256"],
        "decision_sha256": checked["decision_sha256"], "protocol_authority": checked["protocol_authority"],
        "decision_authority": checked["decision_authority"], "reference_sha256": decision["reference_sha256"],
        "reference_source_sha256": None if reference is None else reference["source_sha256"],
        "comparison": comparison,
        "reward_event_consumed": False, "training_credit_granted": False, "weight_update_authorized": False,
        "promotion_authorized": False,
    }
