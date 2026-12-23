"""Model-conditional interval supervision from an independently reviewed inventory.

The fit task selects features of the original initial/boundary-value problem.
The training record contains no scalar label, including when its endpoints
coincide. Custody reserves all scientific inputs before the workflow opens them.
"""
from collections.abc import Mapping
from dataclasses import dataclass
import re

from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require
from scicert.numerics.rational import format_q, rational
from . import numerical_requirement as numerical

PROFILE = "routed-inventory-interval/v1"
REQUEST = "scicert-routed-interval-training-request/1"
BACKEND = "host-python/routed-inventory"
KERNEL_SCOPE = "HOST_CHECKED_ROUTED_INVENTORY_INTERVAL"
VALUE_STATUS = "VERIFIED_NUMERICAL_INTERVAL"
ORIGIN_SCOPE = "ROUTED_INVENTORY_NUMERICAL_ENCLOSURE"
CLAIM_SCOPE = "model-conditional-routed-inventory-endpoint-interval"
CREDIT_SCOPE = "numerical-interval-supervision/v1"
ASSUMPTIONS = ["ADOPTED_MODEL_AND_ROUTING_LAW"]
LIMITATIONS = ["EMPIRICAL_VALIDATION_NOT_ESTABLISHED", "NATIVE_PROOF_NOT_ESTABLISHED",
               "PHYSICAL_QUALIFICATION_NOT_ESTABLISHED", "NO_POINT_LABEL_ASSIGNED"]
FEATURES = ("window_start_seconds", "window_end_seconds", "duration_seconds",
            "initial_inventory_lower_si", "initial_inventory_upper_si")


@dataclass(frozen=True)
class NumericalReviewOriginals:
    """Independent criterion, attestation envelopes and content-addressed originals."""
    criterion: bytes
    adoption: bytes
    review: bytes
    attachments: Mapping[str, bytes]


def validate_request(q):
    fields = {"format", "source_digest", "request_id", "target_id", "registered_id", "claim", "intended_use", "features"}
    require(type(q) is dict and set(q) == fields and q["format"] == REQUEST, "ROUTED_TRAINING_REQUEST")
    require(type(q["registered_id"]) is str and re.fullmatch(r"numerical:[0-9a-f]{64}", q["registered_id"]),
            "ROUTED_TRAINING_CRITERION")
    for key in ("source_digest", "claim", "intended_use"):
        numerical._hash(q[key])
    require(all(type(q[k]) is str and q[k] and q[k].strip() == q[k] for k in ("request_id", "target_id")),
            "ROUTED_TRAINING_REQUEST")
    features = q["features"]
    require(type(features) is list and features and all(type(f) is str and f in FEATURES for f in features)
            and len(set(features)) == len(features), "ROUTED_TRAINING_FEATURES")


def _material(q, originals, custody):
    require(type(originals) is NumericalReviewOriginals and isinstance(originals.attachments, Mapping)
            and all(type(v) is bytes for v in (originals.adoption, originals.review, originals.criterion)),
            "ROUTED_TRAINING_REVIEW_ORIGINALS")
    require(q["registered_id"] == numerical.requirement_id(originals.criterion), "ROUTED_TRAINING_CRITERION")
    doc = numerical._criterion(originals.criterion)
    s, target = doc["subject"], doc["target"]
    require(s["source"] == q["source_digest"] and target["claim"] == q["claim"] and target["intended_use"] == q["intended_use"]
            and target["target"] == q["target_id"], "ROUTED_TRAINING_SCOPE")
    # A stale/unsigned review must not burn future holdout eligibility for an
    # unopened input. The full gate rechecks this same authority during replay.
    require(doc["valid_from"] <= custody.now <= doc["valid_until"], "ROUTED_TRAINING_CRITERION_UNSATISFIED")
    signatures = numerical._approved(originals.criterion, doc, {"adopter": decode(originals.adoption), "reviewer": decode(originals.review)},
        originals.attachments, custody.trust, custody.now, custody.max_age)
    # Every raw scientific document the workflow can see is in the signed
    # inventory. Reserve the complete set, even if a later stage is inconclusive.
    sources = {s["source"], s["request"], *s["dependencies"], *s["originals"], raw_digest(originals.criterion)}
    numerical._current(sources | signatures | {q["registered_id"], q["claim"], q["intended_use"], s["checker_build"],
                                                target["frame"], target["time_datum"]}, custody.trust)
    return s, sources


def _outcome(q, originals, custody, subject):
    store = originals.attachments
    decision = numerical.evaluate_numerical_gate(originals.criterion, registered_id=q["registered_id"],
        claim=q["claim"], scope=q["intended_use"], adoption=decode(originals.adoption), review=decode(originals.review),
        attachments=store, trust=custody.trust, now=custody.now, max_age=custody.max_age)
    require(decision["state"] == "SATISFIED" and decision["selected_requirement_satisfied"] is True,
            "ROUTED_TRAINING_CRITERION_UNSATISFIED", decision["reason"])
    target = decision["target"]
    # Reopen only pinned originals for the features. No selected endpoint,
    # acceptance/test result, or post-integration data can supply a coordinate.
    routing = decode(numerical._file(store, subject["request"]))
    law = decode(numerical._file(store, routing["routing_law_digest"]))
    start, end = target["window"]
    features = dict(zip(FEATURES, (start, end, format_q(rational(end) - rational(start)), *law["initial_interval"]), strict=True))
    chart = {"chart": "si-reference-difference", "dimension": target["unit"], "scale": "1/1", "offset": "0/1"}
    meaning = {"target_id": q["target_id"], "quantity": chart, "claim": q["claim"], "intended_use": q["intended_use"],
               "registered_id": q["registered_id"], "binding": subject["binding"],
               **{k: target[k] for k in ("field", "window", "time_unit", "time_datum", "frame", "admissible_interval", "maximum_width")}}
    lo, hi = decision["endpoint_interval"]
    enclosure = {"lower": lo, "upper": hi}
    roots = {"source": subject["source"], "routing_request": subject["request"], "signed_criterion": decision["criterion"],
             "numerical_witness": decision["recomputed_witness"], "workflow": decision["workflow_identity"]}
    receipt = {"profile": PROFILE, "status": "CONDITIONAL", "kernel_checked": False,
               "source_digest": subject["source"], "root_digest": subject["source"],
               "outcome": {"status": "CONDITIONAL", "request_id": q["request_id"], "request_digest": raw_digest(canonical(q)),
                           "target": meaning, "recorded_features": [features[k] for k in q["features"]],
                           "verified_interval_supervision": True, "kernel_scope": KERNEL_SCOPE, "assumptions": list(ASSUMPTIONS),
                           "identified_target_enclosure": enclosure, "identified_target_width": decision["enclosure_width"],
                           "maximum_useful_width": target["maximum_width"], "task_useful_accuracy_met": True,
                           "numerical_error_upper": None, "risk_upper": None, "supporting_document_digests": roots,
                           "native_profile_replay_established": False, "empirical_validation_established": False,
                           "actual_study_sampling_established": False, "not_established": list(LIMITATIONS)}}
    return receipt, decision["authority_dependencies"]


def _hash(value):
    return raw_digest(canonical(value))


def reconstruct(inputs, expected=None, *, reserved_connection=None):
    """Prepare or independently re-admit one interval row from current host materials."""
    from scicert.campaign.generation_manifest import verify_generation
    from .training_admission import AdmissionCustody, AdmissionInputs, FORMAT, OBSERVATION_FORMAT, _checker, _fit_custody, _object
    from .training import export_training_feedback
    from .training_import import export_training_record

    require(type(inputs) is AdmissionInputs and type(inputs.custody) is AdmissionCustody and type(inputs.generation_manifest) is bytes,
            "ROUTED_TRAINING_SIGNED_GENERATION_REQUIRED")
    require(inputs.measurement_origin is None and inputs.native_backend is None
            and inputs.acquisition_attachments is None, "ROUTED_TRAINING_UNEXPECTED_EVIDENCE")
    _checker(inputs.checker_build)
    require(type(inputs.source) is bytes, "ROUTED_TRAINING_SOURCE")
    q, contract, authority, observation, execution = map(_object, (inputs.request, inputs.contract, inputs.authority,
                                                                 inputs.observation, inputs.execution))
    validate_request(q)
    source_id = raw_digest(inputs.source)
    require(set(observation) == {"format", "record_id", "proof_source_digest", "request_digest", "source", "target_id",
                                 "features", "value", "value_status", "exposure", "origin", "claim_scope"}
            and observation["format"] == OBSERVATION_FORMAT and observation["target_id"] == q["target_id"]
            and observation["value"] is None and observation["value_status"] == VALUE_STATUS
            and observation["source"] == {"source_digest": source_id, "root_digest": source_id}
            and observation["origin"] == {"synthetic": True, "evidence_scope": ORIGIN_SCOPE, "qualification_status": "NOT_QUALIFIED"}
            and observation["claim_scope"] == CLAIM_SCOPE, "ROUTED_TRAINING_OBSERVATION")
    require(source_id == q["source_digest"] == observation["proof_source_digest"] == contract.get("source_digest") == contract.get("root_digest")
            and _hash(q) == observation["request_digest"] == contract.get("request_digest") and contract.get("required_profile") == PROFILE
            and authority.get("current") is True and authority.get("generation_id") == contract.get("generation_id"),
            "ROUTED_TRAINING_SOURCE_REQUEST")
    require(type(observation["exposure"]) is dict and set(observation["exposure"]) == {"exposure_id", "partition"}
            and observation["exposure"].get("partition") == "fit", "TRAINING_ADMISSION_FIT_PARTITION_REQUIRED")
    custody = inputs.custody
    scope, custody_dependencies = _fit_custody(observation["exposure"], inputs, authority, source_id)
    subject, sources = _material(q, inputs.numerical_review, custody)
    require(subject["checker_build"] == inputs.checker_build, "TRAINING_ADMISSION_CHECKER")
    lock = verify_generation(inputs.generation_manifest, ledger=custody.ledger, generation=authority["generation_id"],
                             trust=custody.trust, now=custody.now, max_age=custody.max_age, request=inputs.request,
                             contract=inputs.contract, partition=scope["partition"])
    # Atomically exclude reserved/held-out members and their parents before opening raw integrations.
    closure, origin_authorities = custody.ledger.register_fit_inputs(observation["exposure"]["exposure_id"], sources, custody.trust,
        now=custody.now, max_age=custody.max_age, return_authority=True, reserved_connection=reserved_connection)
    fresh, review_authorities = _outcome(q, inputs.numerical_review, custody, subject)
    outcome = fresh["outcome"]
    require(canonical(observation["features"]) == canonical(outcome["recorded_features"]), "ROUTED_TRAINING_FEATURES")
    feedback = export_training_feedback(fresh, contract, authority, execution=execution)
    decision = feedback["reward_eligibility"]
    require(decision["eligible"] is True, "TRAINING_ADMISSION_INELIGIBLE", ", ".join(decision["reasons"]))
    target = {k: observation[k] for k in ("target_id", "features", "value", "value_status")}
    target["identified_target_enclosure"] = outcome["identified_target_enclosure"]
    uncertainty = {k: outcome[k] for k in ("identified_target_width", "numerical_error_upper", "risk_upper")}
    provenance = {**observation["source"], "numerical_target": outcome["target"], "features": q["features"],
                  "numerical_witness": outcome["supporting_document_digests"]["numerical_witness"]}
    record = export_training_record(feedback, contract, authority, record_id=observation["record_id"], source=provenance,
                                    target=target, exposure=observation["exposure"], origin=observation["origin"],
                                    uncertainty={**uncertainty, "status": "OBSERVED", "contract_ceilings": contract["ceilings"]},
                                    execution=execution, claim_scope=CLAIM_SCOPE)
    require(expected is None or canonical(expected) == canonical(record), "TRAINING_ADMISSION_ROW_MISMATCH")
    deps = {"proof": _hash(fresh), "checker": inputs.checker_build, "source": closure, "fit_input_authority": origin_authorities,
            "exposure": [_hash(observation["exposure"]), observation["exposure"]["exposure_id"]],
            "generation": [raw_digest(inputs.authority), authority["generation_id"]],
            "contract": sorted({raw_digest(inputs.contract), _hash(contract)}), "request": sorted({raw_digest(inputs.request), _hash(q)}),
            "observation": raw_digest(inputs.observation), "execution": raw_digest(inputs.execution), "feedback": _hash(record["typed_feedback"]),
            "numerical_authority": review_authorities, **custody_dependencies, **lock["dependencies"]}
    excluded = custody.trust.withdrawn | custody.trust.advisories
    all_ids = {i for value in deps.values() for i in (value if type(value) is list else [value])}
    require(not (all_ids | {record["record_id"], record["record_digest"], q["target_id"]}).intersection(excluded),
            "TRAINING_ADMISSION_INPUT_WITHDRAWN")
    _checker(inputs.checker_build)
    body = {"format": FORMAT, "record_id": record["record_id"], "record_digest": record["record_digest"],
            "record_bytes_digest": _hash(record), "dependencies": deps, "verified_profile": PROFILE,
            "fresh_outcome": feedback["outcome"], "custody": scope, "generation_lock": lock, "decision_scope": CREDIT_SCOPE,
            "claim_scope": record["claim_scope"], "kernel_scope": KERNEL_SCOPE, "target": target,
            "source_roots": outcome["supporting_document_digests"],
            "supervision": {"kind": "model-conditional-numerical-interval", "interval": outcome["identified_target_enclosure"],
                            "quantity": outcome["target"]["quantity"], "target_scope": outcome["target"],
                            "feature_names": q["features"], "point_identified": False, "empirical_ground_truth": False,
                            "exact_identified_set_established": False,
                            "degenerate_interval": outcome["identified_target_width"] == "0/1"},
            "qualification_status": "NOT_QUALIFIED", "credit_granted": False}
    return record, {**body, "admission_digest": _hash(body)}
