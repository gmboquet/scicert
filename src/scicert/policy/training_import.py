"""Versioned training records, no-update consumption and durable independently admitted releases."""
from __future__ import annotations

import argparse
from contextlib import contextmanager
from copy import deepcopy
from fractions import Fraction
import re
import shlex
import sqlite3
import sys
from typing import Any, Iterable, Mapping

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.measures import unit as measure_unit
from ..numerics.rational import format_q, interval, rational
from .training import AUTHORITY_FORMAT, CONTRACT_FORMAT, EXPORT_FORMAT
from .training_ancestry import GRAPH_SCHEMA, TrainingAncestry
from . import native_scalar_training as native_scalar
from . import observed_training as observed_scalar
from . import routed_interval_training as routed_interval


RECORD_FORMAT = "scicert-training-record/0.1"
RECORD_INTERVAL_FORMAT = "scicert-training-record/0.2"
BATCH_FORMAT = "scicert-training-record-batch/0.1"
CONSUMPTION_FORMAT = "scicert-training-consumption/0.1"
RECEIPT_FORMAT = "scicert-training-consumption-receipt/0.1"
EXPORTER_VERSION = "scicert-policy-training-exporter/0.1"
CONSUMER_VERSION = "scicert-no-update-dataset-loader/0.1"


def _object(value: Any, code: str) -> dict[str, Any]:
    require(type(value) is dict, code)
    return deepcopy(value)


def _text(value: Any, code: str) -> str:
    require(type(value) is str and bool(value), code)
    return value


def _identity_set(values: Iterable[str], code: str) -> frozenset[str]:
    require(type(values) in {set, frozenset, list, tuple}, code)
    values = tuple(values)
    require(all(type(value) is str and value for value in values), code)
    require(len(set(values)) == len(values), code)
    return frozenset(values)


def _record_refusals(value: Mapping[str, Iterable[str]] | None) -> dict[str, list[str]]:
    """Validate host-computed, record-digest-bound current-use refusals."""
    if value is None:
        return {}
    require(isinstance(value, Mapping), "RECORD_REFUSALS")
    result = {}
    for record_digest, reasons in value.items():
        require(type(record_digest) is str and record_digest.startswith("sha256:")
                and len(record_digest) == 71, "RECORD_REFUSAL_IDENTITY")
        reasons = _identity_set(reasons, "RECORD_REFUSAL_REASONS")
        require(bool(reasons), "RECORD_REFUSAL_REASONS")
        result[record_digest] = sorted(reasons)
    return result


def _require_general_origin(origin):
    """Keep controlled archive observations with their original provenance checker."""
    require(type(origin) is dict, "TRAINING_ORIGIN_REQUIRED")
    require("retained_run_provenance" not in origin
            and origin.get("evidence_scope") != "RETAINED_CONTROLLED_SYNTHETIC_RUN",
            "TRAINING_APPLICATION_REQUIRED", "Use the selected archive adapter for this training record")


def _reward_identity(record: dict[str, Any]) -> str | None:
    """Keep the producer refusal visible while indexing projections by observation."""
    if "retained_run_provenance" in record["origin"]:
        return None
    return _text(record["reward_eligibility"].get("reward_event_id"), "TRAINING_REWARD_EVENT_BINDING")


def _withdrawal_reasons(record, withdrawn_sources, withdrawn_generations):
    source = record["source"]
    sources = {source.get(name) for name in
               ("source_digest", "root_digest", "source_observation_id",
                "record_id", "specimen_identity")} - {None}
    generations = {record["generation"]["generation_id"]}
    proof = record["origin"].get("retained_run_provenance")
    if proof is not None:
        sources.update(proof["originals"].values())
        sources.add(proof["sample_observation_digest"])
        sources.update(proof["source_parents"])
        generations.add(record["exposure"]["generation_declaration_digest"])
    reasons = []
    if sources & withdrawn_sources:
        reasons.append("WITHDRAWN_SOURCE")
    if generations & withdrawn_generations:
        reasons.append("WITHDRAWN_GENERATION")
    return reasons


def _records_requiring_admission(
    records: Iterable[dict[str, Any]],
    prior_records: Mapping[str, str],
    prior_rewards: Mapping[str, str],
    admitted_records: Iterable[str] = (),
) -> list[dict[str, Any]]:
    """Preflight duplicate identities before admission can reread source custody.

    Exact replays with retained admission need no fresh resolution because they
    cannot be consumed or credited again. A duplicate first imported without
    admission may still be reconstructed later to register its release ancestry.
    Conflicting identities fail before any incoming row is resolved; per-row
    checks remain in place to protect against concurrent durable-store changes.
    """
    records = list(records)
    seen_records = dict(prior_records)
    seen_rewards = dict(prior_rewards)
    admitted = set(admitted_records)
    fresh = []
    for record in records:
        record_id = record["record_id"]
        digest = record["record_digest"]
        reward_id = _reward_identity(record)
        prior_record = seen_records.get(record_id)
        prior_reward = seen_rewards.get(reward_id)
        for identity, prior in ((record_id, prior_record), (reward_id, prior_reward)):
            if prior is not None and prior != digest:
                raise VerificationError("CONFLICTING_DUPLICATE_IDENTITY", identity)
        seen_records[record_id] = digest
        if reward_id is None:
            continue
        if (prior_record == digest or prior_reward == digest) and digest in admitted:
            continue
        fresh.append(record)
        admitted.add(digest)
        seen_rewards[reward_id] = digest
    return fresh


def _json(value: Any) -> Any:
    """Normalize exact rationals, then cross the canonical JSON boundary."""
    import json
    if isinstance(value, Fraction):
        return format_q(value)
    if type(value) is list:
        return [_json(item) for item in value]
    if type(value) is dict:
        return {key: _json(item) for key, item in value.items()}
    return json.loads(canonical(value))


def _claim_scope(feedback: dict[str, Any], scope: str) -> dict[str, Any]:
    decision = feedback["reward_eligibility"]
    return {
        "scope": _text(scope, "TRAINING_CLAIM_SCOPE"),
        "outcome": feedback["outcome"],
        "qualification_status": feedback["qualification_status"],
        "kernel_checked": feedback["kernel_checked"],
        "kernel_scope": feedback["kernel_scope"],
        "native_profile_replay_established": feedback["native_profile_replay_established"],
        "empirical_obligations": deepcopy(feedback["empirical_obligations"]),
        "exploratory_feedback": deepcopy(feedback["exploratory_feedback"]),
        "assumptions": deepcopy(decision["assumptions"]),
    }


def _target_format(row):
    """An interval label has a distinct wire format even when its bounds coincide."""
    target = row["target"]
    require(type(target) is dict and set(target) == {"target_id", "features", "value", "value_status",
                                                     "identified_target_enclosure"}, "TRAINING_TARGET_FIELDS")
    require(type(target["features"]) is list and target["features"], "TRAINING_FEATURES")
    for feature in target["features"]:
        rational(feature)
    feedback, decision, checker = row["typed_feedback"], row["reward_eligibility"], row["checker"]
    scope, task, origin, source = row["claim_scope"], row["task"], row["origin"], row["source"]
    require(all(type(part) is dict for part in (feedback, decision, checker, scope, task, origin, source)), "TRAINING_RECORD_FIELDS")
    markers = [
        target["value_status"] == routed_interval.VALUE_STATUS,
        feedback.get("profile") == routed_interval.PROFILE, decision.get("profile") == routed_interval.PROFILE,
        checker.get("profile") == routed_interval.PROFILE, scope.get("scope") == routed_interval.CLAIM_SCOPE,
        task.get("credit_scope") == routed_interval.CREDIT_SCOPE, decision.get("credit_scope") == routed_interval.CREDIT_SCOPE,
        feedback.get("kernel_scope") == routed_interval.KERNEL_SCOPE, decision.get("kernel_scope") == routed_interval.KERNEL_SCOPE,
        scope.get("kernel_scope") == routed_interval.KERNEL_SCOPE, checker.get("required_kernel_scope") == routed_interval.KERNEL_SCOPE,
        checker.get("required_backend") == routed_interval.BACKEND, origin.get("evidence_scope") == routed_interval.ORIGIN_SCOPE,
    ]
    execution = checker.get("execution")
    if type(execution) is dict:
        markers.extend((execution.get("backend") == routed_interval.BACKEND, execution.get("profile") == routed_interval.PROFILE,
                        checker.get("observed_backend") == routed_interval.BACKEND))
    has_provenance = "numerical_target" in source or "numerical_witness" in source
    if has_provenance or any(markers) or checker.get("observed_backend") == routed_interval.BACKEND or row.get("format") == RECORD_INTERVAL_FORMAT:
        require(all(markers), "TRAINING_INTERVAL_PROFILE_BINDING")
        require(type(execution) is dict or (execution is None and checker.get("observed_backend") is None),
                "TRAINING_INTERVAL_PROFILE_BINDING")
        require(target["value"] is None, "TRAINING_INTERVAL_POINT_LABEL")
        interval(target["identified_target_enclosure"])
        if has_provenance:
            scientific_target, witness = source.get("numerical_target"), source.get("numerical_witness")
            require(type(scientific_target) is dict and scientific_target.get("target_id") == target["target_id"]
                    and type(witness) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", witness),
                    "TRAINING_INTERVAL_PROVENANCE")
            chart = scientific_target.get("quantity")
            require(type(chart) is dict and chart.get("chart") == "si-reference-difference", "TRAINING_SUPERVISION_CHART")
            _output_coordinates(chart)
        return RECORD_INTERVAL_FORMAT
    rational(target["value"])
    return RECORD_FORMAT


def export_training_record(
    typed_feedback: Any,
    reward_contract: Any,
    generation_authority: Any,
    *,
    record_id: str,
    source: Any,
    target: Any,
    uncertainty: Any,
    exposure: Any,
    origin: Any,
    execution: Any = None,
    claim_scope: str = "policy-bounded-no-update-consumption-only",
) -> dict[str, Any]:
    """Bind explicit example provenance to an existing typed eligibility export.

    No eligibility rule is evaluated here. Missing observations must be explicit
    null/unavailable values in the supplied provenance, never inferred defaults.
    """
    feedback = _object(typed_feedback, "TRAINING_FEEDBACK_REQUIRED")
    contract = _object(reward_contract, "REWARD_CONTRACT_REQUIRED")
    authority = _object(generation_authority, "GENERATION_AUTHORITY_REQUIRED")
    require(feedback.get("format") == EXPORT_FORMAT, "TRAINING_FEEDBACK_FORMAT")
    require(contract.get("format") == CONTRACT_FORMAT, "REWARD_CONTRACT_FORMAT")
    require(authority.get("format") == AUTHORITY_FORMAT, "GENERATION_AUTHORITY_FORMAT")
    decision = _object(feedback.get("reward_eligibility"), "REWARD_ELIGIBILITY_REQUIRED")
    require(type(decision.get("eligible")) is bool, "REWARD_ELIGIBILITY_REQUIRED")
    require(type(decision.get("reasons")) is list
            and all(type(reason) is str and reason for reason in decision["reasons"]),
            "REWARD_REFUSAL_REASONS")
    require(feedback.get("contract_digest") == raw_digest(canonical(contract)),
            "TRAINING_CONTRACT_BINDING")
    require(authority.get("contract_digest") == feedback["contract_digest"],
            "TRAINING_GENERATION_CONTRACT_BINDING")
    require(feedback.get("generation_id") == contract.get("generation_id")
            == authority.get("generation_id") == decision.get("generation_id"),
            "TRAINING_GENERATION_BINDING")
    for name in ("source_digest", "root_digest", "request_digest"):
        require(feedback.get(name) == decision.get(name) == contract.get(name),
                "TRAINING_DECISION_BINDING")
    require(decision.get("reward_event_id") == contract.get("reward_event_id"),
            "TRAINING_REWARD_EVENT_BINDING")

    source = _object(source, "TRAINING_SOURCE_REQUIRED")
    target = _object(target, "TRAINING_TARGET_REQUIRED")
    uncertainty = _object(uncertainty, "TRAINING_UNCERTAINTY_REQUIRED")
    exposure = _object(exposure, "TRAINING_EXPOSURE_REQUIRED")
    origin = _object(origin, "TRAINING_ORIGIN_REQUIRED")
    _require_general_origin(origin)
    require(source.get("source_digest") == decision["source_digest"]
            and source.get("root_digest") == decision["root_digest"],
            "TRAINING_SOURCE_BINDING")
    require(set(target) == {"target_id", "features", "value", "value_status",
                            "identified_target_enclosure"}, "TRAINING_TARGET_FIELDS")
    _text(target["target_id"], "TRAINING_TARGET_IDENTITY")
    _text(target["value_status"], "TRAINING_TARGET_STATUS")
    require(set(uncertainty) == {"status", "numerical_error_upper",
                                 "identified_target_width", "risk_upper",
                                 "contract_ceilings"}, "TRAINING_UNCERTAINTY_FIELDS")
    require(uncertainty["status"] in {"OBSERVED", "UNAVAILABLE"},
            "TRAINING_UNCERTAINTY_STATUS")
    require(uncertainty["contract_ceilings"] == contract.get("ceilings"),
            "TRAINING_UNCERTAINTY_CONTRACT")
    for name in ("numerical_error_upper", "identified_target_width", "risk_upper"):
        if uncertainty[name] is not None:
            rational(uncertainty[name])
    if uncertainty["status"] == "UNAVAILABLE":
        require(all(uncertainty[name] is None for name in
                    ("numerical_error_upper", "identified_target_width", "risk_upper")),
                "TRAINING_UNCERTAINTY_UNAVAILABLE")
    _text(exposure.get("exposure_id"), "TRAINING_EXPOSURE_IDENTITY")
    require(type(origin.get("synthetic")) is bool, "TRAINING_ORIGIN_SYNTHETIC")
    _text(origin.get("evidence_scope"), "TRAINING_ORIGIN_SCOPE")
    require(origin.get("qualification_status") == "NOT_QUALIFIED",
            "TRAINING_ORIGIN_QUALIFICATION")

    checker = {
        "profile": feedback.get("profile"),
        "required_backend": contract.get("required_backend"),
        "required_kernel_scope": contract.get("required_kernel_scope"),
        "observed_backend": execution.get("backend") if type(execution) is dict else None,
        "execution": deepcopy(execution),
    }
    task = {
        "task_id": contract.get("task_id"),
        "contract_id": contract.get("contract_id"),
        "contract_version": contract.get("version"),
        "contract_digest": feedback["contract_digest"],
        "request_digest": decision["request_digest"],
        "credit_scope": decision.get("credit_scope"),
    }
    body = {
        "format": RECORD_FORMAT,
        "record_id": _text(record_id, "TRAINING_RECORD_IDENTITY"),
        "typed_feedback": feedback,
        "reward_eligibility": decision,
        "task": task,
        "source": source,
        "target": target,
        "checker": checker,
        "generation": {"generation_id": feedback["generation_id"], "authority": authority},
        "claim_scope": _claim_scope(feedback, claim_scope),
        "uncertainty": uncertainty,
        "exposure": exposure,
        "origin": origin,
        "refusal_reasons": deepcopy(decision["reasons"]),
    }
    body["format"] = _target_format(body)
    body = _json(body)
    return {**body, "record_digest": raw_digest(canonical(body))}


def export_training_records(records: Iterable[Any]) -> dict[str, Any]:
    """Create a deterministic batch; record order is consumer-significant."""
    records = [_object(record, "TRAINING_RECORD_REQUIRED") for record in records]
    require(bool(records), "EMPTY_TRAINING_BATCH")
    for record in records:
        validate_training_record(record)
    body = {
        "format": BATCH_FORMAT,
        "exporter_version": EXPORTER_VERSION,
        "qualification_status": "NOT_QUALIFIED",
        "records": records,
    }
    return {**body, "batch_digest": raw_digest(canonical(body))}


def validate_training_record(record: Any) -> dict[str, Any]:
    """Validate the digest and internal bindings without re-deciding eligibility."""
    record = _object(record, "TRAINING_RECORD_REQUIRED")
    require(set(record) == {"format", "record_id", "record_digest", "typed_feedback",
                            "reward_eligibility", "task", "source", "target", "checker",
                            "generation", "claim_scope", "uncertainty", "exposure",
                            "origin", "refusal_reasons"}, "TRAINING_RECORD_FIELDS")
    require(record["format"] in (RECORD_FORMAT, RECORD_INTERVAL_FORMAT), "TRAINING_RECORD_FORMAT")
    _text(record["record_id"], "TRAINING_RECORD_IDENTITY")
    body = {key: value for key, value in record.items() if key != "record_digest"}
    require(record["record_digest"] == raw_digest(canonical(body)), "TRAINING_RECORD_DIGEST")
    _require_general_origin(record["origin"])
    feedback = record["typed_feedback"]
    decision = record["reward_eligibility"]
    require(type(feedback) is dict and feedback.get("format") == EXPORT_FORMAT,
            "TRAINING_FEEDBACK_FORMAT")
    require(feedback.get("reward_eligibility") == decision, "TRAINING_DECISION_BINDING")
    require(record["refusal_reasons"] == decision.get("reasons"),
            "TRAINING_REFUSAL_REASON_BINDING")
    require(type(decision.get("eligible")) is bool, "REWARD_ELIGIBILITY_REQUIRED")
    require(record["generation"].get("generation_id") == decision.get("generation_id"),
            "TRAINING_GENERATION_BINDING")
    for name in ("source_digest", "root_digest"):
        require(record["source"].get(name) == decision.get(name), "TRAINING_SOURCE_BINDING")
    require(record["task"].get("request_digest") == decision.get("request_digest"),
            "TRAINING_REQUEST_BINDING")
    require(record["task"].get("contract_digest") == feedback.get("contract_digest"),
            "TRAINING_CONTRACT_BINDING")
    require(record["claim_scope"].get("qualification_status") == "NOT_QUALIFIED"
            and record["origin"].get("qualification_status") == "NOT_QUALIFIED",
            "TRAINING_QUALIFICATION_BINDING")
    require(record["format"] == _target_format(record), "TRAINING_RECORD_FORMAT")
    return record


def validate_training_batch(batch: Any) -> dict[str, Any]:
    batch = _object(batch, "TRAINING_BATCH_REQUIRED")
    require(set(batch) == {"format", "exporter_version", "qualification_status",
                           "records", "batch_digest"}, "TRAINING_BATCH_FIELDS")
    require(batch["format"] == BATCH_FORMAT and batch["exporter_version"] == EXPORTER_VERSION,
            "TRAINING_BATCH_VERSION")
    require(batch["qualification_status"] == "NOT_QUALIFIED", "TRAINING_QUALIFICATION_BINDING")
    require(type(batch["records"]) is list and batch["records"], "EMPTY_TRAINING_BATCH")
    body = {key: value for key, value in batch.items() if key != "batch_digest"}
    require(batch["batch_digest"] == raw_digest(canonical(body)), "TRAINING_BATCH_DIGEST")
    batch["records"] = [validate_training_record(record) for record in batch["records"]]
    return batch


def _output_coordinates(chart):
    require(type(chart) is dict, "TRAINING_PREDICTOR_CHART")
    if chart.get("chart") == "affine-point":
        require(set(chart) == {"chart", "dimension", "scale", "offset", "origin"}, "TRAINING_PREDICTOR_CHART")
        kind = {"kind": "point", "dimension": chart["dimension"], "origin": chart["origin"]}
    else:
        require(set(chart) == {"chart", "dimension", "scale", "offset"}
                and chart["chart"] in ("si-reference-difference", "scaled-si-difference")
                and chart["offset"] == "0/1", "TRAINING_PREDICTOR_CHART")
        kind = {"kind": "difference", "dimension": chart["dimension"]}
    dimension = chart["dimension"]
    require(type(dimension) is list and len(dimension) == 7 and
            all(type(e) is int and -127 <= e <= 127 for e in dimension), "TRAINING_PREDICTOR_DIMENSION")
    require(rational(chart["scale"]) > 0 and
            (chart["chart"] != "si-reference-difference" or chart["scale"] == "1/1"),
            "TRAINING_PREDICTOR_CHART")
    return measure_unit({"type": kind, "scale": chart["scale"], "offset": chart["offset"]})


class NoUpdateTrainer:
    """Small exact-rational linear model with real forward/loss and no update path."""

    def __init__(self, *, mode: str, weights: list[str], bias: str,
                 optimizer_state: Any = None, output_chart=None):
        require(mode == "no-update", "UPDATE_MODE_REQUIRED")
        require(type(weights) is list and weights, "MODEL_PARAMETERS_REQUIRED")
        self.weights = [rational(weight) for weight in weights]
        self.bias = rational(bias)
        self.mode = mode
        self._output_chart = deepcopy(output_chart)
        self._coordinates = None if output_chart is None else _output_coordinates(output_chart)
        self.optimizer_state = optimizer_state or {
            "name": "sgd", "step": 0, "learning_rate": "1/100",
            "momentum_buffers": ["0/1" for _ in weights],
        }
        self.optimizer_state = _json(self.optimizer_state)
        require(self.optimizer_state.get("step") == 0, "OPTIMIZER_INITIAL_STATE")
        self.update_calls = 0

    @property
    def output_chart(self):
        return deepcopy(self._output_chart)

    def snapshot(self) -> dict[str, Any]:
        return {
            "model": {
                "weights": [format_q(weight) for weight in self.weights],
                "bias": format_q(self.bias),
                **({"output_chart": self.output_chart} if self._output_chart is not None else {}),
            },
            "optimizer": deepcopy(self.optimizer_state),
            "trainer": {"mode": self.mode, "updates_enabled": False,
                        "update_calls": self.update_calls},
        }

    def _prediction(self, features):
        values = [rational(feature) for feature in features]
        require(len(values) == len(self.weights), "MODEL_FEATURE_DIMENSION")
        return self.bias + sum((weight * value for weight, value in zip(self.weights, values)), Fraction(0))

    def _reference_prediction(self, prediction, target_type):
        require(self._coordinates is not None, "TRAINING_PREDICTOR_CHART_REQUIRED")
        model_type, model_scale, model_offset = self._coordinates
        require(model_type[1] == target_type[1], "TRAINING_PREDICTOR_DIMENSION")
        require(model_type == target_type, "TRAINING_PREDICTOR_ORIGIN")
        return prediction * model_scale + model_offset

    def forward_loss(self, features: list[str], target: str, *, target_quantity=None, measurement_chart=None) -> dict[str, Any]:
        prediction = self._prediction(features)
        if target_quantity is not None or measurement_chart is not None:
            require(target_quantity is None or measurement_chart is None, "TRAINING_SUPERVISION_CHART")
            if measurement_chart is None:
                target_type, scale, offset = _output_coordinates(target_quantity)
                require(target_quantity["chart"] == "si-reference-difference", "TRAINING_SUPERVISION_CHART")
                labels = {"target_quantity": deepcopy(target_quantity)}
            else:
                target_type, scale, offset = measure_unit(measurement_chart)
                labels = {"measurement_chart": deepcopy(measurement_chart), "target_as_reported": target}
            reference = self._reference_prediction(prediction, target_type)
            truth = rational(target) * scale + offset
            return {"prediction": format_q(reference), "prediction_in_output_chart": format_q(prediction),
                    "output_chart": self.output_chart, "target": format_q(truth), **labels,
                    "loss": format_q((reference - truth) ** 2),
                    "loss_function": "squared-error-in-si-reference-units/v1",
                    "loss_dimension": [2 * e for e in target_type[1]]}
        require(self._output_chart is None, "TRAINING_TYPED_TARGET_REQUIRED")
        residual = prediction - rational(target)
        return {"prediction": format_q(prediction), "target": target,
                "loss": format_q(residual * residual), "loss_function": "squared-error/v1"}

    def apply_update(self, *_args: Any, **_kwargs: Any) -> None:
        raise VerificationError("UPDATE_DISABLED", "This consumer is configured for no-update mode")


def _interval_loss(forward_loss, record, receipt):
    target, source = record["target"], record["source"]
    require(receipt is not None and receipt.get("verified_profile") == routed_interval.PROFILE
            and receipt.get("target") == target, "TRAINING_INTERVAL_SUPERVISION_REQUIRED")
    supervision = receipt.get("supervision")
    require(type(supervision) is dict and supervision.get("kind") == "model-conditional-numerical-interval"
            and supervision.get("point_identified") is False and supervision.get("empirical_ground_truth") is False
            and "values" not in supervision and supervision.get("interval") == target["identified_target_enclosure"],
            "TRAINING_INTERVAL_SUPERVISION")
    quantity = supervision.get("quantity")
    require(type(quantity) is dict and quantity.get("chart") == "si-reference-difference", "TRAINING_SUPERVISION_CHART")
    target_type, _, _ = _output_coordinates(quantity)
    if "numerical_target" in source:
        require(source["numerical_target"]["quantity"] == quantity and
                canonical(source["numerical_target"]) == canonical(supervision.get("target_scope")) and
                type(receipt.get("source_roots")) is dict and receipt["source_roots"].get("numerical_witness") == source["numerical_witness"],
                "TRAINING_INTERVAL_PROVENANCE")
    predictor = getattr(forward_loss, "__self__", None)
    require(type(predictor) is NoUpdateTrainer and getattr(forward_loss, "__func__", None) is NoUpdateTrainer.forward_loss,
            "TRAINING_TYPED_PREDICTOR_REQUIRED")
    prediction = predictor._prediction(target["features"])
    reference = predictor._reference_prediction(prediction, target_type)
    lower, upper = interval(supervision["interval"])
    nearest = max(lower - reference, reference - upper, Fraction(0))
    farthest = max(abs(reference - lower), abs(reference - upper))
    return {"prediction": format_q(reference), "prediction_in_output_chart": format_q(prediction),
            "output_chart": predictor.output_chart, "target_quantity": deepcopy(quantity),
            "identified_target_enclosure": deepcopy(supervision["interval"]),
            "loss_bounds": {"lower": format_q(nearest**2), "upper": format_q(farthest**2)},
            "loss_dimension": [2 * e for e in target_type[1]], "point_identified": False, "empirical_ground_truth": False,
            "loss_function": "squared-error-bounds-over-si-reference-interval/v1"}


def _conditional_loss(forward_loss, record, receipt):
    """Measure distance to the identified support; ambiguous supervision supplies no point label."""
    target = record["target"]
    record_format = _target_format(record)
    require(record["format"] == record_format, "TRAINING_RECORD_FORMAT")
    if record_format == RECORD_INTERVAL_FORMAT:
        return _interval_loss(forward_loss, record, receipt)
    if receipt is not None:
        require(receipt.get("verified_profile") != routed_interval.PROFILE
                and receipt["supervision"].get("kind") != "model-conditional-numerical-interval",
                "TRAINING_INTERVAL_PROFILE_BINDING")
    if receipt is None:
        # A native number and a quantity share the old numeric record schema.
        # Only fresh admission determines which, even if the stored claim label was changed.
        require(record["typed_feedback"].get("profile") != native_scalar.PROFILE
                and record["reward_eligibility"].get("profile") != native_scalar.PROFILE
                and record["claim_scope"].get("scope") != native_scalar.QUANTITY_CLAIM_SCOPE,
                "TRAINING_NATIVE_SUPERVISION_REQUIRED")
        require(record["typed_feedback"].get("profile") != observed_scalar.PROFILE
                and record["reward_eligibility"].get("profile") != observed_scalar.PROFILE
                and record["claim_scope"].get("scope") != observed_scalar.CHART_CLAIM_SCOPE,
                "TRAINING_MEASUREMENT_SUPERVISION_REQUIRED")
    else:
        supervision = receipt["supervision"]
        quantity = supervision.get("kind") == "kernel-proved-program-quantity"
        measured = supervision.get("kind") == "publisher-reported-measurement" and "measurement_chart" in supervision
        if quantity or measured:
            key = "quantity" if quantity else "measurement_chart"
            require(supervision.get("point_identified") is True and supervision["values"] == [target["value"]]
                    and type(supervision.get(key)) is dict, "TRAINING_QUANTITY_SUPERVISION")
            predictor = getattr(forward_loss, "__self__", None)
            require(isinstance(predictor, NoUpdateTrainer)
                    and getattr(forward_loss, "__func__", None) is NoUpdateTrainer.forward_loss,
                    "TRAINING_TYPED_PREDICTOR_REQUIRED")
            if measured:
                return forward_loss(target["features"], target["value"], measurement_chart=supervision[key])
            return forward_loss(target["features"], target["value"], target_quantity=supervision[key])
    loss = forward_loss(target["features"], target["value"])
    if receipt is None or receipt["supervision"]["point_identified"]:
        return loss
    support = receipt["supervision"]["values"]
    prediction = rational(loss["prediction"])
    distance = min(abs(prediction - rational(value)) for value in support)
    return {"prediction": loss["prediction"], "identified_target_values": list(support),
            "loss": format_q(distance ** 2), "loss_function": "squared-distance-to-finite-support/v1"}


class NoUpdateDatasetLoader:
    """Stateful cursor/dedup loader; model and optimizer snapshots never change."""

    def __init__(self, trainer: NoUpdateTrainer, *, command: str, admission=None):
        require(isinstance(trainer, NoUpdateTrainer) and trainer.mode == "no-update",
                "UPDATE_MODE_REQUIRED")
        self.admission = admission
        self.trainer = trainer
        self.command = _text(command, "CONSUMER_COMMAND_REQUIRED")
        self.cursor = 0
        self._records: dict[str, str] = {}
        self._reward_events: dict[str, str] = {}
        self._admitted_records: set[str] = set()
        self.counts = {"accepted": 0, "quarantined": 0, "duplicate": 0, "withdrawn": 0}

    def loader_state(self) -> dict[str, Any]:
        return {"cursor": self.cursor, "seen_records": len(self._records),
                "seen_reward_events": len(self._reward_events)}

    def consume(self, batch: Any, *, withdrawn_sources: Iterable[str] = (),
                withdrawn_generations: Iterable[str] = (),
                record_refusals: Mapping[str, Iterable[str]] | None = None) -> dict[str, Any]:
        batch = validate_training_batch(batch)
        withdrawn_sources = _identity_set(withdrawn_sources, "WITHDRAWN_SOURCE_IDENTITY")
        withdrawn_generations = _identity_set(withdrawn_generations,
                                               "WITHDRAWN_GENERATION_IDENTITY")
        record_refusals = _record_refusals(record_refusals)
        from .training_admission import admission_for_batch, validated_admission
        candidates = _records_requiring_admission(
            batch["records"], self._records, self._reward_events, self._admitted_records,
        )
        admission_receipts = admission_for_batch(self.admission, candidates, record_refusals)
        before = self.trainer.snapshot()
        before_bytes = canonical(before)
        rows = []
        new_records, new_rewards = {}, {}
        counts = self.counts.copy()
        for record in batch["records"]:
            record_id = record["record_id"]
            digest = record["record_digest"]
            reward_id = _reward_identity(record)
            prior_record = new_records.get(record_id, self._records.get(record_id))
            prior_reward = new_rewards.get(reward_id, self._reward_events.get(reward_id))
            for identity, prior in ((record_id, prior_record), (reward_id, prior_reward)):
                if prior is not None and prior != digest:
                    raise VerificationError("CONFLICTING_DUPLICATE_IDENTITY", identity)
            original_reasons = deepcopy(record["refusal_reasons"])
            consumer_reasons: list[str] = []
            consumption = None
            admitted = validated_admission(admission_receipts[digest], digest) if digest in admission_receipts else None
            if prior_record == digest or prior_reward == digest:
                classification = "duplicate"
                consumer_reasons = [*record_refusals.get(digest, []), "EXACT_REPLAY_NO_DOUBLE_CREDIT"]
            else:
                consumer_reasons = _withdrawal_reasons(record, withdrawn_sources, withdrawn_generations)
                if consumer_reasons:
                    classification = "withdrawn"
                else:
                    consumer_reasons.extend(record_refusals.get(digest, []))
                    if record["checker"].get("execution") is None:
                        consumer_reasons.append("EXECUTION_OBSERVATION_UNAVAILABLE")
                    if record["uncertainty"].get("status") != "OBSERVED":
                        consumer_reasons.append("UNCERTAINTY_UNAVAILABLE")
                    if record["target"].get("identified_target_enclosure") is None:
                        consumer_reasons.append("IDENTIFIED_TARGET_UNAVAILABLE")
                    if consumer_reasons or record["reward_eligibility"]["eligible"] is not True:
                        classification = "quarantined"
                        if record["reward_eligibility"]["eligible"] is not True:
                            consumer_reasons.append("PRODUCER_ELIGIBILITY_NOT_ELIGIBLE")
                    else:
                        classification = "accepted"
                        consumption = _conditional_loss(self.trainer.forward_loss, record, admitted)
                new_records[record_id] = digest
                if reward_id is not None:
                    new_rewards[reward_id] = digest
            counts[classification] += 1
            rows.append({
                "record_id": record_id, "record_digest": digest,
                "reward_event_id": record["reward_eligibility"]["reward_event_id"],
                "classification": classification,
                "producer_refusal_reasons": original_reasons,
                "consumer_refusal_reasons": consumer_reasons,
                "origin": deepcopy(record["origin"]),
                "claim_scope": deepcopy(record["claim_scope"]),
                "exposure": deepcopy(record["exposure"]),
                "consumption": consumption,
                **({"admission": admitted}
                   if self.admission is not None and classification == "accepted" else {}),
                "credit_granted": False,
            })
        after = self.trainer.snapshot()
        require(canonical(after) == before_bytes, "NO_UPDATE_STATE_CHANGED")
        self._records.update(new_records)
        self._reward_events.update(new_rewards)
        self._admitted_records.update(admission_receipts)
        self.counts = counts
        self.cursor += len(rows)
        output = {
            "format": CONSUMPTION_FORMAT,
            "consumer_version": CONSUMER_VERSION,
            "mode": "no-update",
            "input_batch_digest": batch["batch_digest"],
            "counts": deepcopy(self.counts),
            "batch_counts": {name: sum(row["classification"] == name for row in rows)
                             for name in ("accepted", "quarantined", "duplicate", "withdrawn")},
            "rows": rows,
            "loader_state": self.loader_state(),
            "before": before,
            "after": after,
            "model_update_performed": False,
            "credit_granted": False,
            "qualification_status": "NOT_QUALIFIED",
            "training_readiness_established": False,
        }
        return {"format": RECEIPT_FORMAT, "consumer_version": CONSUMER_VERSION,
                "command": self.command, "output": output,
                "output_digest": raw_digest(canonical(output))}


DURABLE_CONSUMER_VERSION = "scicert-sqlite-no-update-dataset-loader/0.1"
_CLASSIFICATIONS = ("accepted", "quarantined", "duplicate", "withdrawn")


class SQLiteTrainingStore(TrainingAncestry):
    """SQLite identity registry and classification log with batch atomicity."""

    def __init__(self, path: Any):
        path = str(path)
        require(path and path != ":memory:", "DURABLE_STORE_PATH")
        self.path = path
        self.connection = sqlite3.connect(path, timeout=30, isolation_level=None)
        self.connection.execute("PRAGMA foreign_keys=ON")
        self.connection.execute("PRAGMA busy_timeout=30000")
        self.connection.execute("PRAGMA journal_mode=WAL")
        self.connection.execute("PRAGMA synchronous=FULL")
        version = self.connection.execute("PRAGMA user_version").fetchone()[0]
        require(version in {0, 1}, "DURABLE_STORE_SCHEMA_VERSION")
        if version == 0:
            self.connection.execute("PRAGMA user_version=1")
        self.connection.executescript("""
            CREATE TABLE IF NOT EXISTS training_store_metadata (
                key TEXT PRIMARY KEY,
                value TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS training_identities (
                record_id TEXT PRIMARY KEY,
                reward_event_id TEXT NOT NULL UNIQUE,
                record_digest TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS training_retained_observations (
                record_id TEXT PRIMARY KEY,
                record_digest TEXT NOT NULL
            );
            CREATE TRIGGER IF NOT EXISTS training_observation_blocks_reward_identity
                BEFORE INSERT ON training_identities
                WHEN EXISTS (SELECT 1 FROM training_retained_observations WHERE record_id=NEW.record_id)
                BEGIN SELECT RAISE(ABORT, 'CONFLICTING_DUPLICATE_IDENTITY'); END;
            CREATE TRIGGER IF NOT EXISTS training_reward_blocks_observation_identity
                BEFORE INSERT ON training_retained_observations
                WHEN EXISTS (SELECT 1 FROM training_identities WHERE record_id=NEW.record_id)
                BEGIN SELECT RAISE(ABORT, 'CONFLICTING_DUPLICATE_IDENTITY'); END;
            CREATE TABLE IF NOT EXISTS training_consumption_rows (
                attempt_id INTEGER PRIMARY KEY AUTOINCREMENT,
                batch_digest TEXT NOT NULL,
                row_json TEXT NOT NULL
            );
            CREATE INDEX IF NOT EXISTS training_consumption_batch
                ON training_consumption_rows(batch_digest);
        """)
        self.connection.executescript(GRAPH_SCHEMA)
        self.connection.execute(
            "INSERT OR IGNORE INTO training_store_metadata(key,value) VALUES "
            "('consumer_version',?)", (DURABLE_CONSUMER_VERSION,))
        stored_version = self.connection.execute(
            "SELECT value FROM training_store_metadata WHERE key='consumer_version'").fetchone()[0]
        require(stored_version == DURABLE_CONSUMER_VERSION, "DURABLE_STORE_CONSUMER_VERSION")

    def close(self) -> None:
        self.connection.close()

    @contextmanager
    def _import_coordination(self):
        """Serialize importers without locking a possibly shared custody database."""
        timeout = self.connection.execute("PRAGMA busy_timeout").fetchone()[0] / 1000
        coordination = sqlite3.connect(
            self.path + ".import-lock", timeout=timeout, isolation_level=None,
        )
        try:
            coordination.execute("BEGIN IMMEDIATE")
            yield
        finally:
            coordination.rollback()
            coordination.close()

    def _before_commit(self) -> None:
        """Lifecycle hook used to simulate a crash while the transaction is open."""

    def _after_commit(self) -> None:
        """Lifecycle hook used to simulate a crash after durable commit."""

    @property
    def counts(self) -> dict[str, int]:
        counts = dict.fromkeys(_CLASSIFICATIONS, 0)
        rows = self.connection.execute(
            "SELECT json_extract(row_json,'$.classification'),COUNT(*) "
            "FROM training_consumption_rows GROUP BY 1").fetchall()
        for classification, count in rows:
            counts[classification] = count
        return counts

    def loader_state(self) -> dict[str, int]:
        cursor = self.connection.execute(
            "SELECT COUNT(*) FROM training_consumption_rows").fetchone()[0]
        records = self.connection.execute(
            "SELECT (SELECT COUNT(*) FROM training_identities) + "
            "(SELECT COUNT(*) FROM training_retained_observations)"
        ).fetchone()[0]
        rewards = self.connection.execute(
            "SELECT COUNT(DISTINCT reward_event_id) FROM training_identities").fetchone()[0]
        return {"cursor": cursor, "seen_records": records, "seen_reward_events": rewards}

    def records_requiring_admission(self, records: list[dict[str, Any]]) -> list[dict[str, Any]]:
        """Exclude durable exact replays before the host resolver is invoked."""
        prior_records = dict(self.connection.execute(
            "SELECT record_id,record_digest FROM training_identities "
            "UNION ALL SELECT record_id,record_digest FROM training_retained_observations",
        ).fetchall())
        prior_rewards = dict(self.connection.execute(
            "SELECT reward_event_id,record_digest FROM training_identities",
        ).fetchall())
        admitted = {
            row[0] for row in self.connection.execute(
                "SELECT identity FROM training_admitted_records",
            ).fetchall()
        }
        return _records_requiring_admission(
            records, prior_records, prior_rewards, admitted,
        )

    def consume_batch(self, records: list[dict[str, Any]], batch_digest: str, *,
                      forward_loss: Any, withdrawn_sources: frozenset[str],
                      withdrawn_generations: frozenset[str],
                      record_refusals: dict[str, list[str]] | None = None,
                      admission=None) -> list[dict[str, Any]]:
        """Coordinate preflight, host admission and durable consumption."""
        record_refusals = _record_refusals(record_refusals)
        with self._import_coordination():
            admission_receipts = None
            if admission is not None:
                from .training_admission import admission_for_batch
                candidates = self.records_requiring_admission(records)
                admission_receipts = admission_for_batch(admission, candidates, record_refusals)
            return self._consume_batch(
                records, batch_digest, forward_loss=forward_loss,
                withdrawn_sources=withdrawn_sources, withdrawn_generations=withdrawn_generations,
                record_refusals=record_refusals, admission_receipts=admission_receipts,
            )

    def _consume_batch(self, records: list[dict[str, Any]], batch_digest: str, *,
                       forward_loss: Any, withdrawn_sources: frozenset[str],
                       withdrawn_generations: frozenset[str],
                       record_refusals: dict[str, list[str]],
                       admission_receipts: dict | None) -> list[dict[str, Any]]:
        """Write all identity and classification rows, or none, in one transaction."""
        rows = []
        self.connection.execute("BEGIN IMMEDIATE")
        try:
            self.connection.executemany("INSERT OR IGNORE INTO training_withdrawals VALUES (?,?,?)",
                                        (("source", i, "WITHDRAWN_SOURCE") for i in withdrawn_sources))
            self.connection.executemany("INSERT OR IGNORE INTO training_withdrawals VALUES (?,?,?)",
                                        (("generation", i, "WITHDRAWN_GENERATION") for i in withdrawn_generations))
            withdrawals = self.connection.execute(
                "SELECT kind,identity FROM training_withdrawals WHERE kind IN ('source','generation')"
            ).fetchall()
            withdrawn_sources = {identity for kind, identity in withdrawals if kind == "source"}
            withdrawn_generations = {identity for kind, identity in withdrawals if kind == "generation"}
            for record in records:
                record_id = record["record_id"]
                digest = record["record_digest"]
                reward_id = _reward_identity(record)
                prior_record = self.connection.execute(
                    "SELECT record_digest FROM training_identities WHERE record_id=? "
                    "UNION ALL SELECT record_digest FROM training_retained_observations WHERE record_id=?",
                    (record_id, record_id)).fetchone()
                prior_reward = self.connection.execute(
                    "SELECT record_digest FROM training_identities WHERE reward_event_id=?",
                    (reward_id,)).fetchone()
                for identity, prior in ((record_id, prior_record), (reward_id, prior_reward)):
                    if prior is not None and prior[0] != digest:
                        raise VerificationError("CONFLICTING_DUPLICATE_IDENTITY", identity)
                consumer_reasons: list[str] = []
                consumption = None
                admitted = None
                fresh_identity = prior_record is None and prior_reward is None
                if admission_receipts is not None and digest in admission_receipts:
                    from .training_admission import validated_admission
                    admitted = validated_admission(admission_receipts[digest], digest)
                    validate_training_record(record)
                    require(raw_digest(canonical(record)) == admitted["record_bytes_digest"], "TRAINING_ADMISSION_BINDING")
                    if (not record_refusals.get(digest) and record["reward_eligibility"]["eligible"] is True
                            and admitted.get("custody", {}).get("authenticated_training_exposure") is True
                            and admitted.get("generation_lock", {}).get("authenticated_reward_policy") is True):
                        self._register_admitted_record(record, admitted)
                        if not self.current_training_use("record", digest)["usable"]:
                            consumer_reasons.append("TRAINING_ANCESTRY_WITHDRAWN")
                elif (fresh_identity and reward_id is not None and admission_receipts is not None
                      and not record_refusals.get(digest)):
                    consumer_reasons.append("TRAINING_ADMISSION_REQUIRED")
                if admitted is None and not fresh_identity and admission_receipts is not None:
                    retained = self.connection.execute(
                        "SELECT record,admission FROM training_admitted_records WHERE identity=?",
                        (digest,),
                    ).fetchone()
                    if retained is not None:
                        retained_record, admitted = map(decode, retained)
                        require(canonical(retained_record) == retained[0] == canonical(record)
                                and admitted.get("record_digest") == digest
                                and raw_digest(retained[0]) == admitted.get("record_bytes_digest")
                                and raw_digest(canonical({key: value for key, value in admitted.items()
                                                          if key != "admission_digest"}))
                                == admitted.get("admission_digest"), "TRAINING_RECORD_INTEGRITY")
                        if (not record_refusals.get(digest)
                                and record["reward_eligibility"]["eligible"] is True
                                and admitted.get("custody", {}).get("authenticated_training_exposure") is True
                                and admitted.get("generation_lock", {}).get("authenticated_reward_policy") is True
                                and not self.current_training_use("record", digest)["usable"]):
                            consumer_reasons.append("TRAINING_ANCESTRY_WITHDRAWN")
                if prior_record is not None or prior_reward is not None:
                    classification = "duplicate"
                    consumer_reasons.extend(record_refusals.get(digest, []))
                    consumer_reasons.append("EXACT_REPLAY_NO_DOUBLE_CREDIT")
                else:
                    withdrawn = _withdrawal_reasons(record, withdrawn_sources, withdrawn_generations)
                    if withdrawn:
                        classification = "withdrawn"
                        consumer_reasons.extend(withdrawn)
                    else:
                        consumer_reasons.extend(record_refusals.get(digest, []))
                        if record["checker"].get("execution") is None:
                            consumer_reasons.append("EXECUTION_OBSERVATION_UNAVAILABLE")
                        if record["uncertainty"].get("status") != "OBSERVED":
                            consumer_reasons.append("UNCERTAINTY_UNAVAILABLE")
                        if record["target"].get("identified_target_enclosure") is None:
                            consumer_reasons.append("IDENTIFIED_TARGET_UNAVAILABLE")
                        if consumer_reasons or record["reward_eligibility"]["eligible"] is not True:
                            classification = "quarantined"
                            if record["reward_eligibility"]["eligible"] is not True:
                                consumer_reasons.append("PRODUCER_ELIGIBILITY_NOT_ELIGIBLE")
                        else:
                            classification = "accepted"
                            consumption = _conditional_loss(forward_loss, record, admitted)
                    if reward_id is None:
                        self.connection.execute(
                            "INSERT INTO training_retained_observations VALUES (?,?)", (record_id, digest))
                    else:
                        self.connection.execute(
                            "INSERT INTO training_identities(record_id,reward_event_id,record_digest) "
                            "VALUES(?,?,?)", (record_id, reward_id, digest))
                row = {
                    "record_id": record_id, "record_digest": digest,
                    "reward_event_id": record["reward_eligibility"]["reward_event_id"],
                    "classification": classification,
                    "producer_refusal_reasons": deepcopy(record["refusal_reasons"]),
                    "consumer_refusal_reasons": consumer_reasons,
                    "origin": deepcopy(record["origin"]),
                    "claim_scope": deepcopy(record["claim_scope"]),
                    "exposure": deepcopy(record["exposure"]),
                    "consumption": consumption,
                    "credit_granted": False,
                }
                if admitted is not None:
                    row["admission_digest"] = admitted["admission_digest"]
                self.connection.execute(
                    "INSERT INTO training_consumption_rows(batch_digest,row_json) VALUES(?,?)",
                    (batch_digest, canonical(row).decode("ascii")))
                rows.append(row)
            self._before_commit()
            self.connection.commit()
        except BaseException:
            self.connection.rollback()
            raise
        self._after_commit()
        return rows


class DurableNoUpdateDatasetLoader:
    """No-update consumer whose dedup/classification state survives fresh objects."""

    def __init__(self, trainer: NoUpdateTrainer, *, command: str, store: SQLiteTrainingStore, admission=None):
        require(isinstance(trainer, NoUpdateTrainer) and trainer.mode == "no-update",
                "UPDATE_MODE_REQUIRED")
        require(isinstance(store, SQLiteTrainingStore), "DURABLE_STORE_REQUIRED")
        self.admission = admission
        self.trainer = trainer
        self.command = _text(command, "CONSUMER_COMMAND_REQUIRED")
        self.store = store

    @property
    def counts(self) -> dict[str, int]:
        return self.store.counts

    def loader_state(self) -> dict[str, int]:
        return self.store.loader_state()

    def consume(self, batch: Any, *, withdrawn_sources: Iterable[str] = (),
                withdrawn_generations: Iterable[str] = (),
                record_refusals: Mapping[str, Iterable[str]] | None = None) -> dict[str, Any]:
        batch = validate_training_batch(batch)
        withdrawn_sources = _identity_set(withdrawn_sources, "WITHDRAWN_SOURCE_IDENTITY")
        withdrawn_generations = _identity_set(withdrawn_generations,
                                               "WITHDRAWN_GENERATION_IDENTITY")
        record_refusals = _record_refusals(record_refusals)
        before = self.trainer.snapshot()
        rows = self.store.consume_batch(
            batch["records"], batch["batch_digest"],
            forward_loss=self.trainer.forward_loss,
            withdrawn_sources=withdrawn_sources,
            withdrawn_generations=withdrawn_generations,
            record_refusals=record_refusals,
            **({"admission": self.admission} if self.admission is not None else {}),
        )
        after = self.trainer.snapshot()
        require(canonical(after) == canonical(before), "NO_UPDATE_STATE_CHANGED")
        output = {
            "format": CONSUMPTION_FORMAT,
            "consumer_version": DURABLE_CONSUMER_VERSION,
            "mode": "no-update",
            "input_batch_digest": batch["batch_digest"],
            "counts": self.counts,
            "batch_counts": {name: sum(row["classification"] == name for row in rows)
                             for name in _CLASSIFICATIONS},
            "rows": rows,
            "loader_state": self.loader_state(),
            "before": before,
            "after": after,
            "model_update_performed": False,
            "credit_granted": False,
            "qualification_status": "NOT_QUALIFIED",
            "training_readiness_established": False,
        }
        return {"format": RECEIPT_FORMAT, "consumer_version": DURABLE_CONSUMER_VERSION,
                "command": self.command, "output": output,
                "output_digest": raw_digest(canonical(output))}


def main(argv: list[str] | None = None) -> int:
    """Consume one batch with in-memory state, or durable state with --store."""
    argv = list(sys.argv[1:] if argv is None else argv)
    parser = argparse.ArgumentParser(description=__doc__)
    if argv[:1] == ["consume-retained"]:
        parser.error("Use the selected archive adapter to import a controlled run")
    parser.add_argument("batch")
    parser.add_argument("--output", required=True)
    parser.add_argument("--weights", required=True, help="comma-separated exact rationals")
    parser.add_argument("--bias", required=True)
    parser.add_argument("--no-update", action="store_true", required=True)
    parser.add_argument("--store", help="optional SQLite durable consumer state")
    parser.add_argument("--withdraw-source", action="append", default=[])
    parser.add_argument("--withdraw-generation", action="append", default=[])
    args = parser.parse_args(argv)
    import json
    from pathlib import Path
    batch = validate_training_batch(json.loads(Path(args.batch).read_bytes()))
    trainer = NoUpdateTrainer(mode="no-update", weights=args.weights.split(","), bias=args.bias)
    command = shlex.join([sys.executable, "-m", "scicert.policy.training_import", *argv])
    store = SQLiteTrainingStore(args.store) if args.store else None
    try:
        loader = (DurableNoUpdateDatasetLoader(trainer, command=command, store=store)
                  if store is not None else NoUpdateDatasetLoader(trainer, command=command))
        receipt = loader.consume(batch, withdrawn_sources=args.withdraw_source,
                                 withdrawn_generations=args.withdraw_generation)
    finally:
        if store is not None:
            store.close()
    raw = canonical(receipt)
    Path(args.output).write_bytes(raw + b"\n")
    sys.stdout.buffer.write(raw + b"\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
