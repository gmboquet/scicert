"""Source-bound semantic replay for the bounded composed scientific chain.

The real :func:`verify_scientific_chain` evaluator recomputes the admitted
multirate physics, chronology, fossil, inference, dependency, scale-map,
uncertainty, and scoped-reward contracts. This module binds the original chain
and separate request bytes and exactly compares complete retained outcomes.
It remains host-only and establishes neither empirical nor physical authority.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
from typing import Any, Mapping

from ..core.budget import Budget, Limits
from ..core.codec import canonical, ingress, raw_digest
from ..core.errors import VerificationError, require
from ..numerics.rational import format_q
from ._observed_attachments import ObservedAttachments
from .scientific_chain import (
    ALL_MEASUREMENTS, ALL_MEASUREMENTS_WITH_CLIMATE_PROXY, MEASUREMENT_BINDINGS,
    SCIENTIFIC_CHAIN_FORMAT, verify_scientific_chain,
)


REQUEST_FORMAT = "scicert-w48-scientific-chain-semantic-request/0.1"
RESULT_FORMAT = "scicert-w48-scientific-chain-semantic-result/0.1"
HOST_PROFILE = "host-source-request-bound-scientific-chain/v1"
HOST_EVALUATOR = "scicert.evidence.scientific_chain.verify_scientific_chain"
SCIENTIFIC_CHAIN_CHECKS = frozenset({"W48-A03", "W48-SCI01"})
MAX_ARTIFACTS = 32
MAX_TOTAL_ARTIFACT_BYTES = 1_048_576
DISCOVERY_LIMITS = Limits(
    bytes=262_144,
    depth=64,
    nodes=500_000,
    string_chars=8_192,
    objects=20_000,
    graph_depth=4_096,
    input_integer_bits=4_096,
    arithmetic_bits=262_144,
    steps=1_000_000,
    seconds=60,
)
LIMIT_CAP = DISCOVERY_LIMITS.to_dict()
RESULT_FIELDS = {
    "format", "source_sha256", "request_sha256", "composed_request_sha256",
    "outcome_sha256", "limits", "status", "diagnostic", "outcome",
}
UNCERTAINTY_CHANNELS = {
    "numerical", "closure", "chronology", "measurement", "sampling", "structural",
}
SUPPORTING_ROLES = {
    "coupled-physics", "dated-chronology", "fossil-observations",
    "historical-identification",
}


def _limits(value: Any) -> Limits:
    require(
        type(value) is dict and set(value) == set(LIMIT_CAP)
        and all(
            type(value[name]) is int and 0 < value[name] <= cap
            for name, cap in LIMIT_CAP.items()
        ),
        "W48_SEMANTIC_LIMITS",
    )
    return Limits(**value)


def _validate_artifacts(artifacts: Mapping[str, bytes]) -> None:
    require(isinstance(artifacts, Mapping), "W48_SEMANTIC_ARTIFACTS")
    require(len(artifacts) <= MAX_ARTIFACTS, "W48_SEMANTIC_ARTIFACT_LIMIT")
    require(
        all(type(name) is str and type(raw) is bytes for name, raw in artifacts.items()),
        "W48_SEMANTIC_ARTIFACTS",
    )
    require(
        all(len(raw) <= DISCOVERY_LIMITS.bytes for raw in artifacts.values())
        and sum(len(raw) for raw in artifacts.values()) <= MAX_TOTAL_ARTIFACT_BYTES,
        "W48_SEMANTIC_ARTIFACT_LIMIT",
    )


def _roots(artifacts: Mapping[str, bytes]) -> tuple[bytes, bytes, bytes]:
    _validate_artifacts(artifacts)
    decoded = []
    for name, raw in artifacts.items():
        try:
            document = ingress(raw, DISCOVERY_LIMITS)
        except VerificationError:
            continue
        decoded.append((name, raw, document))

    def one(expected_format: str) -> tuple[str, bytes, Any]:
        matches = [
            (name, raw, document)
            for name, raw, document in decoded
            if type(document) is dict and document.get("format") == expected_format
        ]
        require(len(matches) == 1, "W48_SEMANTIC_ROOTS")
        return matches[0]

    _, source, source_document = one(SCIENTIFIC_CHAIN_FORMAT)
    _, request, _ = one(REQUEST_FORMAT)
    _, result, _ = one(RESULT_FORMAT)
    require(
        type(source_document) is dict and type(source_document.get("request")) is dict,
        "W48_SEMANTIC_ROOTS",
    )
    return source, request, result


def _json(value: Any) -> Any:
    if isinstance(value, Fraction):
        return format_q(value)
    if type(value) is dict:
        return {key: _json(item) for key, item in value.items()}
    if type(value) in {list, tuple}:
        return [_json(item) for item in value]
    return value


def evaluate_scientific_chain_source(
    source: bytes,
    request: bytes,
    *,
    budget: Budget | None = None,
    attachments: Mapping[str, bytes] | None = None,
    geolean_report: dict | None = None,
) -> dict[str, Any]:
    """Recompute one complete chain outcome from original source/request bytes.

    The host evaluator has no Budget parameter. Adapter ticks bound its ingress
    and composition stages; strict JSON caps and the evaluator's own stage,
    microstep, series-degree, and dependency caps bound the admitted family.
    """
    require(type(source) is bytes and type(request) is bytes, "BYTE_INPUT_REQUIRED")
    budget = Budget(DISCOVERY_LIMITS) if budget is None else budget
    require(type(budget) is Budget, "W48_SEMANTIC_BUDGET")
    _limits(budget.limits.to_dict())
    result = {
        "format": RESULT_FORMAT,
        "source_sha256": raw_digest(source),
        "request_sha256": raw_digest(request),
        "composed_request_sha256": None,
        "outcome_sha256": None,
        "limits": budget.limits.to_dict(),
        "status": "INVALID",
        "diagnostic": None,
        "outcome": None,
    }
    try:
        budget.tick()
        document = ingress(source, budget.limits)
        require(
            type(document) is dict and document.get("format") == SCIENTIFIC_CHAIN_FORMAT
            and type(document.get("request")) is dict,
            "W48_SEMANTIC_SOURCE_FIELDS",
        )
        budget.tick()
        envelope = ingress(request, budget.limits)
        require(
            type(envelope) is dict
            and {"format", "source", "claim"} <= set(envelope) <= {"format", "source", "claim", "measurement_binding"}
            and ("measurement_binding" not in envelope or (
                type(envelope["measurement_binding"]) is str and envelope["measurement_binding"] in MEASUREMENT_BINDINGS
            ))
            and envelope["format"] == REQUEST_FORMAT,
            "W48_SEMANTIC_REQUEST_FIELDS",
        )
        require(envelope["source"] == raw_digest(source), "W48_SEMANTIC_REQUEST_SOURCE")
        claim = envelope["claim"]
        require(
            type(claim) is dict
            and canonical(claim, budget.limits) == canonical(document["request"], budget.limits),
            "W48_SEMANTIC_REQUEST_BINDING",
        )
        composed_request_sha256 = raw_digest(canonical(claim, budget.limits))
        budget.tick()
        host_outcome = verify_scientific_chain(
            document, attachments=attachments, require_measurements="measurement_binding" in envelope,
            require_climate_proxy=envelope.get("measurement_binding") == ALL_MEASUREMENTS_WITH_CLIMATE_PROXY,
            geolean_report=geolean_report,
        )
        require(host_outcome["status"] == "OPEN", "W48_SEMANTIC_HOST_STATUS")
        budget.tick()
        outcome = {
            **_json(host_outcome),
            "host_profile": HOST_PROFILE,
            "host_evaluator": HOST_EVALUATOR,
            "original_source_sha256": raw_digest(source),
            "original_request_sha256": raw_digest(request),
            "all_linked_stage_identities_recomputed": True,
            "model_error_channels_recomputed": True,
            "resource_use": {
                "adapter_verification_steps": budget.steps,
                "budget_scope": "INGRESS_AND_COMPOSITION_TICKS_WITH_HOST_SCHEMA_CAPS",
            },
            "native_kernel_checked": False,
            "empirical_validity_established": False,
            "physical_qualification_established": False,
            "production_admitted": False,
            "whole_w48_established": False,
        }
        result.update(
            composed_request_sha256=composed_request_sha256,
            outcome_sha256=raw_digest(canonical(outcome, budget.limits)),
            status="OPEN",
            outcome=outcome,
        )
    except VerificationError as error:
        result.update(status=error.status, diagnostic=error.diagnostic())
    return result


def semantic_result_bytes(
    source: bytes,
    request: bytes,
    *,
    budget: Budget | None = None,
    attachments: Mapping[str, bytes] | None = None,
) -> bytes:
    """Create canonical retained evidence using the real composition evaluator."""
    return canonical(
        evaluate_scientific_chain_source(source, request, budget=budget, attachments=attachments),
        DISCOVERY_LIMITS,
    )


def revalidate_scientific_chain_evidence(
    artifacts: Mapping[str, bytes], *, opened_originals: set[str] | None = None,
) -> dict[str, Any]:
    """Recompute and byte-compare a retained composed-chain semantic result."""
    source, request, retained_raw = _roots(artifacts)
    retained = ingress(retained_raw, DISCOVERY_LIMITS)
    require(
        type(retained) is dict and set(retained) == RESULT_FIELDS,
        "W48_SEMANTIC_FIELDS",
    )
    limits = _limits(retained["limits"])
    originals = {raw_digest(raw): raw for raw in artifacts.values()}
    attachments = originals if opened_originals is None else ObservedAttachments(originals, opened_originals)
    recomputed = evaluate_scientific_chain_source(
        source, request, budget=Budget(limits), attachments=attachments,
    )
    require(
        retained_raw == canonical(recomputed, DISCOVERY_LIMITS),
        "W48_SEMANTIC_RESULT_MISMATCH",
    )
    return recomputed


def _semantic_result(
    *,
    work_id: str,
    candidate: dict[str, Any],
    artifacts: Mapping[str, bytes],
    acceptance_checks: list[dict[str, Any]],
    established_checks: frozenset[str],
) -> dict[str, Any]:
    from .shared_identity import _document_digest as document_digest

    established = established_checks.intersection(SCIENTIFIC_CHAIN_CHECKS)
    return {
        "work_id": work_id,
        "candidate": candidate,
        "artifact_digests": {
            name: "sha256:" + hashlib.sha256(raw).hexdigest()
            for name, raw in artifacts.items()
        },
        "acceptance_checks_digest": document_digest(acceptance_checks),
        "checks": {
            entry["id"]: "ESTABLISHED" if entry["id"] in established else "NOT_ESTABLISHED"
            for entry in acceptance_checks
        },
    }


def scientific_chain_replay_checks(result: Mapping[str, Any]) -> frozenset[str]:
    """Derive the admitted W48 checks from the original recomputed outcome."""
    outcome = result["outcome"]
    if outcome is None:
        return frozenset()
    established = set()
    common = (
        result["status"] == "OPEN"
        and result["diagnostic"] is None
        and outcome["status"] == "OPEN"
        and outcome["host_profile"] == HOST_PROFILE
        and outcome["host_evaluator"] == HOST_EVALUATOR
        and outcome["original_source_sha256"] == result["source_sha256"]
        and outcome["original_request_sha256"] == result["request_sha256"]
        and outcome["all_linked_stage_identities_recomputed"] is True
        and outcome["model_error_channels_recomputed"] is True
        and outcome["native_kernel_checked"] is False
        and outcome["native_profile_replay_established"] is False
        and outcome["empirical_validation_established"] is False
        and outcome["empirical_validity_established"] is False
        and outcome["actual_study_sampling_established"] is False
        and outcome["physical_qualification_established"] is False
        and outcome["qualification_status"] == "NOT_QUALIFIED"
        and outcome["production_admitted"] is False
        and outcome["whole_w48_established"] is False
    )
    if common:
        established.add("W48-A03")
    if (
        common
        and outcome["resolution"] == "SOURCE_PREMISES_REQUIRED"
        and outcome["scheme"] == "source-request-bound-composed-scientific-investigation/v1"
        and outcome["assumptions"] == ["SOURCE_PREMISES_REQUIRED"]
        and outcome["kernel_scope"] == "HOST_COMPOSITION_ONLY"
        and set(outcome["supporting_document_digests"]) == SUPPORTING_ROLES
        and outcome["dependency_edge_count"] >= outcome["unique_dependency_edge_count"] >= 4
        and outcome["all_supporting_worlds_reverified"] is True
        and set(outcome["uncertainties"]) == UNCERTAINTY_CHANNELS
        and outcome["separate_uncertainty_channel_count"] == 6
        and outcome["shared_errors_counted_as_independent"] is False
        and outcome["task_useful_accuracy_met"] is True
        and outcome["unmet_obligations"] == []
        and outcome["reward_eligibility"][
            "model-conditional-scientific-feedback/v1"
        ] is True
        and outcome["contract_or_kernel_status_establishes_scientific_reward"] is False
    ):
        established.add("W48-SCI01")
    return frozenset(established)


def validate_scientific_chain(
    *,
    work_id: str,
    candidate: dict[str, Any],
    artifacts: Mapping[str, bytes],
    acceptance_checks: list[dict[str, Any]],
) -> dict[str, Any]:
    """Establish bounded W48-A03 and, for resolved chains, W48-SCI01."""
    established = set()
    if work_id == "W48":
        try:
            result = revalidate_scientific_chain_evidence(artifacts)
            established = scientific_chain_replay_checks(result)
        except (VerificationError, ValueError, TypeError, KeyError):
            pass
    return _semantic_result(
        work_id=work_id,
        candidate=candidate,
        artifacts=artifacts,
        acceptance_checks=acceptance_checks,
        established_checks=frozenset(established),
    )


__all__ = [
    "ALL_MEASUREMENTS", "ALL_MEASUREMENTS_WITH_CLIMATE_PROXY",
    "DISCOVERY_LIMITS", "HOST_EVALUATOR", "HOST_PROFILE", "LIMIT_CAP", "REQUEST_FORMAT",
    "RESULT_FORMAT", "SCIENTIFIC_CHAIN_CHECKS", "evaluate_scientific_chain_source",
    "revalidate_scientific_chain_evidence", "semantic_result_bytes",
    "validate_scientific_chain",
]
