"""Bounded public verification of independent producer/reference evidence.

The envelope carries only three raw SHA-256 attachment identities.  Host
verification checks the complete producer and affine-reference contracts.
An approved native backend additionally replays the original bytes through the
existing bounded Lean witness; native rejection is never replaced by host
acceptance.  This remains supplied-evidence verification, not production
admission or qualification of an external producer or physical model.
"""
from __future__ import annotations

from typing import Any

from ..core.budget import Budget
from ..core.codec import ingress, raw_digest
from ..core.errors import require
from ..core.lean_bridge import LeanInstallation
from ..core.producer_witness_kernel import (
    INPUT_AUDITS,
    METHOD_AUDITS,
    NATIVE_PROFILE,
    replay,
)
from .affine_reference import verify_reference_output
from .independent_producer import verify_producer_output
from .multirate_coupling import E2E_CLOSED_FORM_IMPLEMENTATION, verify_e2e_producer_output


FORMAT = "scicert-independent-producer-reference/0.1"
PROFILE = "independent-producer-reference/v1"
OUTCOME_FORMAT = "scicert-independent-producer-reference-outcome/0.1"
ATTACHMENT_FIELDS = (
    "source_sha256", "producer_output_sha256", "reference_output_sha256",
)
LIMITS = [
    "Only the bounded-original-byte-independent-affine-producer-reference/v1 native profile is supported.",
    "Native replay is limited to the retained source and its two independently generated output documents.",
    "Each original JSON attachment is bounded by the supplied resource limits and at most 16384 bytes.",
    "Raw SHA-256 attachment identities are computed and bound in the host TCB.",
    "External producer qualification, empirical validation, physical qualification, and production admission are not established.",
]


def _attachment_bytes(document: dict[str, Any], attachments: Any) -> tuple[bytes, bytes, bytes]:
    require(type(document) is dict and set(document) == {
        "format", "profile", *ATTACHMENT_FIELDS,
    }, "PRODUCER_REFERENCE_ENVELOPE_FIELDS")
    require(document["format"] == FORMAT, "PRODUCER_REFERENCE_ENVELOPE_FORMAT")
    require(document["profile"] == PROFILE, "PRODUCER_REFERENCE_PROFILE")
    require(all(type(document[name]) is str for name in ATTACHMENT_FIELDS),
            "PRODUCER_REFERENCE_ATTACHMENT_IDENTITY")
    identities = {name: document[name] for name in ATTACHMENT_FIELDS}
    require(type(attachments) is dict and set(attachments) == set(identities.values()),
            "PRODUCER_REFERENCE_ATTACHMENT_SET")
    raws = []
    for name in ATTACHMENT_FIELDS:
        identity = identities[name]
        raw = attachments[identity]
        require(type(raw) is bytes, "BYTE_INPUT_REQUIRED")
        require(raw_digest(raw) == identity, "PRODUCER_REFERENCE_ATTACHMENT_DIGEST")
        raws.append(raw)
    return raws[0], raws[1], raws[2]


def independent_producer_reference_envelope(
        source: bytes, produced: bytes, reference: bytes) -> dict[str, str]:
    """Build the minimal envelope from three original byte strings."""
    for raw in (source, produced, reference):
        require(type(raw) is bytes, "BYTE_INPUT_REQUIRED")
    return {
        "format": FORMAT,
        "profile": PROFILE,
        "source_sha256": raw_digest(source),
        "producer_output_sha256": raw_digest(produced),
        "reference_output_sha256": raw_digest(reference),
    }


def verify_independent_producer_reference(
        document: dict[str, Any], *, attachments: Any = None,
        proof_backend: Any = None, budget: Budget | None = None) -> dict[str, Any]:
    """Verify all three original documents and optionally replay them natively."""
    budget = budget or Budget()
    source_raw, producer_raw, reference_raw = _attachment_bytes(document, attachments)
    source = ingress(source_raw, budget.limits)
    produced = ingress(producer_raw, budget.limits)
    reference = ingress(reference_raw, budget.limits)
    closed_form = type(produced) is dict and produced.get("implementation") == E2E_CLOSED_FORM_IMPLEMENTATION
    if closed_form:
        require(proof_backend is None, "UNSUPPORTED_NATIVE_PRODUCER_IMPLEMENTATION")
    verifier = verify_e2e_producer_output if closed_form else verify_producer_output
    producer_result = verifier(source, produced)
    reference_result = verify_reference_output(source, reference)
    outcome = {
        "format": OUTCOME_FORMAT,
        "status": "OPEN",
        "resolution": "HOST_CONTRACTS_VERIFIED_NATIVE_REPLAY_REQUIRED",
        "source_sha256": document["source_sha256"],
        "producer_output_sha256": document["producer_output_sha256"],
        "reference_output_sha256": document["reference_output_sha256"],
        "producer_verification": producer_result,
        "reference_verification": reference_result,
        "kernel_checked": False,
        "native_profile_replay_established": False,
        "limits": list(LIMITS),
        "host_raw_sha256_binding_in_tcb": True,
        "host_fallback_used": False,
        "external_producer_qualification_established": False,
        "empirical_validation_established": False,
        "physical_qualification_established": False,
        "production_admitted": False,
        "qualification_status": "NOT_QUALIFIED",
    }
    if proof_backend is None:
        return outcome

    require(isinstance(proof_backend, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    report = replay(
        source_raw, producer_raw, reference_raw, proof_backend,
        producer_verifier=verify_producer_output,
        reference_verifier=verify_reference_output,
        budget=budget,
    )
    require(report["accepted"] is True and report["kernel_checked"] is True and
            report["per_input_kernel_proof"] is True and
            report["source_sha256"] == document["source_sha256"] and
            report["producer_output_sha256"] == document["producer_output_sha256"] and
            report["reference_output_sha256"] == document["reference_output_sha256"] and
            report["native_profile"] == NATIVE_PROFILE and
            report["parametric_affine_offset_replay_established"] is True and
            report["host_fallback_used"] is False and
            report["host_raw_sha256_binding_in_tcb"] is True and
            set(report["input_audits"]) == set(INPUT_AUDITS) and
            set(report["method_audits"]) == set(METHOD_AUDITS) and
            all(row["passed"] is True for row in report["input_audits"].values()) and
            all(row["passed"] is True for row in report["method_audits"].values()),
            "KERNEL_NUMERIC_BINDING")
    outcome.update(
        resolution="NATIVE_REPLAY_CHECKED",
        kernel_checked=True,
        kernel_evidence=report,
        kernel_checked_scope=report["kernel_scope"],
        source_to_parameter_binding="KERNEL_ORIGINAL_BYTE_DECODING_WITH_HOST_RAW_SHA256",
        native_profile=NATIVE_PROFILE,
        native_profile_replay_established=True,
        native_original_byte_producer_witness_replay_established=True,
        host_fallback_used=False,
    )
    return outcome
