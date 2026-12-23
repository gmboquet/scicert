"""Bounded native replay for the measurable joint-procedure wrapper."""
from __future__ import annotations

from pathlib import Path
import tempfile
from typing import Any

from ..core.budget import Budget, Limits
from ..core.codec import canonical, ingress, raw_digest
from ..core.errors import require
from ..core.lean_bridge import LeanInstallation
from ..numerics.rational import format_q
from .statistical_procedures import (
    ADAPTIVE_METHOD_AUDITS, ADAPTIVE_MODULES, JOINT_PROCEDURE_METHOD,
    replay_adaptive_composition, verify_procedure,
)


JOINT_PROCEDURE_MODULES = ADAPTIVE_MODULES + [
    "SciCert.Statistics.StatisticalProcedureSource",
]
JOINT_PROCEDURE_METHOD_AUDITS = ADAPTIVE_METHOD_AUDITS + [
    "SciCert.Statistics.StatisticalProcedureSource.decodeBytes_sound",
    "SciCert.Statistics.StatisticalProcedureSource.OriginalCertificate.source_meaning",
]
JOINT_PROCEDURE_INPUT_AUDITS = ["SciCert.JointProcedureInput." + name for name in [
    "source_procedure", "original_meaning",
]]


def render_joint_procedure_certificate(packet: bytes, limits: Limits | None = None) -> str:
    """Embed only original wrapper bytes in the owned strict-decoder template."""
    limits = limits or Limits()
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(limits.bytes, 16384), "BYTE_LIMIT")
    packet_literal = ",".join(str(byte) for byte in packet)
    return f"""import SciCert.Statistics.StatisticalProcedureSource

set_option maxRecDepth 10000

namespace SciCert.JointProcedureInput
open SciCert.Statistics

def packetBytes : List UInt8 := [{packet_literal}]
def wireLimits : SciCert.Wire.Limits :=
  ⟨{min(limits.bytes, 16384)}, {limits.depth}, {limits.nodes}, {limits.string_chars}⟩
def requested : AdaptiveCompositionSource.Claim := ⟨1/8, 1/8, 1/4, 1/16, 7/16⟩

theorem source_procedure :
    StatisticalProcedureSource.decodeBytes StatisticalProcedureSource.decodeProcedure
      packetBytes wireLimits = some requested := by
  decide +kernel

def certificate : StatisticalProcedureSource.OriginalCertificate
    packetBytes wireLimits requested :=
  ⟨requested, source_procedure, rfl⟩

theorem original_meaning : StatisticalProcedureSource.Meaning
    packetBytes wireLimits requested := certificate.source_meaning

#print axioms source_procedure
#print axioms original_meaning
end SciCert.JointProcedureInput
"""


def render_joint_procedure_rejection_certificate(packet: bytes,
                                                  limits: Limits | None = None) -> str:
    """Prove native rejection of a bounded invalid wrapper without diagnostics."""
    limits = limits or Limits()
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(limits.bytes, 16384), "BYTE_LIMIT")
    packet_literal = ",".join(str(byte) for byte in packet)
    return f"""import SciCert.Statistics.StatisticalProcedureSource

set_option maxRecDepth 10000

namespace SciCert.JointProcedureInput
open SciCert.Statistics

def packetBytes : List UInt8 := [{packet_literal}]
def wireLimits : SciCert.Wire.Limits :=
  ⟨{min(limits.bytes, 16384)}, {limits.depth}, {limits.nodes}, {limits.string_chars}⟩

theorem source_rejected :
    StatisticalProcedureSource.decodeBytes StatisticalProcedureSource.decodeProcedure
      packetBytes wireLimits = none := by
  decide +kernel

#print axioms source_rejected
end SciCert.JointProcedureInput
"""


def replay_joint_procedure(packet: Any, installation: Any, proof_source: Any = None,
                           budget: Budget | None = None) -> dict[str, Any]:
    """Replay the bounded wrapper and reuse the existing adaptive native proof.

    The wrapper decoder establishes syntax and exact composition/context/risk
    bindings only. The nested adaptive replay remains the sole native coverage
    authority. No broader statistical declaration acquires native semantics.
    """
    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    budget = budget or Budget()
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(budget.limits.bytes, 16384), "BYTE_LIMIT")
    if proof_source is None:
        with tempfile.TemporaryDirectory(prefix="scicert-joint-procedure-proof-") as folder:
            return replay_joint_procedure(
                packet, installation, Path(folder) / "Certificate.lean", budget)
    document = ingress(packet, budget.limits)
    outcome = verify_procedure(document)
    require(document["procedure"]["method"] == JOINT_PROCEDURE_METHOD,
            "UNSUPPORTED_LEAN_BACKEND",
            "Only the bounded measurable-joint-calibration wrapper has native replay")
    composition = document["premises"]["composition"]
    composition_raw = canonical(composition, budget.limits)
    request_raw = canonical(composition["claim"], budget.limits)
    adaptive = replay_adaptive_composition(
        composition_raw, request_raw, installation, budget=budget)
    from ..core.owned_kernel import check_owned_source
    evidence = check_owned_source(
        installation, JOINT_PROCEDURE_MODULES, JOINT_PROCEDURE_METHOD_AUDITS,
        JOINT_PROCEDURE_INPUT_AUDITS, render_joint_procedure_certificate(packet, budget.limits),
        proof_source, budget, helpers=[Path(__file__)])
    return {
        "format": "scicert-joint-procedure-kernel-replay/0.1",
        **evidence,
        "claim": adaptive["claim"],
        "source_sha256": raw_digest(packet),
        "composition_source_sha256": adaptive["source_sha256"],
        "request_sha256": adaptive["request_sha256"],
        "native_source_sha256": adaptive["native_source_sha256"],
        "native_profile": "bounded-canonical-continuous-joint-procedure-wrapper/v1",
        "adaptive_native_profile": adaptive["native_profile"],
        "adaptive_replay": adaptive,
        "method": JOINT_PROCEDURE_METHOD,
        "procedure_source_sha256": document["procedure"]["source_digest"],
        "theorem_profile": document["procedure"]["theorem_profile"],
        "measurable_space": document["law"]["parameter_space"],
        "study_sampling": outcome["study_sampling"],
        "stopping": document["execution"]["stopping"],
        "selection_family": document["execution"]["selection_family"],
        "numerical_failure": document["execution"]["numerical_failure"],
        "statistical_risk": document["risk"]["statistical"],
        "numerical_risk": document["risk"]["numerical"],
        "execution_failure_risk": document["risk"]["failure"],
        "selection_risk": document["risk"]["selection"],
        "risk_total": format_q(outcome["risk_total"]),
        "joint_coverage_lower_bound": outcome["joint_coverage_lower_bound"],
        "kernel_json_source_correspondence_established": True,
        "kernel_embedded_composition_correspondence_established": True,
        "kernel_wrapper_coverage_authority": False,
        "primitive_input_capture_in_host_tcb": True,
        "canonical_composition_sha256_in_host_tcb": True,
        "bounded_canonical_native_scope_only": True,
        "arbitrary_statistical_procedures_supported": False,
        "arbitrary_adaptive_identities_supported": False,
        "actual_study_sampling_established": False,
        "empirical_risk_established": False,
        "filtration_acquisition_correspondence_established": False,
        "producer_execution_failure_rate_established": False,
        "physical_qualification_established": False,
        "native_capacity_isolation_qualified": False,
        "production_admitted": False,
    }
