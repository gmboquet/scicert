"""Original-byte native replay for the bounded proxy-dependence reference."""
from __future__ import annotations

from pathlib import Path
import tempfile
from typing import Any

from .budget import Budget, Limits
from .codec import ingress, raw_digest
from .errors import require
from .lean_bridge import LeanInstallation
from ..evidence.proxy_dependence import verify_proxy_dependence


NATIVE_PROFILE = "bounded-canonical-synthetic-proxy-dependence/v1"
_BYTE_LIMIT = 16384
_PROXY_MODULES = [
    "SciCert.Analysis", "SciCert.EventBounds", "SciCert.Statistics.Risk",
    "SciCert.Statistics.UniformUnit", "SciCert.Statistics.ProxyDependence",
]
_WIRE_MODULES = ["SciCert.Wire." + name for name in [
    "StrictJson", "FormalGrammar", "GrammarLemmas", "ParserSoundness",
    "RecursiveSoundness", "ResourceSoundness", "RationalText", "Fields",
]]
PROXY_DEPENDENCE_MODULES = _PROXY_MODULES + _WIRE_MODULES + [
    "SciCert.Statistics.ProxyDependenceSource",
]
PROXY_DEPENDENCE_METHOD_AUDITS = [
    "SciCert.EventBounds.finite_union",
    "SciCert.Statistics.Risk.union",
    "SciCert.Statistics.ProxyDependence.siteA_mass",
    "SciCert.Statistics.ProxyDependence.siteB_mass",
    "SciCert.Statistics.ProxyDependence.union_risk",
    "SciCert.Statistics.ProxyDependence.coverage_complement",
    "SciCert.Wire.Fields.decodeBytes_sound",
    "SciCert.Statistics.ProxyDependenceSource.decodeBytes_sound",
    "SciCert.Statistics.ProxyDependenceSource.OriginalCertificate.source_meaning",
    "SciCert.Statistics.ProxyDependenceSource.meaning_exact_result",
    "SciCert.Statistics.ProxyDependenceSource.meaning_coverage",
    "SciCert.Statistics.ProxyDependenceSource.OriginalCertificate.sound",
    "SciCert.Statistics.ProxyDependenceSource.OriginalCertificate.exact_result",
]
PROXY_DEPENDENCE_INPUT_AUDITS = ["SciCert.ProxyDependenceInput." + name for name in [
    "native_valid", "source_packet", "original_meaning", "exact_result", "conclusion",
]]


def _packet_prefix(packet: bytes, limits: Limits) -> str:
    packet_literal = ",".join(str(byte) for byte in packet)
    return f"""import SciCert.Statistics.ProxyDependenceSource

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace SciCert.ProxyDependenceInput
open SciCert.Statistics
open SciCert.Statistics.ProxyDependenceSource

def packetBytes : List UInt8 := [{packet_literal}]
def wireLimits : SciCert.Wire.Limits :=
  ⟨{min(limits.bytes, _BYTE_LIMIT)}, {limits.depth}, {limits.nodes}, {limits.string_chars}⟩
"""


def render_proxy_dependence_certificate(packet: bytes, limits: Limits | None = None) -> str:
    """Embed only the original packet bytes in the verifier-owned template."""
    limits = limits or Limits()
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(limits.bytes, _BYTE_LIMIT), "BYTE_LIMIT")
    return _packet_prefix(packet, limits) + """
def requested : Claim := ⟨3/20, 17/20, 2⟩

theorem native_valid : Valid requested := by
  decide +kernel

theorem source_packet : decodeBytes decodePacket packetBytes wireLimits = some requested := by
  decide +kernel

def certificate : OriginalCertificate packetBytes wireLimits requested :=
  ⟨requested, source_packet, rfl, native_valid⟩

theorem original_meaning : Meaning packetBytes wireLimits requested :=
  certificate.source_meaning

theorem exact_result : requested.riskUpper = 3/20 ∧
    requested.coverageLower = 17/20 ∧ requested.effectiveUnits = 2 :=
  certificate.exact_result

theorem conclusion : requested.coverage := certificate.sound.2

#print axioms native_valid
#print axioms source_packet
#print axioms original_meaning
#print axioms exact_result
#print axioms conclusion
end SciCert.ProxyDependenceInput
"""


def render_proxy_dependence_rejection_certificate(
        packet: bytes, limits: Limits | None = None) -> str:
    """Prove strict native rejection of a changed bounded-reference packet."""
    limits = limits or Limits()
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(limits.bytes, _BYTE_LIMIT), "BYTE_LIMIT")
    return _packet_prefix(packet, limits) + """
theorem source_rejected : decodeBytes decodeValidPacket packetBytes wireLimits = none := by
  decide +kernel

#print axioms source_rejected
end SciCert.ProxyDependenceInput
"""


def _reference_unit_results() -> list[dict[str, Any]]:
    digest = "sha256:" + "a" * 64
    return [
        {
            "inference_unit": "site-a", "archive_identity": "site-a-archive",
            "specimen_identity": "site-a-specimen",
            "source_family": "shared-basin-archive/v1",
            "chronology_group": "site-a-chronology",
            "calibration_group": "site-a-calibration",
            "bad_event": "site-a-shared-failure", "bad_risk": "1/20",
            "record_ids": ["OSL", "radiocarbon"],
            "proxy_types": ["optically-stimulated-luminescence/v1", "radiocarbon/v1"],
            "encoding_digests": [digest], "collapsed_record_count": 1,
            "reencoded_identity_count": 1,
        },
        {
            "inference_unit": "site-b", "archive_identity": "site-b-archive",
            "specimen_identity": "site-b-specimen",
            "source_family": "shared-basin-archive/v1",
            "chronology_group": "site-b-chronology",
            "calibration_group": "site-b-calibration",
            "bad_event": "site-b-shared-failure", "bad_risk": "1/10",
            "record_ids": ["tree-ring"], "proxy_types": ["tree-ring/v1"],
            "encoding_digests": [digest], "collapsed_record_count": 0,
            "reencoded_identity_count": 1,
        },
    ]


def replay_proxy_dependence(packet: Any, installation: Any, proof_source: Any = None,
                            budget: Budget | None = None) -> dict[str, Any]:
    """Freshly decode and prove the exact bounded reference without fallback."""
    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    budget = budget or Budget()
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(budget.limits.bytes, _BYTE_LIMIT), "BYTE_LIMIT")
    if proof_source is None:
        with tempfile.TemporaryDirectory(prefix="scicert-proxy-dependence-proof-") as folder:
            return replay_proxy_dependence(
                packet, installation, Path(folder) / "Certificate.lean", budget)

    # Host acceptance is only a preliminary contract check. It cannot turn a
    # native rejection into acceptance; the original bytes are checked below.
    verify_proxy_dependence(ingress(packet, budget.limits))
    from .owned_kernel import check_owned_source
    evidence = check_owned_source(
        installation, PROXY_DEPENDENCE_MODULES, PROXY_DEPENDENCE_METHOD_AUDITS,
        PROXY_DEPENDENCE_INPUT_AUDITS,
        render_proxy_dependence_certificate(packet, budget.limits),
        proof_source, budget, helpers=[Path(__file__)])
    return {
        "format": "scicert-proxy-dependence-kernel-replay/0.1",
        **evidence,
        "source_sha256": raw_digest(packet),
        "native_profile": NATIVE_PROFILE,
        "law_identity": "synthetic-correlated-proxy-law/v1",
        "study_sampling": "synthetic",
        "record_count": 3,
        "archive_count": 2,
        "specimen_count": 2,
        "effective_inference_units": 2,
        "unique_bad_event_count": 2,
        "risk_upper": "3/20",
        "coverage_lower_bound": "17/20",
        "inference_unit_results": _reference_unit_results(),
        "independence_assumed": False,
        "product_of_marginals_used": False,
        "duplicate_or_reencoded_records_add_no_weight": True,
        "event_premises_retained": True,
        "kernel_json_source_correspondence_established": True,
        "kernel_identity_partition_replay_established": True,
        "kernel_duplicate_free_union_replay_established": True,
        "kernel_exact_rational_risk_coverage_replay_established": True,
        "primitive_input_capture_in_host_tcb": True,
        "json_parameter_interpretation_in_host_tcb": False,
        "host_fallback_used": False,
        "bounded_canonical_native_scope_only": True,
        "arbitrary_proxy_identities_supported": False,
        "additional_reencoded_records_supported": False,
        "actual_record_acquisition_established": False,
        "actual_study_sampling_established": False,
        "empirical_joint_law_established": False,
        "empirical_coverage_established": False,
        "physical_qualification_established": False,
        "production_admitted": False,
        "qualification_status": "NOT_QUALIFIED",
    }
