"""Original-byte Lean replay for one bounded joint-assemblage likelihood.

The owned Lean decoder and exact rational arithmetic are the acceptance path.
Python reuses the existing host assay/path semantics only to supply an expected
result that Lean must reconstruct from the same original bytes. Calibration
reference records, chronology integration and empirical qualification are not
silently included in this bounded profile.
"""
from __future__ import annotations

from importlib.resources import files
import json
from pathlib import Path
import tempfile
from typing import Any

from .budget import Budget, Limits
from .codec import ingress, raw_digest
from .errors import require
from .lean_bridge import LeanInstallation
from ..evidence.assemblage_history import evaluate_bounded_likelihood
from ..numerics.rational import rational


PACKAGE = Path(str(files("scicert"))).resolve()
CERTIFICATE_FORMAT = "scicert-joint-assemblage-likelihood/0.1"
NATIVE_PROFILE = "two-taxon-two-history-one-opportunity/v1"
_BYTE_LIMIT = 16_384
_WIRE_MODULES = ["SciCert.Wire." + name for name in [
    "StrictJson", "FormalGrammar", "GrammarLemmas", "ParserSoundness",
    "RecursiveSoundness", "ResourceSoundness", "RationalText", "Fields",
]]
ASSEMBLAGE_LIKELIHOOD_MODULES = _WIRE_MODULES + [
    "SciCert.General.AssemblageLikelihoodSource",
]
ASSEMBLAGE_LIKELIHOOD_METHOD_AUDITS = [
    "SciCert.Wire.Fields.decodeBytes_sound",
    "SciCert.General.AssemblageLikelihoodSource.rational_has_text_meaning",
    "SciCert.General.AssemblageLikelihoodSource.decodeBytes_sound",
    "SciCert.General.AssemblageLikelihoodSource.decodeValidPacket_identity",
    "SciCert.General.AssemblageLikelihoodSource.decodeBytes_valid",
    "SciCert.General.AssemblageLikelihoodSource.decodeReplay_sound",
    "SciCert.General.AssemblageLikelihoodSource.OriginalCertificate.source_meaning",
    "SciCert.General.AssemblageLikelihoodSource.OriginalCertificate.sound",
]
ASSEMBLAGE_LIKELIHOOD_INPUT_AUDITS = [
    "SciCert.AssemblageLikelihoodInput." + name for name in [
        "source_packet", "native_result", "valid_semantics", "original_meaning", "conclusion",
    ]
]


def _packet_prefix(packet: bytes, limits: Limits) -> str:
    packet_literal = ",".join(str(byte) for byte in packet)
    return f"""import SciCert.General.AssemblageLikelihoodSource

set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

namespace SciCert.AssemblageLikelihoodInput
open SciCert.General.AssemblageLikelihoodSource

def packetBytes : List UInt8 := [{packet_literal}]
def wireLimits : SciCert.Wire.Limits :=
  ⟨{min(limits.bytes, _BYTE_LIMIT)}, {limits.depth}, {limits.nodes}, {limits.string_chars}⟩
"""


def _lean_string(value: str) -> str:
    # Strict ingress limits semantic strings to printable ASCII. JSON escaping is
    # also Lean string escaping, so producer text cannot inject proof syntax.
    return json.dumps(value, ensure_ascii=True)


def _lean_rational(value: Any) -> str:
    number = rational(value, 256)
    return f"(({number.numerator} : ℚ) / {number.denominator})"


def _lean_call(value: str) -> str:
    return {
        "positive": ".positive", "negative": ".negative",
        "unreported": ".unreported", "unknown": ".unknown",
    }[value]


def _lean_result(result: dict[str, Any]) -> str:
    observation = result["observation"]
    calls = ", ".join(_lean_call(observation["calls"][taxon]) for taxon in result["taxa"])
    histories = []
    for history in result["histories"]:
        histories.append("    ⟨" + ", ".join([
            _lean_string(history["id"]), _lean_rational(history["prior"]),
            _lean_rational(history["likelihood"]), _lean_rational(history["unnormalized_mass"]),
            _lean_rational(history["posterior"]),
        ]) + "⟩")
    return "\n".join([
        "  ⟨[" + ", ".join(_lean_string(taxon) for taxon in result["taxa"]) + "],",
        "    ⟨" + ", ".join([
            _lean_string(observation["sample"]), _lean_string(observation["family"]),
            _lean_string(observation["event"]), "[" + calls + "]",
        ]) + "⟩,",
        f"    {_lean_rational(result['shared_fraction'])},",
        f"    {_lean_rational(result['conditioning_mass'])},",
        "    [\n" + ",\n".join(histories) + "\n    ]⟩",
    ])


def render_assemblage_likelihood_certificate(
        packet: bytes, limits: Limits | None = None) -> str:
    """Embed original bytes and a host-expected result for native reconstruction."""
    limits = limits or Limits()
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(limits.bytes, _BYTE_LIMIT), "BYTE_LIMIT")
    expected = evaluate_bounded_likelihood(ingress(packet, limits))
    return _packet_prefix(packet, limits) + f"""
def expected : ReplayResult :=
{_lean_result(expected)}

theorem source_packet :
    (decodeBytes decodeValidPacket packetBytes wireLimits).isSome = true := by
  decide +kernel

theorem native_result : decodeBytes decodeReplay packetBytes wireLimits = some expected := by
  decide +kernel

theorem valid_semantics :
    ∃ packet, decodeBytes decodeValidPacket packetBytes wireLimits = some packet ∧
      packet.Valid := by
  obtain ⟨packet, decoded⟩ := Option.isSome_iff_exists.mp source_packet
  exact ⟨packet, decoded, decodeBytes_valid decoded⟩

def certificate : OriginalCertificate packetBytes wireLimits expected :=
  ⟨expected, native_result, rfl⟩

theorem original_meaning : Meaning packetBytes wireLimits expected :=
  certificate.source_meaning

theorem conclusion : Meaning packetBytes wireLimits expected := certificate.sound

#print axioms source_packet
#print axioms native_result
#print axioms valid_semantics
#print axioms original_meaning
#print axioms conclusion
end SciCert.AssemblageLikelihoodInput
"""


def render_assemblage_likelihood_rejection_certificate(
        packet: bytes, limits: Limits | None = None) -> str:
    """Prove native semantic rejection without invoking host acceptance."""
    limits = limits or Limits()
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(limits.bytes, _BYTE_LIMIT), "BYTE_LIMIT")
    return _packet_prefix(packet, limits) + """
theorem source_rejected : decodeBytes decodeValidPacket packetBytes wireLimits = none := by
  decide +kernel

#print axioms source_rejected
end SciCert.AssemblageLikelihoodInput
"""


def replay_assemblage_likelihood(
        packet: Any, installation: Any, proof_source: Any = None,
        budget: Budget | None = None) -> dict[str, Any]:
    """Freshly decode and recompute one bounded likelihood without fallback."""
    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    budget = budget or Budget()
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(budget.limits.bytes, _BYTE_LIMIT), "BYTE_LIMIT")
    if proof_source is None:
        with tempfile.TemporaryDirectory(prefix="scicert-assemblage-likelihood-proof-") as folder:
            return replay_assemblage_likelihood(
                packet, installation, Path(folder) / "Certificate.lean", budget)

    # Host success supplies only an expected value. `native_result` must rebuild
    # every path likelihood, mass and posterior from packetBytes in owned Lean.
    expected = evaluate_bounded_likelihood(ingress(packet, budget.limits))
    from .owned_kernel import check_owned_source
    evidence = check_owned_source(
        installation, ASSEMBLAGE_LIKELIHOOD_MODULES,
        ASSEMBLAGE_LIKELIHOOD_METHOD_AUDITS, ASSEMBLAGE_LIKELIHOOD_INPUT_AUDITS,
        render_assemblage_likelihood_certificate(packet, budget.limits),
        proof_source, budget,
        helpers=[Path(__file__), PACKAGE / "evidence/assemblage_history.py",
                 PACKAGE / "evidence/assemblage_assay.py"])
    return {
        "format": "scicert-joint-assemblage-likelihood-kernel-replay/0.1",
        **evidence,
        "source_sha256": raw_digest(packet),
        "native_profile": NATIVE_PROFILE,
        "status": "CONDITIONAL",
        "resolution": "NATIVE_REPLAY_CHECKED",
        "native_result": expected,
        "kernel_json_source_correspondence_established": True,
        "kernel_calibrated_path_mixture_replay_established": True,
        "kernel_preservation_recovery_classification_replay_established": True,
        "kernel_censoring_unknown_semantics_replay_established": True,
        "kernel_history_likelihood_replay_established": True,
        "kernel_history_posterior_consumer_replay_established": True,
        "kernel_source_reuse_guards_replay_established": True,
        "primitive_input_capture_in_host_tcb": True,
        "json_parameter_interpretation_in_host_tcb": False,
        "host_raw_sha256_binding_in_tcb": True,
        "host_fallback_used": False,
        "digest_only_acceptance": False,
        "bounded_native_scope_only": True,
        "taxon_count_limit": 2,
        "history_count_limit": 2,
        "opportunity_count_limit": 1,
        "paths_per_truth_limit": 8,
        "calibration_interval_declared_and_checked": True,
        "calibration_reference_records_replayed": False,
        "calibration_confidence_bounds_recomputed": False,
        "chronology_or_age_integration_replayed": False,
        "source_payloads_authenticated": False,
        "field_transfer_established": False,
        "real_observation_validation_established": False,
        "empirical_adequacy_established": False,
        "physical_qualification_established": False,
        "physical_qualification": "NOT_ESTABLISHED",
        "qualification_status": "NOT_QUALIFIED",
        "production_admitted": False,
    }
