"""Original-byte native replay for bounded base and continuous historical UQ.

The owned Lean decoders consume either the complete base two-history certificate
or the retained two-history/four-component continuous certificate. Chronology,
affine enclosures and held-out compatibility are always recomputed natively;
exact component integration and coverage are added by the continuous profile.
The continuous profile also integrates the ages whose pointwise inverse bands
contain the nominal parameter.
Python supplies only expected results that must equal independently reconstructed
Lean results. Rejection never falls back to host verification or digest comparison.
"""
from __future__ import annotations

from importlib.resources import files
import json
from pathlib import Path
import tempfile
from typing import Any

from . import wire_document_native
from .budget import Budget, Limits
from .codec import ingress, raw_digest
from .errors import require
from .lean_bridge import LeanInstallation
from .owned_kernel import check_owned_source
from .owned_library import ordered_imports
from ..evidence.historical_uq import verify_historical_uq
from ..numerics.rational import format_q, rational


PACKAGE = Path(str(files("scicert"))).resolve()
NATIVE_PROFILE = "bounded-canonical-continuous-piecewise-affine-historical-uq/v1"
KERNEL_SCOPE = "original-byte-two-history-four-component-affine-mass-enclosure-coverage-only"
BASE_NATIVE_PROFILE = "bounded-canonical-base-two-history-historical-uq/v1"
BASE_KERNEL_SCOPE = "original-byte-two-history-chronology-affine-enclosure-held-out-only"
_BYTE_LIMIT = 16384
_WIRE_MODULES = ["SciCert.Wire." + name for name in [
    "StrictJson", "FormalGrammar", "GrammarLemmas", "ParserSoundness",
    "RecursiveSoundness", "ResourceSoundness", "RationalText", "Fields",
]]
HISTORICAL_UQ_MODULES = _WIRE_MODULES + [
    "SciCert.UQ.HistoricalUQ", "SciCert.UQ.HistoricalUQSource",
]
HISTORICAL_UQ_POINTWISE_MODULE = "SciCert.UQ.HistoricalUQPointwise"
_POINTWISE_METHOD_AUDIT = HISTORICAL_UQ_POINTWISE_MODULE + ".original_event_meaning"
_POINTWISE_INPUT_AUDIT = "SciCert.HistoricalUQInput.pointwise_event_integral"
_COMPOSED_REPLAY_METHOD_AUDIT = "SciCert.UQ.HistoricalUQSource.decodeReplay_value_sound"
_COMPOSED_BASE_METHOD_AUDIT = "SciCert.UQ.HistoricalUQSource.decodeBaseReplay_value_sound"
_COMPOSED_INPUT_AUDITS = [
    "SciCert.HistoricalUQInput.packetValid",
    "SciCert.HistoricalUQInput.packetResources",
]
HISTORICAL_UQ_METHOD_AUDITS = [
    "SciCert.Wire.Fields.decodeBytes_sound",
    "SciCert.UQ.HistoricalUQ.affineCompatibleAges_iff",
    "SciCert.UQ.HistoricalUQSource.decodeBytes_sound",
    "SciCert.UQ.HistoricalUQSource.decodeValidPacket_spec",
    "SciCert.UQ.HistoricalUQSource.decodeReplay_sound",
    "SciCert.UQ.HistoricalUQSource.Meaning.pointwise_coverage",
    "SciCert.UQ.HistoricalUQSource.OriginalCertificate.source_meaning",
    "SciCert.UQ.HistoricalUQSource.OriginalCertificate.sound",
]
HISTORICAL_UQ_BASE_METHOD_AUDITS = [
    "SciCert.Wire.Fields.decodeBytes_sound",
    "SciCert.UQ.HistoricalUQSource.decodeBytes_sound",
    "SciCert.UQ.HistoricalUQSource.decodeBaseValidPacket_spec",
    "SciCert.UQ.HistoricalUQSource.decodeBaseReplay_sound",
    "SciCert.UQ.HistoricalUQSource.BaseOriginalCertificate.source_meaning",
    "SciCert.UQ.HistoricalUQSource.BaseOriginalCertificate.sound",
]
HISTORICAL_UQ_INPUT_AUDITS = ["SciCert.HistoricalUQInput." + name for name in [
    "source_packet", "native_result", "original_meaning", "conclusion",
]]


def _lean_string(value: str) -> str:
    return json.dumps(value, ensure_ascii=True)


def _lean_rational(value: Any) -> str:
    number = rational(value if type(value) is str else format_q(value), 256)
    return f"(({number.numerator} : ℚ) / {number.denominator})"


def _lean_interval(value: dict[str, Any]) -> str:
    return f"⟨{_lean_rational(value['lower'])}, {_lean_rational(value['upper'])}⟩"


def _lean_bool(value: bool) -> str:
    return "true" if value else "false"


def _lean_strings(values: list[str]) -> str:
    return "[" + ", ".join(_lean_string(value) for value in values) + "]"


def _expected_component(component: dict[str, Any]) -> str:
    return "⟨" + ", ".join([
        _lean_string(component["component_id"]),
        _lean_string(component["history_id"]),
        _lean_string(component["age_mode_id"]),
        _lean_rational(component["unnormalized_mass"]),
        _lean_rational(component["posterior_weight"]),
        _lean_rational(component["age_mean"]),
        _lean_interval(component["age_enclosure"]),
        _lean_rational(component["state_mean"]),
        _lean_interval(component["state_enclosure"]),
        _lean_interval(component["inverse_enclosure"]),
        _lean_interval(component["prediction_enclosure"]),
        _lean_bool(component["nominal_uplift_enclosed"]),
        _lean_bool(component["held_out_observation_compatible"]),
    ]) + "⟩"


def _expected_history_result(history: dict[str, Any]) -> str:
    return "⟨" + ", ".join([
        _lean_string(history["history_id"]),
        _lean_interval(history["inverse_enclosure"]),
        _lean_interval(history["prediction_enclosure"]),
        _lean_bool(history["nominal_uplift_enclosed"]),
        _lean_bool(history["held_out_observation_compatible"]),
    ]) + "⟩"


def render_base_replay_result(host: dict[str, Any]) -> str:
    histories = ", ".join(_expected_history_result(history) for history in host["history_results"])
    return f"""⟨{_lean_interval(host['analysis_state_enclosure'])},
  {_lean_interval(host['global_inverse_enclosure'])},
  {_lean_interval(host['global_prediction_enclosure'])},
  {_lean_strings(host['retained_histories'])}, [{histories}],
  {_lean_interval(host['held_out_observation']['observation_enclosure'])},
  {_lean_bool(host['held_out_observation']['compatible_with_any_retained_history'])}, true⟩"""


def render_continuous_replay_result(host: dict[str, Any]) -> str:
    continuous = host["continuous_reference"]
    require(continuous is not None, "NATIVE_PROFILE_UNSUPPORTED")
    components = ",\n    ".join(_expected_component(component) for component in continuous["components"])
    numerator, denominator = format_q(continuous["pointwise_model_conditional_coverage"]).split("/")
    return f"""⟨{_lean_interval(host['analysis_state_enclosure'])},
  {_lean_interval(host['global_inverse_enclosure'])},
  {_lean_interval(host['global_prediction_enclosure'])},
  {_lean_strings(host['retained_histories'])}, {_lean_strings(continuous['retained_components'])},
  {_lean_rational(continuous['normalizer'])}, {_lean_rational(continuous['model_conditional_coverage'])},
  [
    {components}
  ], {_lean_interval(host['held_out_observation']['observation_enclosure'])},
  {_lean_bool(continuous['held_out_observation_compatible_with_any_component'])},
  true, (({numerator} : ℚ) / {denominator})⟩"""


def _packet_context(limits: Limits) -> str:
    return f"""set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

namespace SciCert.HistoricalUQInput
open SciCert.UQ.HistoricalUQ
open SciCert.UQ.HistoricalUQSource

def wireLimits : SciCert.Wire.Limits :=
  ⟨{min(limits.bytes, _BYTE_LIMIT)}, {limits.depth}, {limits.nodes}, {limits.string_chars}⟩
"""


def _packet_prefix(packet: bytes, limits: Limits) -> str:
    packet_literal = ",".join(str(byte) for byte in packet)
    return (f"import SciCert.UQ.HistoricalUQSource\n\n{_packet_context(limits)}"
            f"def packetBytes : List UInt8 := [{packet_literal}]\n")


def render_historical_uq_certificate(packet: bytes, limits: Limits | None = None) -> str:
    """Embed original bytes and an expected result for independent native replay."""
    limits = limits or Limits()
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(limits.bytes, _BYTE_LIMIT), "BYTE_LIMIT")
    value = ingress(packet, limits)
    host = verify_historical_uq(value)
    continuous = host["continuous_reference"] is not None
    module = HISTORICAL_UQ_POINTWISE_MODULE if continuous else "SciCert.UQ.HistoricalUQSource"
    declarations, _ = wire_document_native.render_document("packet", packet, compositional=True)
    prefix = (f"import {module}\nimport {wire_document_native.MODULE}\n\n"
              + _packet_context(limits) + "\n".join(declarations) + f"""

theorem packetResources : SciCert.Wire.Grammar.Admissible wireLimits packetBytes packetValue := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, _, _, _, ({wire_document_native.render_shape(value)}), ?_, ?_, ?_⟩
  all_goals decide +kernel

#print axioms packetResources
""")
    if not continuous:
        return prefix + f"""
def expected : BaseReplayResult :=
  {render_base_replay_result(host)}

theorem source_packet :
    (decodeBaseValidPacket packetValue).isSome = true := by
  decide +kernel

theorem native_result : decodeBaseReplay packetValue = some expected := by
  decide +kernel

theorem original_meaning : BaseMeaning packetBytes wireLimits expected :=
  decodeBaseReplay_value_sound packetValid packetResources native_result

theorem conclusion : BaseMeaning packetBytes wireLimits expected := original_meaning

#print axioms source_packet
#print axioms native_result
#print axioms original_meaning
#print axioms conclusion
end SciCert.HistoricalUQInput
"""
    return prefix + f"""
def expected : ReplayResult :=
  {render_continuous_replay_result(host)}

theorem source_packet :
    (decodeValidPacket packetValue).isSome = true := by
  decide +kernel

theorem native_result : decodeReplay packetValue = some expected := by
  decide +kernel

theorem original_meaning : Meaning packetBytes wireLimits expected :=
  decodeReplay_value_sound packetValid packetResources native_result

theorem conclusion : Meaning packetBytes wireLimits expected := original_meaning

theorem pointwise_event_integral :
    SciCert.UQ.HistoricalUQPointwise.OriginalEventMeaning packetBytes wireLimits expected.pointwiseCoverage :=
  SciCert.UQ.HistoricalUQPointwise.original_event_meaning conclusion

#print axioms source_packet
#print axioms native_result
#print axioms original_meaning
#print axioms conclusion
#print axioms pointwise_event_integral
end SciCert.HistoricalUQInput
"""


def render_historical_uq_rejection_certificate(
        packet: bytes, limits: Limits | None = None) -> str:
    """Prove native rejection of one invalid packet in the bounded profile."""
    limits = limits or Limits()
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(limits.bytes, _BYTE_LIMIT), "BYTE_LIMIT")
    document = ingress(packet, limits)
    continuous = type(document) is dict and (
        "continuous_reference" in document or "continuous_claim" in document)
    decoder = "decodeValidPacket" if continuous else "decodeBaseValidPacket"
    return _packet_prefix(packet, limits) + f"""
theorem source_rejected : decodeBytes {decoder} packetBytes wireLimits = none := by
  decide +kernel

#print axioms source_rejected
end SciCert.HistoricalUQInput
"""


def _formatted(value: Any) -> str:
    return value if type(value) is str else format_q(value)


def _formatted_interval(value: dict[str, Any]) -> dict[str, str]:
    return {key: _formatted(value[key]) for key in ("lower", "upper")}


def native_base_result(host: dict[str, Any]) -> dict[str, Any]:
    """Exact common projection for standalone and nested native-result binding."""
    return {
        "analysis_state_enclosure": _formatted_interval(host["analysis_state_enclosure"]),
        "global_inverse_enclosure": _formatted_interval(host["global_inverse_enclosure"]),
        "global_prediction_enclosure": _formatted_interval(host["global_prediction_enclosure"]),
        "retained_histories": host["retained_histories"],
        "history_results": [{
            "history_id": history["history_id"],
            "inverse_enclosure": _formatted_interval(history["inverse_enclosure"]),
            "prediction_enclosure": _formatted_interval(history["prediction_enclosure"]),
            "nominal_uplift_enclosed": history["nominal_uplift_enclosed"],
            "held_out_observation_compatible": history["held_out_observation_compatible"],
        } for history in host["history_results"]],
        "held_out_observation_enclosure": _formatted_interval(
            host["held_out_observation"]["observation_enclosure"]),
        "held_out_observation_compatible_with_any_history":
            host["held_out_observation"]["compatible_with_any_retained_history"],
        "confirmation_sources_separated": True,
    }


def native_continuous_result(host: dict[str, Any]) -> dict[str, Any]:
    continuous = host["continuous_reference"]
    components = [{
        "component_id": component["component_id"],
        "history_id": component["history_id"],
        "age_mode_id": component["age_mode_id"],
        "unnormalized_mass": format_q(component["unnormalized_mass"]),
        "posterior_weight": format_q(component["posterior_weight"]),
        "age_mean": format_q(component["age_mean"]),
        "age_enclosure": {
            key: format_q(component["age_enclosure"][key]) for key in ("lower", "upper")
        },
        "state_mean": format_q(component["state_mean"]),
        "state_enclosure": {
            key: format_q(component["state_enclosure"][key]) for key in ("lower", "upper")
        },
        "inverse_enclosure": {
            key: format_q(component["inverse_enclosure"][key]) for key in ("lower", "upper")
        },
        "prediction_enclosure": {
            key: format_q(component["prediction_enclosure"][key]) for key in ("lower", "upper")
        },
        "nominal_uplift_enclosed": component["nominal_uplift_enclosed"],
        "held_out_observation_compatible": component["held_out_observation_compatible"],
    } for component in continuous["components"]]
    return {
        "analysis_state_enclosure": {
            key: format_q(host["analysis_state_enclosure"][key]) for key in ("lower", "upper")
        },
        "global_inverse_enclosure": {
            key: format_q(host["global_inverse_enclosure"][key]) for key in ("lower", "upper")
        },
        "global_prediction_enclosure": {
            key: format_q(host["global_prediction_enclosure"][key]) for key in ("lower", "upper")
        },
        "retained_histories": host["retained_histories"],
        "retained_components": continuous["retained_components"],
        "normalizer": format_q(continuous["normalizer"]),
        "model_conditional_coverage": format_q(continuous["model_conditional_coverage"]),
        "pointwise_model_conditional_coverage": format_q(continuous["pointwise_model_conditional_coverage"]),
        "components": components,
        "held_out_observation_enclosure": {
            key: format_q(host["held_out_observation"]["observation_enclosure"][key])
            for key in ("lower", "upper")
        },
        "held_out_observation_compatible_with_any_component":
            continuous["held_out_observation_compatible_with_any_component"],
        "confirmation_sources_separated": True,
    }


def replay_historical_uq(
        packet: Any, installation: Any, proof_source: Any = None,
        budget: Budget | None = None) -> dict[str, Any]:
    """Freshly decode and recompute one bounded historical-UQ certificate."""
    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    budget = budget or Budget()
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(budget.limits.bytes, _BYTE_LIMIT), "BYTE_LIMIT")
    if proof_source is None:
        with tempfile.TemporaryDirectory(prefix="scicert-historical-uq-proof-") as folder:
            return replay_historical_uq(
                packet, installation, Path(folder) / "Certificate.lean", budget)

    # This host result is expected data only. Native compilation must reconstruct
    # it from packetBytes, and no host success is accepted after native rejection.
    host = verify_historical_uq(ingress(packet, budget.limits))
    continuous = host["continuous_reference"] is not None
    if continuous:
        module = HISTORICAL_UQ_POINTWISE_MODULE
        method_audits = [*HISTORICAL_UQ_METHOD_AUDITS, _POINTWISE_METHOD_AUDIT,
                         _COMPOSED_REPLAY_METHOD_AUDIT]
        input_audits = [*HISTORICAL_UQ_INPUT_AUDITS, _POINTWISE_INPUT_AUDIT]
    else:
        module = "SciCert.UQ.HistoricalUQSource"
        method_audits = [*HISTORICAL_UQ_BASE_METHOD_AUDITS, _COMPOSED_BASE_METHOD_AUDIT]
        input_audits = HISTORICAL_UQ_INPUT_AUDITS
    modules = ordered_imports(installation, [module, wire_document_native.MODULE], budget)
    evidence = check_owned_source(
        installation, modules, [*method_audits, wire_document_native.COMPOSITIONAL_BYTE_METHOD],
        [*input_audits, *_COMPOSED_INPUT_AUDITS],
        render_historical_uq_certificate(packet, budget.limits),
        proof_source, budget,
        helpers=[
            Path(__file__), PACKAGE / "evidence/historical_uq.py",
            PACKAGE / "evidence/chronology_inference.py",
            Path(wire_document_native.__file__),
        ])
    return {
        "format": "scicert-historical-uq-kernel-replay/0.1",
        **evidence,
        "source_sha256": raw_digest(packet),
        "native_profile": NATIVE_PROFILE if continuous else BASE_NATIVE_PROFILE,
        "kernel_scope": KERNEL_SCOPE if continuous else BASE_KERNEL_SCOPE,
        "status": "OPEN",
        "resolution": "SOURCE_PREMISES_REQUIRED",
        "native_result": native_continuous_result(host) if continuous else native_base_result(host),
        "model_conditional_coverage": (format_q(
            host["continuous_reference"]["model_conditional_coverage"])
            if continuous else None),
        "coverage_authority": ("exact-model-conditional-nominal-history-parameter/v1"
            if continuous else "not-applicable-base-discrete-histories/v1"),
        "kernel_json_source_correspondence_established": True,
        "native_original_byte_historical_uq_replay_established": True,
        "native_discrete_chronology_claims_replay_established": True,
        "native_chronology_state_prior_integration_replay_established": True,
        "native_base_two_history_historical_uq_replay_established": True,
        "native_base_inverse_prediction_enclosure_replay_established": True,
        "native_retained_histories_replay_established": True,
        "native_base_held_out_compatibility_replay_established": True,
        "native_continuous_four_component_replay_established": continuous,
        "native_material_component_retention_replay_established": continuous,
        "native_affine_inverse_prediction_enclosure_replay_established": True,
        "native_declared_error_channels_replay_established": True,
        "native_held_out_overlap_replay_established": True,
        "native_unnormalized_mass_normalizer_coverage_replay_established": continuous,
        "native_pointwise_coverage_replay_established": continuous,
        "native_source_separation_replay_established": True,
        "host_fallback_used": False,
        "digest_only_acceptance_used": False,
        "primitive_input_capture_in_host_tcb": True,
        "host_raw_sha256_binding_in_tcb": True,
        "json_parameter_interpretation_in_host_tcb": False,
        "bounded_canonical_native_scope_only": True,
        "arbitrary_historical_uq_inputs_supported": False,
        "history_count_limit": 2,
        "continuous_component_count_limit": 4 if continuous else 0,
        "frequentist_or_empirical_coverage_established": False,
        "continuous_posterior_coverage_established": False,
        "actual_acquisition_independence_established": False,
        "held_out_validation_established": False,
        "empirical_history_selection_or_validation_established": False,
        "physical_or_production_qualification_established": False,
        "physical_qualification_established": False,
        "production_admitted": False,
        "qualification_status": "NOT_QUALIFIED",
    }
