"""Original-byte Lean replay for one bounded temporal-target conversion.

The verifier-owned wrapper contains a source target, destination axis and claimed
converted target. Lean strictly decodes the original bytes and independently
recomputes exact-rational conversion, canonical support and the structural target
identity key. Python only supplies an expected value that the kernel must match.
No host fallback, physical calibration, empirical validation or averaging integral
is provided.
"""
from __future__ import annotations

from copy import deepcopy
from importlib.resources import files
import json
from pathlib import Path
import tempfile
from typing import Any

from .budget import Budget, Limits
from .codec import ingress, raw_digest
from .errors import require
from .lean_bridge import LeanInstallation
from .scientific_types import (
    TemporalTarget,
    TimeAxis,
    convert_temporal_target,
    temporal_target,
    time_axis,
)


PACKAGE = Path(str(files("scicert"))).resolve()
CERTIFICATE_FORMAT = "scicert-temporal-target-conversion/0.1"
NATIVE_PROFILE = "single-exact-rational-axis-conversion/v1"
_BYTE_LIMIT = 16_384
_WIRE_MODULES = ["SciCert.Wire." + name for name in [
    "StrictJson", "FormalGrammar", "GrammarLemmas", "ParserSoundness",
    "RecursiveSoundness", "ResourceSoundness", "RationalText", "Fields",
]]
TEMPORAL_TARGET_MODULES = _WIRE_MODULES + ["SciCert.General.TemporalTargetSource"]
TEMPORAL_TARGET_METHOD_AUDITS = [
    "SciCert.Wire.Fields.decodeBytes_sound",
    "SciCert.General.TemporalTargetSource.rational_has_text_meaning",
    "SciCert.General.TemporalTargetSource.decodeBytes_sound",
    "SciCert.General.TemporalTargetSource.decodeValidPacket_identity",
    "SciCert.General.TemporalTargetSource.decodeBytes_valid",
    "SciCert.General.TemporalTargetSource.decodeReplay_sound",
    "SciCert.General.TemporalTargetSource.OriginalCertificate.source_meaning",
    "SciCert.General.TemporalTargetSource.OriginalCertificate.sound",
]
TEMPORAL_TARGET_INPUT_AUDITS = [
    "SciCert.TemporalTargetInput." + name for name in [
        "source_packet", "native_result", "identity_semantics", "original_meaning", "conclusion",
    ]
]


def _axis_payload(axis: TimeAxis) -> dict[str, Any]:
    return {
        "convention_id": axis.convention_id,
        "canonical_meaning": axis.canonical_meaning,
        "unit": axis.unit,
        "direction": axis.direction,
        "epoch_offset": axis.epoch_offset,
        "source_digest": axis.source_digest,
    }


def _target_payload(target: TemporalTarget) -> dict[str, Any]:
    return {
        "id": target.identifier,
        "kind": target.kind,
        "dimension": list(target.dimension),
        "scale": target.scale,
        "axis": None if target.axis is None else _axis_payload(target.axis),
        "support": deepcopy(target.support),
        "operator": deepcopy(target.operator),
    }


def temporal_target_conversion_certificate(
        target: TemporalTarget, destination: TimeAxis | dict[str, Any]) -> dict[str, Any]:
    """Build the explicit verifier-owned single-conversion wrapper schema."""
    require(type(target) is TemporalTarget, "TEMPORAL_TARGET_REQUIRED")
    destination = time_axis(destination) if type(destination) is dict else destination
    require(type(destination) is TimeAxis, "TIME_AXIS_REQUIRED")
    converted = convert_temporal_target(target, destination)
    return {
        "format": CERTIFICATE_FORMAT,
        "target": _target_payload(target),
        "destination": _axis_payload(destination),
        "converted": _target_payload(converted),
    }


def _decode_certificate(packet: bytes, limits: Limits) -> tuple[dict[str, Any], TemporalTarget, TimeAxis, TemporalTarget]:
    document = ingress(packet, limits)
    require(type(document) is dict and set(document) == {
        "format", "target", "destination", "converted",
    } and document["format"] == CERTIFICATE_FORMAT, "TEMPORAL_REPLAY_FIELDS")
    target = temporal_target(document["target"])
    destination = time_axis(document["destination"])
    claimed = temporal_target(document["converted"])
    expected = convert_temporal_target(target, destination)
    require(claimed == expected, "TEMPORAL_CONVERSION_REPLAY")
    return document, target, destination, claimed


def _lean_string(value: str) -> str:
    # Strict ingress limits semantic strings to printable ASCII. JSON escaping is
    # also valid Lean string escaping, so producer text cannot inject proof syntax.
    return json.dumps(value, ensure_ascii=True)


def _lean_rational(value: Any) -> str:
    from ..numerics.rational import rational
    number = rational(value, 256)
    return f"(({number.numerator} : ℚ) / {number.denominator})"


def _lean_kind(value: str) -> str:
    return {
        "physical-time": ".physicalTime",
        "nominal-age": ".nominalAge",
        "depth": ".depth",
        "instantaneous-state": ".instantaneousState",
        "averaged-state": ".averagedState",
    }[value]


def _lean_axis(axis: dict[str, Any]) -> str:
    unit = {"year": ".year", "kiloyear": ".kiloyear"}[axis["unit"]]
    direction = {"forward": ".forward", "reverse": ".reverse"}[axis["direction"]]
    return "{" + ", ".join([
        f"conventionId := {_lean_string(axis['convention_id'])}",
        f"unit := {unit}",
        f"direction := {direction}",
        f"epochOffset := {_lean_rational(axis['epoch_offset'])}",
        f"sourceDigest := {_lean_string(axis['source_digest'])}",
    ]) + "}"


def _lean_target(target: dict[str, Any]) -> str:
    axis = "none" if target["axis"] is None else f"some ({_lean_axis(target['axis'])})"
    operator = target["operator"]
    if operator is None:
        rendered_operator = "none"
    else:
        rendered_operator = "some {" + ", ".join([
            f"id := {_lean_string(operator['id'])}",
            f"domain := {_lean_string(operator['domain'])}",
            f"lossContract := {_lean_string(operator['loss_contract'])}",
        ]) + "}"
    dimension = ", ".join(str(entry) for entry in target["dimension"])
    return "\n".join([
        "{",
        f"  identifier := {_lean_string(target['id'])}",
        f"  kind := {_lean_kind(target['kind'])}",
        f"  dimension := [{dimension}]",
        f"  scale := {_lean_rational(target['scale'])}",
        f"  axis := {axis}",
        "  support := {",
        f"    lower := {_lean_rational(target['support']['lower'])}",
        f"    upper := {_lean_rational(target['support']['upper'])}",
        "  }",
        f"  operator := {rendered_operator}",
        "}",
    ])


def _packet_prefix(packet: bytes, limits: Limits) -> str:
    packet_literal = ",".join(str(byte) for byte in packet)
    return f"""import SciCert.General.TemporalTargetSource

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace SciCert.TemporalTargetInput
open SciCert.General.TemporalTargetSource

def packetBytes : List UInt8 := [{packet_literal}]
def wireLimits : SciCert.Wire.Limits :=
  ⟨{min(limits.bytes, _BYTE_LIMIT)}, {limits.depth}, {limits.nodes}, {limits.string_chars}⟩
"""


def render_temporal_target_certificate(packet: bytes, limits: Limits | None = None) -> str:
    """Embed original bytes and a host-expected target for native reconstruction."""
    limits = limits or Limits()
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(limits.bytes, _BYTE_LIMIT), "BYTE_LIMIT")
    _, _, _, converted = _decode_certificate(packet, limits)
    expected = _target_payload(converted)
    return _packet_prefix(packet, limits) + f"""
def expected : Target :=
{_lean_target(expected)}

theorem source_packet :
    (decodeBytes decodeValidPacket packetBytes wireLimits).isSome = true := by
  decide +kernel

theorem native_result : decodeBytes decodeReplay packetBytes wireLimits = some expected := by
  decide +kernel

theorem identity_semantics :
    ∃ packet, decodeBytes decodeValidPacket packetBytes wireLimits = some packet ∧
      packet.ValidConversion := by
  obtain ⟨packet, decoded⟩ := Option.isSome_iff_exists.mp source_packet
  exact ⟨packet, decoded, decodeBytes_valid decoded⟩

def certificate : OriginalCertificate packetBytes wireLimits expected :=
  ⟨expected, native_result, rfl⟩

theorem original_meaning : Meaning packetBytes wireLimits expected :=
  certificate.source_meaning

theorem conclusion : Meaning packetBytes wireLimits expected := certificate.sound

#print axioms source_packet
#print axioms native_result
#print axioms identity_semantics
#print axioms original_meaning
#print axioms conclusion
end SciCert.TemporalTargetInput
"""


def render_temporal_target_rejection_certificate(
        packet: bytes, limits: Limits | None = None) -> str:
    """Prove native rejection without invoking host temporal-target acceptance."""
    limits = limits or Limits()
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(limits.bytes, _BYTE_LIMIT), "BYTE_LIMIT")
    return _packet_prefix(packet, limits) + """
theorem source_rejected : decodeBytes decodeValidPacket packetBytes wireLimits = none := by
  decide +kernel

#print axioms source_rejected
end SciCert.TemporalTargetInput
"""


def replay_temporal_target(
        packet: Any, installation: Any, proof_source: Any = None,
        budget: Budget | None = None) -> dict[str, Any]:
    """Freshly decode and convert one bounded certificate without host fallback."""
    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    budget = budget or Budget()
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(budget.limits.bytes, _BYTE_LIMIT), "BYTE_LIMIT")
    if proof_source is None:
        with tempfile.TemporaryDirectory(prefix="scicert-temporal-target-proof-") as folder:
            return replay_temporal_target(
                packet, installation, Path(folder) / "Certificate.lean", budget)

    # This is only an expected value. `native_result` and `identity_semantics`
    # must independently reconstruct and justify it from packetBytes in Lean.
    _, target, destination, converted = _decode_certificate(packet, budget.limits)
    from .owned_kernel import check_owned_source
    evidence = check_owned_source(
        installation, TEMPORAL_TARGET_MODULES, TEMPORAL_TARGET_METHOD_AUDITS,
        TEMPORAL_TARGET_INPUT_AUDITS, render_temporal_target_certificate(packet, budget.limits),
        proof_source, budget,
        helpers=[Path(__file__), PACKAGE / "core/scientific_types.py"])
    return {
        "format": "scicert-temporal-target-native-replay/0.1",
        **evidence,
        "source_sha256": raw_digest(packet),
        "native_profile": NATIVE_PROFILE,
        "source_identity": target.identity,
        "converted_identity": converted.identity,
        "canonical_support": deepcopy(converted.canonical_support),
        "destination": _axis_payload(destination),
        "native_result": {
            "target": _target_payload(converted),
            "identity": converted.identity,
            "canonical_support": deepcopy(converted.canonical_support),
            "operator_declaration": deepcopy(converted.operator),
        },
        "kernel_json_source_correspondence_established": True,
        "kernel_exact_axis_conversion_replay_established": True,
        "kernel_canonical_support_preservation_established": True,
        "kernel_target_identity_preservation_established": True,
        "kernel_state_kind_preservation_established": True,
        "kernel_averaged_operator_declaration_replay_established": True,
        "primitive_input_capture_in_host_tcb": True,
        "json_parameter_interpretation_in_host_tcb": False,
        "host_fallback_used": False,
        "digest_only_acceptance": False,
        "bounded_native_scope_only": True,
        "conversion_count_limit": 1,
        "supported_axis_units": ["year", "kiloyear"],
        "arbitrary_axis_units_supported": False,
        "sha256_target_identity_recomputed_by_lean": False,
        "structural_target_identity_replayed_by_lean": True,
        "averaging_integrals_computed": False,
        "physical_calibration_established": False,
        "empirical_validity_established": False,
        "physical_qualification_established": False,
        "physical_qualification": "NOT_ESTABLISHED",
        "production_admitted": False,
    }
