"""Original-byte native replay for bounded basic quantitative validation.

The owned Lean decoder, exact rational arithmetic and decision procedure are the
acceptance path. Python performs only a preliminary contract check and supplies
an expected result that Lean must independently reconstruct from the same bytes.
No host-success fallback, measurement authentication, or physical qualification
is provided by this replay.
"""
from __future__ import annotations

from fractions import Fraction
from importlib.resources import files
import json
from pathlib import Path
import tempfile
from typing import Any

from .budget import Budget, Limits
from .codec import ingress, raw_digest
from .errors import require
from .lean_bridge import LeanInstallation
from ..evidence.quantitative_validation import covariance_ldlt, evaluate_validation
from ..numerics.rational import format_q, rational


PACKAGE = Path(str(files("scicert"))).resolve()
NATIVE_PROFILE = "basic-two-measurement-small-covariance/v1"
MULTICHANNEL_PROFILE = "basic-two-measurement-rational-covariance/v2"
COVARIANCE_DIMENSION_LIMIT = 16
_BYTE_LIMIT = 8192
_WIRE_MODULES = ["SciCert.Wire." + name for name in [
    "StrictJson", "FormalGrammar", "GrammarLemmas", "ParserSoundness",
    "RecursiveSoundness", "ResourceSoundness", "RationalText", "Fields",
]]
QUANTITATIVE_VALIDATION_MODULES = _WIRE_MODULES + [
    "SciCert.Validation.QuantitativeValidationSource",
]
QUANTITATIVE_VALIDATION_METHOD_AUDITS = [
    "SciCert.Wire.Fields.decodeBytes_sound",
    "SciCert.Validation.QuantitativeValidationSource.rational_has_text_meaning",
    "SciCert.Validation.QuantitativeValidationSource.decodeBytes_sound",
    "SciCert.Validation.QuantitativeValidationSource.decodeReplay_sound",
    "SciCert.Validation.QuantitativeValidationSource.OriginalCertificate.source_meaning",
    "SciCert.Validation.QuantitativeValidationSource.OriginalCertificate.sound",
    "SciCert.Validation.QuantitativeValidationSource.covariance_nonnegative",
    "SciCert.Validation.QuantitativeValidationSource.covariance_positive",
    "SciCert.Validation.QuantitativeValidationSource.covariance_null_direction",
    "SciCert.Validation.QuantitativeValidationSource.originalCovariances_sound",
]
QUANTITATIVE_VALIDATION_INPUT_AUDITS = [
    "SciCert.QuantitativeValidationInput." + name for name in [
        "source_packet", "native_result", "original_meaning", "conclusion", "original_covariance_meaning",
    ]
]


def _packet_prefix(packet: bytes, limits: Limits) -> str:
    packet_literal = ",".join(str(byte) for byte in packet)
    return f"""import SciCert.Validation.QuantitativeValidationSource

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

namespace SciCert.QuantitativeValidationInput
open SciCert.Validation.QuantitativeValidationSource
open scoped BigOperators

def packetBytes : List UInt8 := [{packet_literal}]
def wireLimits : SciCert.Wire.Limits :=
  ⟨{min(limits.bytes, _BYTE_LIMIT)}, {limits.depth}, {limits.nodes}, {limits.string_chars}⟩
"""


def _lean_string(value: str) -> str:
    # Core ingress restricts semantic strings to printable ASCII. JSON's quote
    # and backslash escapes are also Lean string escapes; no raw producer text is
    # interpolated into proof syntax.
    return json.dumps(value, ensure_ascii=True)


def _lean_rational(value: Any) -> str:
    number = rational(value, 256)
    return f"(({number.numerator} : ℚ) / {number.denominator})"


def _lean_bool(value: bool) -> str:
    return "true" if value else "false"


def native_validation_profile(document: Any) -> str:
    """Select the native scope for an already validated basic packet."""
    measurements = document["measurements"]
    require([row["partition"] for row in measurements] == ["calibration", "validation"], "NATIVE_PROFILE_UNSUPPORTED")
    dimension = max(len(row["covariance"]) for row in measurements)
    require(dimension <= COVARIANCE_DIMENSION_LIMIT, "NATIVE_PROFILE_UNSUPPORTED",
            "Covariance exceeds the native dimension limit")
    return NATIVE_PROFILE if dimension <= 2 else MULTICHANNEL_PROFILE


def _covariance_proof(stem: str, original: list, limits: Limits) -> str:
    """Generate exact factor and nullspace witnesses for kernel checking."""
    entries = [[rational(value, min(256, limits.input_integer_bits)) for value in row] for row in original]
    lower, pivots = covariance_ldlt(original)
    singular = 0 in pivots
    classification = ".positiveSemidefiniteSingular" if singular else ".positiveDefinite"

    def scalar(value):
        require(max(value.numerator.bit_length(), value.denominator.bit_length()) <= limits.arithmetic_bits,
                "ARITHMETIC_LIMIT")
        numerator, denominator = format_q(value).split("/")
        return f"(({numerator} : ℚ) / {denominator})"

    def vector(values):
        return "[" + ", ".join(scalar(value) for value in values) + "]"

    def matrix(values):
        return "[" + ", ".join(vector(row) for row in values) + "]"

    dimension = f"Fin {stem}.matrix.length"
    proof = f"""
def {stem} : Covariance := ⟨{matrix(entries)}, {classification}⟩

def {stem}Entry (i j : {dimension}) : ℚ := matrixEntry {stem}.matrix i.val j.val

def {stem}Lower (i j : {dimension}) : ℚ := matrixEntry {matrix(lower)} i.val j.val

def {stem}Diagonal (i : {dimension}) : ℚ :=
  ({vector(pivots)}[i.val]?).getD 0

theorem {stem}Factor : ∀ i j : {dimension},
    {stem}Entry i j = factorEntry {stem}Lower {stem}Diagonal i j := by decide +kernel
"""
    if singular:
        index = pivots.index(0)
        direction = [Fraction(0) for _ in pivots]
        # Solve Lᵀ x = e_index; the indexed pivot is exactly zero.
        for row in reversed(range(len(pivots))):
            direction[row] = Fraction(row == index) - sum(
                lower[column][row] * direction[column] for column in range(row + 1, len(pivots))
            )
        proof += f"""
def {stem}Direction (i : {dimension}) : ℚ := ({vector(direction)}[i.val]?).getD 0

theorem {stem}Sound : {stem}.MathMeaning := by
  refine ⟨covariance_nonnegative {stem}Factor (by decide +kernel), ?_⟩
  exact covariance_null_direction (direction := {stem}Direction)
    ⟨⟨{index}, by decide +kernel⟩, by decide +kernel⟩ (by decide +kernel)
"""
    else:
        proof += f"""
theorem {stem}Sound : {stem}.MathMeaning := by
  exact ⟨covariance_nonnegative {stem}Factor (by decide +kernel),
    covariance_positive {stem}Factor (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
"""
    return proof


def _expected_result(document: Any, host: Any) -> str:
    status = {
        "LOCAL_DECISION_VERIFIED": ".localDecisionVerified",
        "REJECTED": ".rejected",
        "OPEN": ".openOutcome",
    }[host["status"]]
    definiteness = {
        entry["measurement_id"]: {
            "positive-definite": ".positiveDefinite",
            "positive-semidefinite-singular": ".positiveSemidefiniteSingular",
        }[entry["definiteness"]]
        for entry in host["covariance_checks"]
    }
    measurements = []
    for measurement in document["measurements"]:
        origin = ".real" if measurement["origin"] == "real" else ".synthetic"
        partition = {
            "calibration": ".calibration", "validation": ".validation",
            # Outside the native profile; rendering this value is rejected before
            # it can become a producer-controlled Lean constructor.
        }[measurement["partition"]]
        measurements.append(
            "    ⟨" + ", ".join([
                _lean_string(measurement["id"]),
                _lean_string(measurement["source_digest"]), origin, partition,
                definiteness[measurement["id"]],
            ]) + "⟩"
        )
    rendered_measurements = ",\n".join(measurements)
    return f"""  ⟨{status}, {_lean_string(document['protocol']['version'])},
    {_lean_string(document['protocol']['intended_use'])},
    [
{rendered_measurements}
    ], {host['held_out_measurement_count']},
    {_lean_bool(host['synthetic_evidence_only'])},
    {_lean_bool(host['extrapolation_warrant_required'])},
    {_lean_rational(document['discrepancy']['bound'])},
    {_lean_rational(document['discrepancy']['threshold'])}⟩"""


def render_quantitative_validation_certificate(
        packet: bytes, limits: Limits | None = None) -> str:
    """Embed original bytes and a host-expected result for native reconstruction."""
    limits = limits or Limits()
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(limits.bytes, _BYTE_LIMIT), "BYTE_LIMIT")
    document = ingress(packet, limits)
    host = evaluate_validation(document)
    native_validation_profile(document)
    return _render_certificate(packet, document, host, limits)


def _render_certificate(packet: bytes, document: Any, host: Any, limits: Limits) -> str:
    calibration, validation = document["measurements"]
    covariance_proofs = (
        _covariance_proof("calibrationCovariance", calibration["covariance"], limits) +
        _covariance_proof("validationCovariance", validation["covariance"], limits)
    )
    return _packet_prefix(packet, limits) + f"""
{covariance_proofs}
def expected : ReplayResult :=
{_expected_result(document, host)}

theorem source_packet :
    (decodeBytes decodeValidPacket packetBytes wireLimits).isSome = true := by
  decide +kernel

theorem native_result : decodeBytes decodeReplay packetBytes wireLimits = some expected := by
  decide +kernel

def certificate : OriginalCertificate packetBytes wireLimits expected :=
  ⟨expected, native_result, rfl⟩

theorem original_meaning : Meaning packetBytes wireLimits expected :=
  certificate.source_meaning

theorem conclusion : Meaning packetBytes wireLimits expected := certificate.sound

theorem original_covariance_meaning :
    OriginalCovarianceMeaning packetBytes wireLimits calibrationCovariance validationCovariance :=
  originalCovariances_sound (by decide +kernel) calibrationCovarianceSound validationCovarianceSound

#print axioms source_packet
#print axioms native_result
#print axioms original_meaning
#print axioms conclusion
#print axioms original_covariance_meaning
end SciCert.QuantitativeValidationInput
"""


def render_quantitative_validation_rejection_certificate(
        packet: bytes, limits: Limits | None = None) -> str:
    """Prove native semantic rejection of an invalid bounded-profile packet."""
    limits = limits or Limits()
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(limits.bytes, _BYTE_LIMIT), "BYTE_LIMIT")
    return _packet_prefix(packet, limits) + """
theorem source_rejected : decodeBytes decodeValidPacket packetBytes wireLimits = none := by
  decide +kernel

#print axioms source_rejected
end SciCert.QuantitativeValidationInput
"""


def replay_quantitative_validation(
        packet: Any, installation: Any, proof_source: Any = None,
        budget: Budget | None = None) -> dict[str, Any]:
    """Freshly decode and recompute one bounded certificate without fallback."""
    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    budget = budget or Budget()
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(budget.limits.bytes, _BYTE_LIMIT), "BYTE_LIMIT")
    if proof_source is None:
        with tempfile.TemporaryDirectory(prefix="scicert-quantitative-validation-proof-") as folder:
            return replay_quantitative_validation(
                packet, installation, Path(folder) / "Certificate.lean", budget)

    # This host result is only an expected value. `native_result` must recompute
    # it from packetBytes or the owned Lean compilation fails closed.
    document = ingress(packet, budget.limits)
    host = evaluate_validation(document)
    profile = native_validation_profile(document)
    from .owned_kernel import check_owned_source
    evidence = check_owned_source(
        installation, QUANTITATIVE_VALIDATION_MODULES,
        QUANTITATIVE_VALIDATION_METHOD_AUDITS, QUANTITATIVE_VALIDATION_INPUT_AUDITS,
        _render_certificate(packet, document, host, budget.limits),
        proof_source, budget,
        helpers=[Path(__file__), PACKAGE / "evidence/quantitative_validation.py"])
    native_measurements = [{
        "measurement_id": measurement["id"],
        "source_digest": measurement["source_digest"],
        "origin": measurement["origin"],
        "partition": measurement["partition"],
        "definiteness": next(
            check["definiteness"] for check in host["covariance_checks"]
            if check["measurement_id"] == measurement["id"]),
    } for measurement in document["measurements"]]
    return {
        "format": "scicert-quantitative-validation-kernel-replay/0.1",
        **evidence,
        "source_sha256": raw_digest(packet),
        "native_profile": profile,
        "status": host["status"],
        "empirical_decision": host["empirical_decision"],
        "mathematical_result": "measurement-and-discrepancy-contract-only",
        "physical_qualification": "NOT_ESTABLISHED",
        "synthetic_evidence_only": host["synthetic_evidence_only"],
        "held_out_measurement_count": host["held_out_measurement_count"],
        "covariance_checks": host["covariance_checks"],
        "extrapolation_warrant_required": host["extrapolation_warrant_required"],
        "native_result": {
            "status": host["status"],
            "protocol_version": document["protocol"]["version"],
            "intended_use": document["protocol"]["intended_use"],
            "measurements": native_measurements,
            "held_out_measurement_count": host["held_out_measurement_count"],
            "synthetic_evidence_only": host["synthetic_evidence_only"],
            "extrapolation_warrant_required": host["extrapolation_warrant_required"],
            "discrepancy_bound": document["discrepancy"]["bound"],
            "discrepancy_threshold": document["discrepancy"]["threshold"],
        },
        "kernel_json_source_correspondence_established": True,
        "kernel_covariance_definiteness_replay_established": True,
        "kernel_covariance_quadratic_form_established": True,
        "kernel_held_out_calibration_separation_replay_established": True,
        "kernel_discrepancy_threshold_decision_replay_established": True,
        "primitive_input_capture_in_host_tcb": True,
        "json_parameter_interpretation_in_host_tcb": False,
        "host_fallback_used": False,
        "bounded_native_scope_only": True,
        "measurement_count_limit": 2,
        "covariance_dimension_limit": 2 if profile == NATIVE_PROFILE else COVARIANCE_DIMENSION_LIMIT,
        "arbitrary_measurement_count_supported": False,
        "higher_dimensional_covariance_supported": profile == MULTICHANNEL_PROFILE,
        "measurement_source_payloads_authenticated": False,
        "real_identified_measurements_established": False,
        "independently_reviewed_intended_use_established": False,
        "empirical_adequacy_established": False,
        "physical_qualification_established": False,
        "production_admitted": False,
    }
