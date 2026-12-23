"""Owned original-byte replay for bounded affine multirate fixtures.

The native profile covers the retained one-stage packet and its variable-ratio
two-stage extension. It reuses the strict wire decoder, rational Grönwall
infrastructure and owned-kernel process boundary; arbitrary host-valid
multirate packets remain outside native scope.
"""
from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import tempfile
from typing import Any

from .budget import Budget, Limits
from .codec import ingress, raw_digest
from .errors import require
from .lean_bridge import LeanInstallation
from ..numerics.dynamics_certificates import _exp_upper
from ..numerics.multirate_coupling import verify_forced_multirate_history, verify_multirate_coupling
from ..numerics.rational import format_q, rational


WIRE_MODULES = ["SciCert.Wire." + name for name in [
    "StrictJson", "FormalGrammar", "GrammarLemmas", "ParserSoundness",
    "RecursiveSoundness", "ResourceSoundness", "RationalText", "Fields",
]]
MODULES = [
    "SciCert.Nonlinear.RationalGronwall",
    "SciCert.Nonlinear.AffineMultirate",
] + WIRE_MODULES + ["SciCert.Dynamics.AffineMultirateSource"]
TWO_STEP_MODULES = MODULES + ["SciCert.Dynamics.AffineMultirateTwoStepSource"]

_NONLINEAR_AUDITS = [
    "multirate_stage_residuals_eq_zero_iff", "multirate_candidate_residuals",
    "multirate_changed_fast_micro_rejected", "multirate_changed_slow_macro_rejected",
    "fast_stage_defect_le", "slow_stage_defect_le",
    "affine_multirate_exp_le_growth", "affine_multirate_second_exp_le_growth",
    "affine_multirate_growth_le_hundred", "affine_multirate_two_step_growth_le_hundred",
    "affine_multirate_trajectory_error_le_hundred",
    "affine_multirate_two_step_trajectory_error_le_hundred",
    "affine_multirate_two_step_growth_cast", "affine_multirate_trajectory_error_cast",
    "affine_multirate_two_step_trajectory_error_cast",
]
METHOD_AUDITS = ["SciCert.Nonlinear." + name for name in _NONLINEAR_AUDITS] + [
    "SciCert.Wire.Fields.decodeBytes_sound",
] + ["SciCert.Dynamics.AffineMultirateSource." + name for name in [
    "decodeBytes_sound", "OriginalCertificate.source_meaning", "valid_correct",
    "meaning_correct", "OriginalCertificate.sound",
]]
TWO_STEP_METHOD_AUDITS = METHOD_AUDITS + [
    "SciCert.Nonlinear.multirate_second_candidate_residuals",
] + ["SciCert.Dynamics.AffineMultirateTwoStepSource." + name for name in [
    "decodeBytes_sound", "second_valid_correct", "valid_correct",
    "OriginalCertificate.source_meaning", "meaning_correct", "OriginalCertificate.sound",
]]
INPUT_AUDITS = ["SciCert.AffineMultirateInput." + name for name in [
    "native_valid", "source_packet", "native_growth_value", "native_error_value",
    "original_meaning", "conclusion",
]]
TWO_STEP_INPUT_AUDITS = INPUT_AUDITS + [
    "SciCert.AffineMultirateInput.native_second_growth_value",
    "SciCert.AffineMultirateInput.native_two_step_growth_value",
]

NATIVE_PROFILE = "bounded-canonical-affine-multirate-stage-defect-gronwall/v1"
TWO_STEP_NATIVE_PROFILE = "bounded-canonical-affine-multirate-variable-ratio-two-stage/v2"
NATIVE_PROFILES = frozenset({NATIVE_PROFILE, TWO_STEP_NATIVE_PROFILE})
KERNEL_SCOPE = "original-byte-one-stage-affine-multirate-equations-defects-and-gronwall-only"
TWO_STEP_KERNEL_SCOPE = "original-byte-variable-ratio-two-stage-affine-multirate-equations-defects-and-gronwall-only"

GROWTH = _exp_upper(Fraction(9, 8), 64)
SECOND_GROWTH = _exp_upper(Fraction(9, 16), 64)
GROWTH_TWO = GROWTH * SECOND_GROWTH
ERROR = 5 * (GROWTH - 1) / Fraction(9, 4)
ERROR_TWO = ERROR * SECOND_GROWTH + 5 * (SECOND_GROWTH - 1) / Fraction(9, 4)

MODEL_DIGEST = "sha256:27b5a8ed9d98941192bdd41b167b258a9d09cadfc25a0ec71473927bedf0b49d"
FIRST_STAGE_DIGEST = "sha256:a9b4f45e237d9d7b59a81c334964732828298c5af090163cfb340abee27fbdc0"
FIRST_STATE_DIGEST = "sha256:14745fc0b4a11afb00443098218a8b9680b1220f6d4922ba0ae1d86f1f6f4add"
SECOND_STAGE_DIGEST = "sha256:476e3c6c9d71df88d6622ece0987f45dd75f9df9c415a97d4dbbf8dbab5df465"
SECOND_STATE_DIGEST = "sha256:12239e541c30cfe7b4c989dff491dd7fff249fcf2efcc988c318912ee46d4151"


def _q(value: Any) -> str:
    return format_q(rational(value) if not isinstance(value, Fraction) else value)


def host_claim(document: dict[str, Any], outcome: dict[str, Any]) -> dict[str, Any]:
    """Serialize every native-bound source declaration and realized host result."""
    stages = outcome["stage_bounds"]
    return {
        "source_format": document["format"],
        "scheme": document["scheme"],
        "model_digest": document["model_digest"],
        "models": document["models"],
        "domain": document["domain"],
        "initial_time": _q(document["initial_time"]),
        "initial_slow": _q(document["initial_slow"]),
        "initial_fast": _q(document["initial_fast"]),
        "initial_error": _q(document["initial_error"]),
        "stage_digests": [stage["stage_digest"] for stage in document["stages"]],
        "state_digests": [stage["state_digest"] for stage in document["stages"]],
        "stage_count": len(stages),
        "micro_steps": [stage["micro_steps"] for stage in document["stages"]],
        "fast_states": [[_q(state) for state in stage["fast_states"]]
                        for stage in document["stages"]],
        "slow_states": [_q(stage["slow_state"]) for stage in document["stages"]],
        "fast_micro_equation_residuals": [
            [_q(value) for value in stage["fast_micro_equation_residuals"]]
            for stage in stages],
        "slow_macro_equation_residuals": [
            _q(stage["slow_macro_equation_residual"]) for stage in stages],
        "declared_defect_bounds": [_q(stage["defect_bound"])
                                   for stage in document["stages"]],
        "declared_roundoff_bounds": [_q(stage["roundoff_bound"])
                                     for stage in document["stages"]],
        "micro_defect_bounds": [
            [[_q(entry["fast"]["bound"]), _q(entry["slow"]["bound"])]
             for entry in stage["micro_defects"]] for stage in stages],
        "actual_defect_bounds": [_q(stage["actual_defect"]) for stage in stages],
        "gronwall_amplifications": [_q(stage["gronwall_amplification"])
                                    for stage in stages],
        "accumulated_errors": [_q(stage["accumulated_error"]) for stage in stages],
        "domain_lipschitz": _q(outcome["domain_lipschitz"]),
        "growth_enclosure": _q(outcome["growth_enclosure"]),
        "trajectory_error": _q(outcome["trajectory_error"]),
        "final_time": _q(outcome["final_time"]),
        "gronwall": document["gronwall"],
        "events": document["events"],
        "status": outcome["status"],
        "unresolved": outcome["unresolved"],
    }


def _native_claim(stage_count: int) -> dict[str, Any]:
    two = stage_count == 2
    return {
        "source_format": "scicert-multirate-coupling/0.1",
        "scheme": "frozen-slow-fast-micro-slow-macro/v1",
        "model_digest": MODEL_DIGEST,
        "models": {
            "slow": {"self_rate": "-1/1", "other_rate": "1/2", "offset": "1/1"},
            "fast": {"self_rate": "-2/1", "other_rate": "-1/4", "offset": "1/2"},
        },
        "domain": {
            "slow": {"lower": "-2/1", "upper": "2/1"},
            "fast": {"lower": "-2/1", "upper": "2/1"},
        },
        "initial_time": "0/1", "initial_slow": "0/1", "initial_fast": "0/1",
        "initial_error": "0/1",
        "stage_digests": [FIRST_STAGE_DIGEST] + ([SECOND_STAGE_DIGEST] if two else []),
        "state_digests": [FIRST_STATE_DIGEST] + ([SECOND_STATE_DIGEST] if two else []),
        "stage_count": stage_count,
        "micro_steps": [2, 1] if two else [2],
        "fast_states": [["0/1", "1/8", "3/16"]] + (
            [["3/16", "189/1024"]] if two else []),
        "slow_states": ["35/64"] + (["5597/8192"] if two else []),
        "fast_micro_equation_residuals": [["0/1", "0/1"]] + (
            [["0/1"]] if two else []),
        "slow_macro_equation_residuals": ["0/1"] * stage_count,
        "declared_defect_bounds": ["5/1"] * stage_count,
        "declared_roundoff_bounds": ["0/1"] * stage_count,
        "micro_defect_bounds": [
            [["163/512", "39/128"], ["67/256", "35/64"]],
        ] + ([[["925/32768", "1117/8192"]]] if two else []),
        "actual_defect_bounds": ["35/64"] + (["1117/8192"] if two else []),
        "gronwall_amplifications": [_q(GROWTH)] + ([_q(SECOND_GROWTH)] if two else []),
        "accumulated_errors": [_q(ERROR)] + ([_q(ERROR_TWO)] if two else []),
        "domain_lipschitz": "9/4",
        "growth_enclosure": _q(GROWTH_TWO if two else GROWTH),
        "trajectory_error": _q(ERROR_TWO if two else ERROR),
        "final_time": "3/4" if two else "1/2",
        "gronwall": {
            "series_degree": 64, "growth_bound": "100/1", "accuracy_bound": "100/1",
        },
        "events": [],
        "status": "BOUND_VERIFIED",
        "unresolved": [],
    }


def render_source_certificate(packet: bytes, limits: Limits, stage_count: int = 1) -> str:
    """Embed primitive source bytes in a verifier-owned per-input Lean proof."""
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(limits.bytes, 16384), "BYTE_LIMIT")
    require(stage_count in {1, 2}, "UNSUPPORTED_MULTIRATE_NATIVE_PROFILE")
    packet_literal = ",".join(str(byte) for byte in packet)
    wire_limits = (
        f"⟨{min(limits.bytes, 16384)}, {limits.depth}, {limits.nodes}, {limits.string_chars}⟩"
    )
    if stage_count == 1:
        declarations = f"""open SciCert.Dynamics.AffineMultirateSource

def requested : Claim :=
  ⟨1 / 8, 3 / 16, 35 / 64, 163 / 512, 67 / 256, 39 / 128, 35 / 64, 35 / 64,
    9 / 4, affineMultirateGrowth, affineMultirateTrajectoryError⟩"""
        numeric = f"""theorem native_growth_value : affineMultirateGrowth = {_q(GROWTH)} := by
  decide +kernel"""
    else:
        declarations = f"""open SciCert.Dynamics.AffineMultirateTwoStepSource

def first : SciCert.Dynamics.AffineMultirateSource.Claim :=
  ⟨1 / 8, 3 / 16, 35 / 64, 163 / 512, 67 / 256, 39 / 128, 35 / 64, 35 / 64,
    9 / 4, affineMultirateGrowth, affineMultirateTrajectoryError⟩
def second : SecondClaim :=
  ⟨189 / 1024, 5597 / 8192, 925 / 32768, 1117 / 8192, 1117 / 8192,
    affineMultirateSecondGrowth, affineMultirateTwoStepGrowth,
    affineMultirateTwoStepTrajectoryError⟩
def requested : Claim := ⟨first, second⟩"""
        numeric = f"""theorem native_growth_value : affineMultirateGrowth = {_q(GROWTH)} := by
  decide +kernel

theorem native_second_growth_value : affineMultirateSecondGrowth = {_q(SECOND_GROWTH)} := by
  decide +kernel

theorem native_two_step_growth_value : affineMultirateTwoStepGrowth = {_q(GROWTH_TWO)} := by
  decide +kernel"""
    return f"""import {"SciCert.Dynamics.AffineMultirateTwoStepSource" if stage_count == 2 else "SciCert.Dynamics.AffineMultirateSource"}

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace SciCert.AffineMultirateInput
open SciCert.Nonlinear
{declarations}

def packetBytes : List UInt8 := [{packet_literal}]
def wireLimits : SciCert.Wire.Limits := {wire_limits}

theorem native_valid : Valid requested := by
  decide +kernel

theorem source_packet : decodeBytes decodePacket packetBytes wireLimits = some requested := by
  decide +kernel

{numeric}

theorem native_error_value : {"affineMultirateTwoStepTrajectoryError" if stage_count == 2 else "affineMultirateTrajectoryError"} = {_q(ERROR_TWO if stage_count == 2 else ERROR)} := by
  decide +kernel

def certificate : OriginalCertificate packetBytes wireLimits requested :=
  ⟨requested, source_packet, rfl, native_valid⟩

theorem original_meaning : Meaning packetBytes wireLimits requested :=
  certificate.source_meaning

theorem conclusion : requested.correct := certificate.sound.2

#print axioms native_valid
#print axioms source_packet
#print axioms native_growth_value
#print axioms native_error_value
{"#print axioms native_second_growth_value\n#print axioms native_two_step_growth_value" if stage_count == 2 else ""}
#print axioms original_meaning
#print axioms conclusion
end SciCert.AffineMultirateInput
"""


def replay(packet: bytes, installation: Any, proof_source: Any = None,
           budget: Budget | None = None) -> dict[str, Any]:
    """Freshly replay a bounded packet; native rejection never falls back to host."""
    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    budget = budget or Budget()
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(budget.limits.bytes, 16384), "BYTE_LIMIT")
    if proof_source is None:
        with tempfile.TemporaryDirectory(prefix="scicert-multirate-proof-") as folder:
            return replay(packet, installation, Path(folder) / "Certificate.lean", budget)

    document = ingress(packet, budget.limits)
    outcome = verify_multirate_coupling(document)
    require(outcome["scheme"] ==
            "two-component-affine-frozen-slow-fast-micro-slow-macro/v1",
            "UNSUPPORTED_MULTIRATE_NATIVE_PROFILE")
    stage_count = len(outcome["stage_bounds"])
    require(stage_count in {1, 2}, "UNSUPPORTED_MULTIRATE_NATIVE_PROFILE")
    from .owned_kernel import check_owned_source
    evidence = check_owned_source(
        installation, TWO_STEP_MODULES if stage_count == 2 else MODULES,
        TWO_STEP_METHOD_AUDITS if stage_count == 2 else METHOD_AUDITS,
        TWO_STEP_INPUT_AUDITS if stage_count == 2 else INPUT_AUDITS,
        render_source_certificate(packet, budget.limits, stage_count), proof_source, budget,
        helpers=[Path(__file__), Path(verify_multirate_coupling.__code__.co_filename).resolve()])

    claim = _native_claim(stage_count)
    require(claim == host_claim(document, outcome), "KERNEL_NUMERIC_BINDING")
    return {
        "format": "scicert-multirate-kernel-replay/0.1",
        **evidence,
        "claim": claim,
        "source_sha256": raw_digest(packet),
        "native_profile": TWO_STEP_NATIVE_PROFILE if stage_count == 2 else NATIVE_PROFILE,
        "kernel_scope": TWO_STEP_KERNEL_SCOPE if stage_count == 2 else KERNEL_SCOPE,
        "stage_count": stage_count,
        "micro_steps": claim["micro_steps"],
        "growth_enclosure": claim["growth_enclosure"],
        "trajectory_error": claim["trajectory_error"],
        "kernel_json_source_correspondence_established": True,
        "primitive_input_capture_in_host_tcb": True,
        "host_raw_sha256_binding_in_tcb": True,
        "json_parameter_interpretation_in_host_tcb": False,
        "host_bridge": "Host captures original packet bytes and supplies an owned byte-literal template. Lean independently checks strict JSON, every bounded source field, exact source/stage/state identity literals, realized variable-ratio Euler equations, all affine microstage defect bounds, declared defect and roundoff values, analytic exponential enclosures and exact accumulated Grönwall recurrences. Raw SHA-256 remains host-bound.",
        "bounded_canonical_native_scope_only": True,
        "arbitrary_affine_multirate_inputs_supported": False,
        "arbitrary_dynamics_supported": False,
        "native_original_byte_multirate_replay_established": True,
        "native_stage_equations_replay_established": True,
        "native_continuous_defect_replay_established": True,
        "native_declared_defect_roundoff_replay_established": True,
        "native_gronwall_replay_established": True,
        "native_bounded_trajectory_replay_established": True,
        "native_variable_ratio_two_stage_replay_established": stage_count == 2,
        "stiff_convergence_established": False,
        "empirical_validation_established": False,
        "physical_qualification_established": False,
        "production_admitted": False,
        "qualification_status": "NOT_QUALIFIED",
    }


# Compact forced-history replay: one existing affine certificate plus a small
# outer decoder and exact forcing/output semantics, not a generated stage tower.
FORCED_MODULES = MODULES + [
    "SciCert.Dynamics.AffineMultirateTwoStepSource",
    "SciCert.Dynamics.ForcedMultirate",
    "SciCert.Dynamics.ForcedMultirateSource",
]
FORCED_METHOD_AUDITS = METHOD_AUDITS + [
    "SciCert.Dynamics.ForcedMultirate." + name for name in [
        "valid_correct", "changed_forcing_recurrence_rejected",
        "changed_total_recurrence_rejected", "changed_output_rejected",
        "changed_tolerance_rejected",
    ]
] + [
    "SciCert.Dynamics.ForcedMultirateSource." + name for name in [
        "decodeBytes_sound", "OriginalCertificate.source_meaning",
        "meaning_correct", "OriginalCertificate.sound",
    ]
]
FORCED_INPUT_AUDITS = ["SciCert.ForcedMultirateInput." + name for name in [
    "native_valid", "source_packet", "native_forcing_error_value",
    "native_total_error_value", "native_max_output_radius_value",
    "original_meaning", "conclusion",
]]
FORCED_TWO_STEP_MODULES = FORCED_MODULES + [
    "SciCert.Dynamics.ForcedMultirateTwoStepSource",
]
FORCED_TWO_STEP_METHOD_AUDITS = TWO_STEP_METHOD_AUDITS + [
    "SciCert.Dynamics.ForcedMultirate." + name for name in [
        "valid_correct", "changed_forcing_recurrence_rejected",
        "changed_total_recurrence_rejected", "changed_output_rejected",
        "changed_tolerance_rejected", "two_step_valid_correct",
        "changed_second_forcing_recurrence_rejected",
        "changed_two_step_total_recurrence_rejected",
        "changed_two_step_output_rejected", "changed_two_step_tolerance_rejected",
    ]
] + [
    "SciCert.Dynamics.ForcedMultirateSource." + name for name in [
        "decodeBytes_sound", "OriginalCertificate.source_meaning",
        "meaning_correct", "OriginalCertificate.sound",
    ]
] + [
    "SciCert.Dynamics.ForcedMultirateTwoStepSource." + name for name in [
        "decodeBytes_sound", "OriginalCertificate.source_meaning",
        "meaning_correct", "OriginalCertificate.sound",
    ]
]
FORCED_TWO_STEP_INPUT_AUDITS = ["SciCert.ForcedMultirateInput." + name for name in [
    "native_valid", "source_packet", "native_first_forcing_error_value",
    "native_forcing_error_value", "native_total_error_value",
    "native_max_output_radius_value", "original_meaning", "conclusion",
]]
FORCED_NATIVE_PROFILE = "bounded-canonical-forced-affine-multirate-one-stage-history/v1"
FORCED_TWO_STEP_NATIVE_PROFILE = "bounded-canonical-forced-affine-multirate-variable-ratio-two-stage-history/v2"
FORCED_NATIVE_PROFILES = frozenset({FORCED_NATIVE_PROFILE, FORCED_TWO_STEP_NATIVE_PROFILE})
FORCED_KERNEL_SCOPE = "original-byte-one-stage-forced-history-recurrence-and-affine-outputs-only"
FORCED_TWO_STEP_KERNEL_SCOPE = "original-byte-variable-ratio-two-stage-forced-history-recurrences-and-affine-outputs-only"
FORCED_HISTORY_DIGEST = "sha256:6ea50d545fcd5d9a2720d436934b6bbd8aa283f93ee2f0faf6c201eac1c887c6"
FORCED_SOURCE_DIGEST = "sha256:e0efdc9d3e1d468cc563e626455f1cb77e378e35b0803037cac8044fa57e2a89"
FORCING_SOURCE_DIGEST = "sha256:84cbbc12254a5f4aa860bcc64a199ce86e9af2f32fda461ae8d5ba6b4ff8e9c9"
FORCED_TWO_STEP_HISTORY_DIGEST = "sha256:fa1ed6bcb7cad73fd43bf1467d07d680afedc855c60082c4834eefc1bdc0a959"
FORCED_TWO_STEP_SOURCE_DIGEST = "sha256:6ff47b2a7a223506d5d5f1dcb57483ec4d725c62108f841c1afc830eff5c0e42"
FORCED_TWO_STEP_FORCING_SOURCE_DIGEST = "sha256:96b7fdd4a081ab41260d80a058fb92dc595f56829597730f7333e1cfe0402e39"
FORCING_ERROR = (GROWTH - 1) / Fraction(9, 4) / 1000
FORCED_TOTAL_ERROR = ERROR + FORCING_ERROR
FORCED_MAX_OUTPUT_RADIUS = 3 * FORCED_TOTAL_ERROR / 2
SECOND_FORCING_ERROR = FORCING_ERROR * SECOND_GROWTH + (SECOND_GROWTH - 1) / Fraction(9, 4) / 1000
FORCED_TWO_STEP_TOTAL_ERROR = ERROR_TWO + SECOND_FORCING_ERROR
FORCED_TWO_STEP_MAX_OUTPUT_RADIUS = 3 * FORCED_TWO_STEP_TOTAL_ERROR / 2


def _claim_json(value):
    if isinstance(value, Fraction):
        return _q(value)
    if type(value) is dict:
        return {key: _claim_json(entry) for key, entry in value.items()}
    if type(value) in {list, tuple}:
        return [_claim_json(entry) for entry in value]
    return value


def _forced_output_bounds(stage_count=1):
    two = stage_count == 2
    centers = [
        (Fraction(0), [Fraction(1, 10), Fraction(-1, 5)], Fraction(0)),
        ((Fraction(1, 2) if two else Fraction(1, 4)),
         ([Fraction(237, 320), Fraction(-191, 1280)] if two else
          [Fraction(279, 640), Fraction(-367, 2560)]), FORCED_TOTAL_ERROR),
        ((Fraction(3, 4) if two else Fraction(1, 2)),
         ([Fraction(35861, 40960), Fraction(-30513, 163840)] if two else
          [Fraction(237, 320), Fraction(-191, 1280)]),
         FORCED_TWO_STEP_TOTAL_ERROR if two else FORCED_TOTAL_ERROR),
    ]
    bounds = []
    for time, row, state_error in centers:
        values = []
        for coefficient_sum, center in zip([Fraction(3, 2), Fraction(5, 4)], row):
            radius = coefficient_sum * state_error
            values.append({
                "center": _q(center), "lower": _q(center - radius),
                "upper": _q(center + radius), "radius": _q(radius),
            })
        bounds.append({"time": _q(time), "values": values})
    return bounds


def _native_forced_claim(stage_count=1):
    two = stage_count == 2
    stage_bounds = [{
        "end_time": "1/2", "exchange_lag": "1/2",
        "forcing_lower": "999/1000", "forcing_upper": "1001/1000",
        "forcing_radius": "1/1000", "forcing_error": _q(FORCING_ERROR),
        "numerical_error": _q(ERROR), "total_state_error": _q(FORCED_TOTAL_ERROR),
    }]
    if two:
        stage_bounds.append({
            "end_time": "3/4", "exchange_lag": "1/4",
            "forcing_lower": "999/1000", "forcing_upper": "1001/1000",
            "forcing_radius": "1/1000", "forcing_error": _q(SECOND_FORCING_ERROR),
            "numerical_error": _q(ERROR_TWO),
            "total_state_error": _q(FORCED_TWO_STEP_TOTAL_ERROR),
        })
    return {
        "source_digest": FORCED_TWO_STEP_SOURCE_DIGEST if two else FORCED_SOURCE_DIGEST,
        "history_digest": FORCED_TWO_STEP_HISTORY_DIGEST if two else FORCED_HISTORY_DIGEST,
        "forcing_source_digest": (FORCED_TWO_STEP_FORCING_SOURCE_DIGEST if two else
                                  FORCING_SOURCE_DIGEST),
        "forcing_component": "slow",
        "dynamics": _native_claim(stage_count),
        "forcing_error": _q(SECOND_FORCING_ERROR if two else FORCING_ERROR),
        "total_trajectory_error": _q(FORCED_TWO_STEP_TOTAL_ERROR if two else FORCED_TOTAL_ERROR),
        "stage_bounds": stage_bounds,
        "output_bounds": _forced_output_bounds(stage_count),
        "max_output_radius": _q(FORCED_TWO_STEP_MAX_OUTPUT_RADIUS if two else
                                FORCED_MAX_OUTPUT_RADIUS),
        "output_tolerance": "20/1" if two else "10/1",
        "status": "BOUND_VERIFIED",
        "unresolved": [],
    }


def forced_host_claim(document, outcome):
    """Bind the native result to the complete outer identities and host arithmetic."""
    witness = document["producer_output"]["dynamics_witness"]
    dynamics = verify_multirate_coupling(witness)
    return {
        "source_digest": outcome["source_digest"],
        "history_digest": outcome["history_digest"],
        "forcing_source_digest": outcome["forcing_source_digest"],
        "forcing_component": outcome["forcing_component"],
        "dynamics": host_claim(witness, dynamics),
        "forcing_error": _q(outcome["forcing_error"]),
        "total_trajectory_error": _q(outcome["total_trajectory_error"]),
        "stage_bounds": _claim_json(outcome["stage_bounds"]),
        "output_bounds": _claim_json(outcome["output_bounds"]),
        "max_output_radius": _q(outcome["max_output_radius"]),
        "output_tolerance": _q(outcome["output_tolerance"]),
        "status": outcome["status"],
        "unresolved": outcome["unresolved"],
    }


def render_forced_source_certificate(packet: bytes, limits: Limits,
                                     stage_count: int = 1) -> str:
    """Capture forced original bytes in a compact verifier-owned Lean proof."""
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(limits.bytes, 16384), "BYTE_LIMIT")
    require(stage_count in {1, 2}, "UNSUPPORTED_FORCED_MULTIRATE_NATIVE_PROFILE")
    packet_literal = ",".join(str(byte) for byte in packet)
    wire_limits = (
        f"⟨{min(limits.bytes, 16384)}, {limits.depth}, {limits.nodes}, {limits.string_chars}⟩"
    )
    two = stage_count == 2
    source_namespace = ("SciCert.Dynamics.ForcedMultirateTwoStepSource" if two else
                        "SciCert.Dynamics.ForcedMultirateSource")
    claim_namespace = (source_namespace if two else "SciCert.Dynamics.ForcedMultirate")
    first = """⟨1 / 8, 3 / 16, 35 / 64, 163 / 512, 67 / 256, 39 / 128, 35 / 64, 35 / 64,
    9 / 4, affineMultirateGrowth, affineMultirateTrajectoryError⟩"""
    declarations = f"""def requested : {claim_namespace}.Claim := {claim_namespace}.expectedClaim
  {first}"""
    first_numeric = ""
    first_print = ""
    if two:
        declarations = f"""def first : SciCert.Dynamics.AffineMultirateSource.Claim :=
  {first}
def second : SciCert.Dynamics.AffineMultirateTwoStepSource.SecondClaim :=
  ⟨189 / 1024, 5597 / 8192, 925 / 32768, 1117 / 8192, 1117 / 8192,
    affineMultirateSecondGrowth, affineMultirateTwoStepGrowth,
    affineMultirateTwoStepTrajectoryError⟩
def requested : {source_namespace}.Claim := {source_namespace}.expectedClaim ⟨first, second⟩"""
        first_numeric = f"""theorem native_first_forcing_error_value : forcingError = {_q(FORCING_ERROR)} := by
  decide +kernel

"""
        first_print = "#print axioms native_first_forcing_error_value\n"
    forcing_name = "secondForcingError" if two else "forcingError"
    total_name = "twoStepTotalError" if two else "totalError"
    maximum_name = "twoStepMaxOutputRadius" if two else "maxOutputRadius"
    forcing_value = SECOND_FORCING_ERROR if two else FORCING_ERROR
    total_value = FORCED_TWO_STEP_TOTAL_ERROR if two else FORCED_TOTAL_ERROR
    maximum_value = FORCED_TWO_STEP_MAX_OUTPUT_RADIUS if two else FORCED_MAX_OUTPUT_RADIUS
    valid_name = "TwoStepValid" if two else "Valid"
    return f"""import {source_namespace}

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace SciCert.ForcedMultirateInput
open SciCert.Nonlinear
open SciCert.Dynamics.ForcedMultirate

{declarations}

def packetBytes : List UInt8 := [{packet_literal}]
def wireLimits : SciCert.Wire.Limits := {wire_limits}

theorem native_valid : {valid_name} requested := by
  decide +kernel

theorem source_packet : {source_namespace}.decodeBytes {source_namespace}.decodePacket
    packetBytes wireLimits = some requested := by
  decide +kernel

{first_numeric}theorem native_forcing_error_value : {forcing_name} = {_q(forcing_value)} := by
  decide +kernel

theorem native_total_error_value : {total_name} = {_q(total_value)} := by
  decide +kernel

theorem native_max_output_radius_value : {maximum_name} = {_q(maximum_value)} := by
  decide +kernel

def certificate : {source_namespace}.OriginalCertificate packetBytes wireLimits requested :=
  ⟨requested, source_packet, rfl, native_valid⟩

theorem original_meaning : {source_namespace}.Meaning packetBytes wireLimits requested :=
  certificate.source_meaning

theorem conclusion : requested.correct := certificate.sound.2

#print axioms native_valid
#print axioms source_packet
{first_print}#print axioms native_forcing_error_value
#print axioms native_total_error_value
#print axioms native_max_output_radius_value
#print axioms original_meaning
#print axioms conclusion
end SciCert.ForcedMultirateInput
"""


def replay_forced(packet: bytes, installation: Any, proof_source: Any = None,
                  budget: Budget | None = None) -> dict[str, Any]:
    """Replay the bounded forced packet natively; never accept through host fallback."""
    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    budget = budget or Budget()
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(budget.limits.bytes, 16384), "BYTE_LIMIT")
    if proof_source is None:
        with tempfile.TemporaryDirectory(prefix="scicert-forced-multirate-proof-") as folder:
            return replay_forced(packet, installation, Path(folder) / "Certificate.lean", budget)

    document = ingress(packet, budget.limits)
    outcome = verify_forced_multirate_history(document)
    stage_count = len(document["producer_output"]["dynamics_witness"]["stages"])
    require(stage_count in {1, 2}, "UNSUPPORTED_FORCED_MULTIRATE_NATIVE_PROFILE")
    two = stage_count == 2
    from .owned_kernel import check_owned_source
    evidence = check_owned_source(
        installation,
        FORCED_TWO_STEP_MODULES if two else FORCED_MODULES,
        FORCED_TWO_STEP_METHOD_AUDITS if two else FORCED_METHOD_AUDITS,
        FORCED_TWO_STEP_INPUT_AUDITS if two else FORCED_INPUT_AUDITS,
        render_forced_source_certificate(packet, budget.limits, stage_count),
        proof_source, budget,
        helpers=[Path(__file__), Path(verify_forced_multirate_history.__code__.co_filename).resolve()])

    claim = forced_host_claim(document, outcome)
    require(claim == _native_forced_claim(stage_count), "KERNEL_NUMERIC_BINDING")
    return {
        "format": "scicert-forced-multirate-kernel-replay/0.1",
        **evidence,
        "claim": claim,
        "source_sha256": raw_digest(packet),
        "native_profile": FORCED_TWO_STEP_NATIVE_PROFILE if two else FORCED_NATIVE_PROFILE,
        "kernel_scope": FORCED_TWO_STEP_KERNEL_SCOPE if two else FORCED_KERNEL_SCOPE,
        "stage_count": stage_count,
        "forcing_error": claim["forcing_error"],
        "total_trajectory_error": claim["total_trajectory_error"],
        "max_output_radius": claim["max_output_radius"],
        "output_tolerance": claim["output_tolerance"],
        "kernel_json_source_correspondence_established": True,
        "primitive_input_capture_in_host_tcb": True,
        "host_raw_sha256_binding_in_tcb": True,
        "json_parameter_interpretation_in_host_tcb": False,
        "host_fallback_used": False,
        "host_bridge": "Host captures original forced-history bytes and supplies an owned byte-literal template. Lean independently checks strict JSON, all source/producer/history identity literals, reuses the affine stage certificate, and checks exact forcing transport, all output intervals and the frozen tolerance. Raw SHA-256 remains host-bound.",
        "bounded_canonical_native_scope_only": True,
        "arbitrary_forced_multirate_inputs_supported": False,
        "arbitrary_dynamics_supported": False,
        "native_original_byte_forced_multirate_replay_established": True,
        "native_affine_stage_certificate_reused": True,
        "native_forcing_recurrence_replay_established": True,
        "native_output_interval_replay_established": True,
        "native_output_tolerance_replay_established": True,
        "native_variable_ratio_two_stage_forced_replay_established": two,
        "general_solving_established": False,
        "empirical_validation_established": False,
        "physical_qualification_established": False,
        "production_admitted": False,
        "qualification_status": "NOT_QUALIFIED",
    }
