"""Native original-byte replay for the bounded two-step Lotka–Volterra fixture."""
from __future__ import annotations

from fractions import Fraction
from pathlib import Path
from typing import Any

from .budget import Budget
from .codec import raw_digest
from .dynamics_kernel import (
    GROWTH, INPUT_AUDITS as ONE_STEP_INPUT_AUDITS, METHOD_AUDITS as ONE_STEP_METHOD_AUDITS,
    MODULES as ONE_STEP_MODULES, TRAJECTORY_ERROR,
)
from .errors import require
from ..numerics.dynamics_certificates import verify_dynamics
from ..numerics.rational import format_q


NATIVE_PROFILE = "bounded-canonical-vector-quadratic-rk2-two-step-gronwall/v3"
KERNEL_SCOPE = "original-byte-two-step-stage-defect-lipschitz-and-gronwall-only"
GROWTH_TWO = str(Fraction(GROWTH) ** 2)
TRAJECTORY_ERROR_TWO = str(
    Fraction(TRAJECTORY_ERROR) * Fraction(GROWTH) + (Fraction(GROWTH) - 1) / 3)

MIDPOINT_TWO = ["44240700801/81920000000", "38089027199/81920000000"]
NEXT_TWO = [
    "37256201209505809913601/67108864000000000000000",
    "30524380051970030086399/67108864000000000000000",
]
DEFECT00_TWO = "89325273147409913601/6710886400000000000000"
DEFECT10_TWO = "78865793128430086399/6710886400000000000000"
DEFECTS_TWO = [
    [DEFECT00_TWO, DEFECT00_TWO],
    [DEFECT10_TWO, DEFECT10_TWO],
]

MODULES = ONE_STEP_MODULES + [
    "SciCert.Nonlinear.LotkaVolterraTwoStep",
    "SciCert.Dynamics.VectorQuadraticTwoStepSource",
]
_METHOD_NAMES = [
    "vector_quadratic_lotka_volterra_second_residuals",
    "lotka_volterra_two_00_residual", "lotka_volterra_two_01_residual",
    "lotka_volterra_two_10_residual", "lotka_volterra_two_11_residual",
    "lotka_volterra_two_00_defect", "lotka_volterra_two_01_defect",
    "lotka_volterra_two_10_defect", "lotka_volterra_two_11_defect",
    "lotka_volterra_two_actual_defect", "lotka_volterra_two_step_growth_cast",
    "lotka_volterra_two_step_growth_le_four",
    "lotka_volterra_two_step_trajectory_error_le_one",
    "lotka_volterra_two_step_trajectory_error_cast",
]
METHOD_AUDITS = ONE_STEP_METHOD_AUDITS + [
    "SciCert.Nonlinear." + name for name in _METHOD_NAMES
] + [
    "SciCert.Dynamics.VectorQuadraticTwoStepSource." + name for name in [
        "decodeBytes_sound", "second_valid_correct", "valid_correct",
        "OriginalCertificate.source_meaning", "meaning_correct", "OriginalCertificate.sound",
    ]
]
INPUT_AUDITS = ["SciCert.VectorQuadraticTwoStepInput." + name for name in [
    "native_valid", "source_packet", "native_growth_value", "native_error_value",
    "original_meaning", "conclusion",
]]


def render_source_certificate(packet: bytes, limits) -> str:
    """Embed primitive bytes and independently check the exact accumulated fractions."""
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(limits.bytes, 16384), "BYTE_LIMIT")
    packet_literal = ",".join(str(byte) for byte in packet)
    return f"""import SciCert.Dynamics.VectorQuadraticTwoStepSource

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace SciCert.VectorQuadraticTwoStepInput
open SciCert.Dynamics.VectorQuadraticTwoStepSource
open SciCert.Nonlinear

def packetBytes : List UInt8 := [{packet_literal}]
def wireLimits : SciCert.Wire.Limits :=
  ⟨{min(limits.bytes, 16384)}, {limits.depth}, {limits.nodes}, {limits.string_chars}⟩
def first : SciCert.Dynamics.VectorQuadraticSource.Claim :=
  ⟨41 / 80, 39 / 80, 33681 / 64000, 30479 / 64000,
    81 / 6400, 81 / 6400, 79 / 6400, 79 / 6400, 81 / 6400,
    3, lotkaVolterraGrowth, lotkaVolterraTrajectoryError⟩
def second : SecondClaim :=
  ⟨44240700801 / 81920000000, 38089027199 / 81920000000,
    37256201209505809913601 / 67108864000000000000000,
    30524380051970030086399 / 67108864000000000000000,
    89325273147409913601 / 6710886400000000000000,
    89325273147409913601 / 6710886400000000000000,
    78865793128430086399 / 6710886400000000000000,
    78865793128430086399 / 6710886400000000000000,
    89325273147409913601 / 6710886400000000000000,
    lotkaVolterraTwoStepGrowth, lotkaVolterraTwoStepTrajectoryError⟩
def requested : Claim := ⟨first, second⟩

theorem native_valid : Valid requested := by
  decide +kernel

theorem source_packet : decodeBytes decodePacket packetBytes wireLimits = some requested := by
  decide +kernel

theorem native_growth_value : lotkaVolterraTwoStepGrowth = {GROWTH_TWO} := by
  decide +kernel

theorem native_error_value : lotkaVolterraTwoStepTrajectoryError = {TRAJECTORY_ERROR_TWO} := by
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
#print axioms original_meaning
#print axioms conclusion
end SciCert.VectorQuadraticTwoStepInput
"""


def replay(packet: bytes, installation: Any, proof_source: Any,
           budget: Budget, outcome: dict[str, Any]) -> dict[str, Any]:
    """Replay exactly two stages; compiler rejection never falls back to host acceptance."""
    require(len(outcome["stage_bounds"]) == 2, "UNSUPPORTED_DYNAMICS_NATIVE_PROFILE")
    from .owned_kernel import check_owned_source
    evidence = check_owned_source(
        installation, MODULES, METHOD_AUDITS, INPUT_AUDITS,
        render_source_certificate(packet, budget.limits), proof_source, budget,
        helpers=[Path(__file__), Path(verify_dynamics.__code__.co_filename).resolve()])

    first, second = outcome["stage_bounds"]
    claim = {
        "midpoint": ["41/80", "39/80"],
        "next_state": ["33681/64000", "30479/64000"],
        "midpoint_equation_residuals": ["0/1", "0/1"],
        "next_equation_residuals": ["0/1", "0/1"],
        "component_half_defect_bounds": [
            ["81/6400", "81/6400"], ["79/6400", "79/6400"],
        ],
        "actual_defect": "81/6400",
        "domain_lipschitz": "3/1",
        "growth_enclosure": GROWTH_TWO,
        "trajectory_error": TRAJECTORY_ERROR_TWO,
        "first_accumulated_error": TRAJECTORY_ERROR,
        "second_midpoint": MIDPOINT_TWO,
        "second_next_state": NEXT_TWO,
        "second_midpoint_equation_residuals": ["0/1", "0/1"],
        "second_next_equation_residuals": ["0/1", "0/1"],
        "second_component_half_defect_bounds": DEFECTS_TWO,
        "second_actual_defect": DEFECT00_TWO,
        "second_gronwall_amplification": GROWTH,
        "final_time": "1/5",
        "stage_count": 2,
    }
    first_matches = (
        [format_q(value) for value in first["midpoint"]] == claim["midpoint"] and
        [format_q(value) for value in first["state"]] == claim["next_state"] and
        [format_q(value) for value in first["midpoint_equation_residuals"]] ==
            claim["midpoint_equation_residuals"] and
        [format_q(value) for value in first["next_equation_residuals"]] ==
            claim["next_equation_residuals"] and
        [[format_q(half[0]) for half in component]
         for component in first["component_half_defects"]] ==
            claim["component_half_defect_bounds"] and
        format_q(first["actual_defect"]) == claim["actual_defect"] and
        format_q(first["accumulated_error"]) == claim["first_accumulated_error"])
    second_matches = (
        [format_q(value) for value in second["midpoint"]] == claim["second_midpoint"] and
        [format_q(value) for value in second["state"]] == claim["second_next_state"] and
        [format_q(value) for value in second["midpoint_equation_residuals"]] ==
            claim["second_midpoint_equation_residuals"] and
        [format_q(value) for value in second["next_equation_residuals"]] ==
            claim["second_next_equation_residuals"] and
        [[format_q(half[0]) for half in component]
         for component in second["component_half_defects"]] ==
            claim["second_component_half_defect_bounds"] and
        format_q(second["actual_defect"]) == claim["second_actual_defect"] and
        format_q(second["gronwall_amplification"]) == claim["second_gronwall_amplification"] and
        format_q(second["accumulated_error"]) == claim["trajectory_error"])
    require(first_matches and second_matches and
            format_q(outcome["domain_lipschitz"]) == claim["domain_lipschitz"] and
            format_q(outcome["growth_enclosure"]) == claim["growth_enclosure"] and
            format_q(outcome["trajectory_error"]) == claim["trajectory_error"] and
            format_q(outcome["final_time"]) == claim["final_time"],
            "KERNEL_NUMERIC_BINDING")
    return {
        "format": "scicert-dynamics-kernel-replay/0.3",
        **evidence,
        "claim": claim,
        "source_sha256": raw_digest(packet),
        "native_profile": NATIVE_PROFILE,
        "kernel_scope": KERNEL_SCOPE,
        **claim,
        "kernel_json_source_correspondence_established": True,
        "primitive_input_capture_in_host_tcb": True,
        "host_raw_sha256_binding_in_tcb": True,
        "json_parameter_interpretation_in_host_tcb": False,
        "host_bridge": "Host captures original packet bytes and supplies an owned byte-literal template. Lean independently checks strict JSON, every bounded source field, both coupled RK2 stages, all eight continuous component defect bounds, the box-Lipschitz theorem and exact two-step growth and Grönwall recurrence.",
        "bounded_canonical_native_scope_only": True,
        "arbitrary_vector_quadratic_inputs_supported": False,
        "native_stage_defect_replay_established": True,
        "native_full_trajectory_replay_established": True,
        "native_box_lipschitz_replay_established": True,
        "native_gronwall_replay_established": True,
        "native_one_step_error_recurrence_established": True,
        "native_two_step_error_recurrence_established": True,
        "empirical_validation_established": False,
        "physical_qualification_established": False,
        "production_admitted": False,
        "qualification_status": "NOT_QUALIFIED",
    }
