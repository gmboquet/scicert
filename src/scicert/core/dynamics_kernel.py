"""Native original-byte replay for one bounded coupled vector-quadratic RK2 step.

Stage correspondence, component defects, box-Lipschitz and the exact one-step
Grönwall recurrence are reconstructed in Lean. General multi-stage trajectories
and empirical validation remain outside this native profile.
"""
from __future__ import annotations

from pathlib import Path
import tempfile
from typing import Any

from .budget import Budget, Limits
from .codec import ingress, raw_digest
from .errors import require
from .lean_bridge import LeanInstallation
from ..numerics.dynamics_certificates import verify_dynamics
from ..numerics.rational import format_q


MODULES = [
    "SciCert.Nonlinear.VectorQuadraticMidpoint",
    "SciCert.Nonlinear.RationalGronwall",
    "SciCert.Nonlinear.LotkaVolterraDefect",
    "SciCert.Nonlinear.LotkaVolterraGronwall",
] + ["SciCert.Wire." + name for name in [
    "StrictJson", "FormalGrammar", "GrammarLemmas", "ParserSoundness",
    "RecursiveSoundness", "ResourceSoundness", "RationalText", "Fields",
]] + ["SciCert.Dynamics.VectorQuadraticSource"]

METHOD_AUDITS = [
    "SciCert.Nonlinear.vector_quadratic_midpoint_residuals_eq_zero_iff",
    "SciCert.Nonlinear.vector_quadratic_lotka_volterra_candidate_residuals",
    "SciCert.Nonlinear.vector_quadratic_lotka_volterra_changed_next_rejected",
    "SciCert.Nonlinear.quadratic_stage_defect_le",
    "SciCert.Nonlinear.exp_le_expUpper",
    "SciCert.Nonlinear.rationalExpUpper_cast",
    "SciCert.Nonlinear.lotka_volterra_00_defect",
    "SciCert.Nonlinear.lotka_volterra_01_defect",
    "SciCert.Nonlinear.lotka_volterra_10_defect",
    "SciCert.Nonlinear.lotka_volterra_11_defect",
    "SciCert.Nonlinear.lotka_volterra_00_residual",
    "SciCert.Nonlinear.lotka_volterra_01_residual",
    "SciCert.Nonlinear.lotka_volterra_10_residual",
    "SciCert.Nonlinear.lotka_volterra_11_residual",
    "SciCert.Nonlinear.lotka_volterra_actual_defect",
    "SciCert.Nonlinear.lotka_volterra_box_lipschitz_components",
    "SciCert.Nonlinear.lotka_volterra_exp_le_growth",
    "SciCert.Nonlinear.lotka_volterra_growth_le_two",
    "SciCert.Nonlinear.lotka_volterra_trajectory_error_le_one",
    "SciCert.Nonlinear.lotka_volterra_trajectory_error_cast",
    "SciCert.Wire.Fields.decodeBytes_sound",
    "SciCert.Dynamics.VectorQuadraticSource.decodeBytes_sound",
    "SciCert.Dynamics.VectorQuadraticSource.OriginalCertificate.source_meaning",
    "SciCert.Dynamics.VectorQuadraticSource.valid_correct",
    "SciCert.Dynamics.VectorQuadraticSource.meaning_correct",
    "SciCert.Dynamics.VectorQuadraticSource.OriginalCertificate.sound",
]
INPUT_AUDITS = ["SciCert.VectorQuadraticInput." + name for name in [
    "native_valid", "source_packet", "native_growth_value", "native_error_value",
    "original_meaning", "conclusion",
]]

NATIVE_PROFILE = "bounded-canonical-vector-quadratic-rk2-stage-defect-gronwall/v2"
TWO_STEP_NATIVE_PROFILE = "bounded-canonical-vector-quadratic-rk2-two-step-gronwall/v3"
NATIVE_PROFILES = frozenset({NATIVE_PROFILE, TWO_STEP_NATIVE_PROFILE})
KERNEL_SCOPE = "original-byte-stage-defect-lipschitz-and-one-step-gronwall-only"
GROWTH = "39473334701672430593316992825320762665236282749805291026885936283391266359215289746503177132583310362914357499680708892866347677184899359484823/29242565578066878554582245609494037360496748351203939347616235520000000000000000000000000000000000000000000000000000000000000000000000000000000"
TRAJECTORY_ERROR = "3410256374535184012911582405275575101579844799533783893089900254463755453071763248834392377527770120971452499893569630955449225728299786494941/29242565578066878554582245609494037360496748351203939347616235520000000000000000000000000000000000000000000000000000000000000000000000000000000"


def render_source_certificate(packet: bytes, limits: Limits | None = None) -> str:
    """Embed primitive bytes, never producer-supplied Lean or host JSON values."""
    limits = limits or Limits()
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(limits.bytes, 16384), "BYTE_LIMIT")
    packet_literal = ",".join(str(byte) for byte in packet)
    return f"""import SciCert.Dynamics.VectorQuadraticSource

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

namespace SciCert.VectorQuadraticInput
open SciCert.Dynamics.VectorQuadraticSource
open SciCert.Nonlinear

def packetBytes : List UInt8 := [{packet_literal}]
def wireLimits : SciCert.Wire.Limits :=
  ⟨{min(limits.bytes, 16384)}, {limits.depth}, {limits.nodes}, {limits.string_chars}⟩
def requested : Claim :=
  ⟨41 / 80, 39 / 80, 33681 / 64000, 30479 / 64000,
    81 / 6400, 81 / 6400, 79 / 6400, 79 / 6400, 81 / 6400,
    3, lotkaVolterraGrowth, lotkaVolterraTrajectoryError⟩

theorem native_valid : Valid requested := by
  decide +kernel

theorem source_packet : decodeBytes decodePacket packetBytes wireLimits = some requested := by
  decide +kernel

theorem native_growth_value : lotkaVolterraGrowth = {GROWTH} := by
  decide +kernel

theorem native_error_value : lotkaVolterraTrajectoryError = {TRAJECTORY_ERROR} := by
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
end SciCert.VectorQuadraticInput
"""


def replay(packet: bytes, installation: Any, proof_source: Any = None,
           budget: Budget | None = None) -> dict[str, Any]:
    """Freshly check the bounded source; compiler rejection never falls back to host acceptance."""
    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    budget = budget or Budget()
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(budget.limits.bytes, 16384), "BYTE_LIMIT")
    if proof_source is None:
        with tempfile.TemporaryDirectory(prefix="scicert-dynamics-proof-") as folder:
            return replay(packet, installation, Path(folder) / "Certificate.lean", budget)

    # The public host contract must accept first. The bounded native decoder
    # independently rejects host-valid identities and coefficients outside its scope.
    outcome = verify_dynamics(ingress(packet, budget.limits))
    require(outcome["scheme"] ==
            "vector-quadratic-explicit-midpoint-piecewise-linear-max-norm/v1",
            "UNSUPPORTED_DYNAMICS_NATIVE_PROFILE")
    if len(outcome["stage_bounds"]) == 2:
        from .dynamics_two_step_kernel import replay as replay_two_step
        return replay_two_step(packet, installation, proof_source, budget, outcome)
    require(len(outcome["stage_bounds"]) == 1, "UNSUPPORTED_DYNAMICS_NATIVE_PROFILE")
    from .owned_kernel import check_owned_source
    evidence = check_owned_source(
        installation, MODULES, METHOD_AUDITS, INPUT_AUDITS,
        render_source_certificate(packet, budget.limits), proof_source, budget,
        helpers=[Path(__file__), Path(verify_dynamics.__code__.co_filename).resolve()])

    stage = outcome["stage_bounds"][0]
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
        "growth_enclosure": GROWTH,
        "trajectory_error": TRAJECTORY_ERROR,
    }
    # These are native constants from the owned theorem statements. The host
    # comparison cannot broaden the conclusion to arbitrary trajectory inputs.
    require([format_q(value) for value in stage["midpoint"]] == claim["midpoint"] and
            [format_q(value) for value in stage["state"]] == claim["next_state"] and
            [format_q(value) for value in stage["midpoint_equation_residuals"]] ==
                claim["midpoint_equation_residuals"] and
            [format_q(value) for value in stage["next_equation_residuals"]] ==
                claim["next_equation_residuals"] and
            [[format_q(half[0]) for half in component]
             for component in stage["component_half_defects"]] ==
                claim["component_half_defect_bounds"] and
            format_q(stage["actual_defect"]) == claim["actual_defect"] and
            format_q(outcome["domain_lipschitz"]) == claim["domain_lipschitz"] and
            format_q(outcome["growth_enclosure"]) == claim["growth_enclosure"] and
            format_q(stage["gronwall_amplification"]) == claim["growth_enclosure"] and
            format_q(outcome["trajectory_error"]) == claim["trajectory_error"] and
            format_q(stage["accumulated_error"]) == claim["trajectory_error"],
            "KERNEL_NUMERIC_BINDING")
    return {
        "format": "scicert-dynamics-kernel-replay/0.2",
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
        "host_bridge": "Host captures original packet bytes and supplies an owned byte-literal template. Lean independently checks strict JSON, every bounded source field, rational text, actual vector RK2 stage equations, four scalar half-stage defect bounds, the direct box-Lipschitz bound, the analytic exponential enclosure and the exact one-step Grönwall recurrence.",
        "bounded_canonical_native_scope_only": True,
        "arbitrary_vector_quadratic_inputs_supported": False,
        "native_stage_defect_replay_established": True,
        "native_full_trajectory_replay_established": False,
        "native_box_lipschitz_replay_established": True,
        "native_gronwall_replay_established": True,
        "native_one_step_error_recurrence_established": True,
        "empirical_validation_established": False,
        "physical_qualification_established": False,
        "production_admitted": False,
        "qualification_status": "NOT_QUALIFIED",
    }
