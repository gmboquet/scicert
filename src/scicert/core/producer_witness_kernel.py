"""Owned original-byte replay for the bounded independent-producer witness slice.

The native profile consumes the original source, producer-output and
reference-output bytes.  Lean decodes one shared fast affine offset and
recomputes the split-Euler equations and defect, the augmented affine Taylor
states and declared geometric tail, every derived result field, and the
componentwise producer/reference comparison.  SHA-256 strings are recomputed
and bound in the host TCB.  This is supplied-evidence verification only, not
external producer qualification or a general solver correctness theorem.
"""
from __future__ import annotations

import inspect
import json
from pathlib import Path
import tempfile
from typing import Any, Callable

from .budget import Budget, Limits
from .codec import ingress, raw_digest
from .errors import require
from .lean_bridge import LeanInstallation
from .owned_kernel import check_owned_source
from ..numerics.rational import format_q, rational


OutputVerifier = Callable[[dict[str, Any], dict[str, Any]], Any]

MODULES = [
    "SciCert.Nonlinear.RationalGronwall",
    "SciCert.Dynamics.ProducerWitness",
] + ["SciCert.Wire." + name for name in [
    "StrictJson", "FormalGrammar", "GrammarLemmas", "ParserSoundness",
    "RecursiveSoundness", "ResourceSoundness", "RationalText", "Fields",
]] + ["SciCert.Dynamics.ProducerWitnessSource"]

METHOD_AUDITS = ["SciCert.Dynamics.ProducerWitness." + name for name in [
    "parametric_producer_equations", "retained_producer_equations",
    "changed_producer_witness_rejected", "retained_reference_series",
    "retained_reference_tail", "retained_producer_defect",
    "retained_component_difference",
]] + [
    "SciCert.Wire.Fields.decodeBytes_sound",
] + ["SciCert.Dynamics.ProducerWitnessSource." + name for name in [
    "decodeBytes_sound", "OriginalCertificate.source_meaning", "valid_correct",
    "meaning_correct", "OriginalCertificate.sound",
]]
INPUT_AUDITS = ["SciCert.ProducerWitnessInput." + name for name in [
    "native_valid", "source_packet", "producer_packet", "reference_packet",
    "native_error_value", "native_difference_value", "original_meaning", "conclusion",
]]

NATIVE_PROFILE = "bounded-original-byte-independent-affine-producer-reference/v1"
KERNEL_SCOPE = "original-byte-parametric-fast-offset-bounded-affine-source-producer-witness-reference-series-and-results-only"
COMPARISON_BOUND = "1/50"


def host_claim(produced: dict[str, Any], reference: dict[str, Any]) -> dict[str, Any]:
    """Extract only fields whose complete host contracts were already checked."""
    stage = produced["dynamics_witness"]["stages"][0]
    final_reference = reference["reference_witness"]["states"][-1]
    produced_slow = rational(stage["slow_state"])
    produced_fast = rational(stage["fast_states"][-1])
    reference_slow = rational(final_reference["state"][0])
    reference_fast = rational(final_reference["state"][1])
    difference = max(abs(produced_slow - reference_slow), abs(produced_fast - reference_fast))
    return {
        "producer": {
            "fast_mid": stage["fast_states"][1], "fast_final": stage["fast_states"][2],
            "slow_next": stage["slow_state"], "defect_bound": stage["defect_bound"],
            "trajectory_error": produced["verification"]["trajectory_error"],
        },
        "reference": {
            "slow": final_reference["state"][0], "fast": final_reference["state"][1],
            "truncation_bound": final_reference["truncation_bound"][0],
        },
        "max_component_difference": format_q(difference),
        "component_difference_upper_exclusive": COMPARISON_BOUND,
    }


def _byte_literal(raw: bytes) -> str:
    return ",".join(str(byte) for byte in raw)


def _lean_rational(value: Any) -> str:
    return format_q(rational(value))


def _lean_digest(value: Any) -> str:
    require(
        type(value) is str and len(value) == 71 and value.startswith("sha256:")
        and all(character in "0123456789abcdef" for character in value[7:]),
        "PRODUCER_WITNESS_DIGEST_BINDING",
    )
    return json.dumps(value)


def _digest_binding(
    produced: dict[str, Any], reference: dict[str, Any],
) -> dict[str, str]:
    witness = produced["dynamics_witness"]
    stage = witness["stages"][0]
    states = reference["reference_witness"]["states"]
    return {
        "source": _lean_digest(produced["source_digest"]),
        "producerModel": _lean_digest(witness["model_digest"]),
        "referenceModel": _lean_digest(reference["reference_witness"]["model_digest"]),
        "producerStage": _lean_digest(stage["stage_digest"]),
        "producerState": _lean_digest(stage["state_digest"]),
        "initialReferenceState": _lean_digest(states[0]["state_digest"]),
        "finalReferenceState": _lean_digest(states[-1]["state_digest"]),
    }


def render_source_certificate(
        source: bytes, produced: bytes, reference: bytes, limits: Limits | None = None) -> str:
    """Embed original bytes and host-bound identities in an owned Lean proof."""
    limits = limits or Limits()
    for raw in (source, produced, reference):
        require(type(raw) is bytes, "BYTE_INPUT_REQUIRED")
        require(len(raw) <= min(limits.bytes, 16384), "BYTE_LIMIT")
    source_document = ingress(source, limits)
    produced_document = ingress(produced, limits)
    reference_document = ingress(reference, limits)
    claim = host_claim(produced_document, reference_document)
    producer = claim["producer"]
    reference_claim = claim["reference"]
    fast_offset = _lean_rational(source_document["model"]["fast"]["offset"])
    digests = _digest_binding(produced_document, reference_document)
    digest_fields = ",\n    ".join(digests.values())
    wire_limits = (
        f"⟨{min(limits.bytes, 16384)}, {limits.depth}, {limits.nodes}, {limits.string_chars}⟩"
    )
    return f"""import SciCert.Dynamics.ProducerWitnessSource

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace SciCert.ProducerWitnessInput
open SciCert.Dynamics.ProducerWitness
open SciCert.Dynamics.ProducerWitnessSource

def digestBinding : DigestBinding :=
  ⟨{digest_fields}⟩

def fastOffset : ℚ := {fast_offset}

def requested : Claim :=
  ⟨⟨{_lean_rational(producer['fast_mid'])}, {_lean_rational(producer['fast_final'])},
      {_lean_rational(producer['slow_next'])}, {_lean_rational(producer['defect_bound'])},
      {_lean_rational(producer['trajectory_error'])}⟩,
    ⟨{_lean_rational(reference_claim['slow'])}, {_lean_rational(reference_claim['fast'])},
      {_lean_rational(reference_claim['truncation_bound'])}⟩⟩

def sourceBytes : List UInt8 := [{_byte_literal(source)}]
def producerBytes : List UInt8 := [{_byte_literal(produced)}]
def referenceBytes : List UInt8 := [{_byte_literal(reference)}]
def wireLimits : SciCert.Wire.Limits := {wire_limits}

theorem native_valid : Valid fastOffset requested := by
  decide +kernel

theorem source_packet : decodeBytes decodeSource sourceBytes wireLimits = some fastOffset := by
  decide +kernel

theorem producer_packet : decodeBytes (decodeProducer digestBinding fastOffset)
    producerBytes wireLimits = some requested.producer := by
  decide +kernel

theorem reference_packet : decodeBytes (decodeReference digestBinding)
    referenceBytes wireLimits = some requested.reference := by
  decide +kernel

theorem native_error_value : requested.producer.trajectoryError =
    retainedProducerTrajectoryError requested.producer.defect := by
  decide +kernel

theorem native_difference_value : maxDifference requested.producer.slowNext
    requested.producer.fastFinal requested.reference.slow requested.reference.fast =
      {_lean_rational(claim['max_component_difference'])} := by
  decide +kernel

def certificate : OriginalCertificate digestBinding sourceBytes producerBytes referenceBytes
    wireLimits fastOffset requested :=
  ⟨source_packet, producer_packet, reference_packet, native_valid⟩

theorem original_meaning : Meaning digestBinding sourceBytes producerBytes referenceBytes
    wireLimits fastOffset requested :=
  certificate.source_meaning

theorem conclusion : requested.correct fastOffset := certificate.sound.2

#print axioms native_valid
#print axioms source_packet
#print axioms producer_packet
#print axioms reference_packet
#print axioms native_error_value
#print axioms native_difference_value
#print axioms original_meaning
#print axioms conclusion
end SciCert.ProducerWitnessInput
"""


def render_decoder_rejection(
        source: bytes, produced: bytes, reference: bytes, document: str,
        limits: Limits | None = None) -> str:
    """Render an auditable negative proof instead of pretty-printing a failed equality."""
    expressions = {
        "source": "decodeBytes decodeSource sourceBytes wireLimits = some fastOffset",
        "producer": "decodeBytes (decodeProducer digestBinding fastOffset) producerBytes wireLimits = some requested.producer ∧ Valid fastOffset requested",
        "reference": "decodeBytes (decodeReference digestBinding) referenceBytes wireLimits = some requested.reference ∧ Valid fastOffset requested",
    }
    require(document in expressions, "PRODUCER_WITNESS_REJECTION_DOCUMENT")
    prefix = render_source_certificate(source, produced, reference, limits).split(
        "theorem native_valid", 1)[0]
    return prefix + f"""theorem rejected : ¬ ({expressions[document]}) := by
  decide +kernel

#print axioms rejected
end SciCert.ProducerWitnessInput
"""


def replay(
        source: bytes, produced: bytes, reference: bytes, installation: Any, *,
        producer_verifier: OutputVerifier, reference_verifier: OutputVerifier,
        proof_source: Any = None, budget: Budget | None = None) -> dict[str, Any]:
    """Replay all original documents natively; rejection never falls back to host."""
    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    require(callable(producer_verifier) and callable(reference_verifier),
            "E2E_VERIFIER_REQUIRED")
    budget = budget or Budget()
    for raw in (source, produced, reference):
        require(type(raw) is bytes, "BYTE_INPUT_REQUIRED")
        require(len(raw) <= min(budget.limits.bytes, 16384), "BYTE_LIMIT")
    if proof_source is None:
        with tempfile.TemporaryDirectory(prefix="scicert-producer-witness-proof-") as folder:
            return replay(
                source, produced, reference, installation,
                producer_verifier=producer_verifier, reference_verifier=reference_verifier,
                proof_source=Path(folder) / "Certificate.lean", budget=budget)

    source_document = ingress(source, budget.limits)
    produced_document = ingress(produced, budget.limits)
    reference_document = ingress(reference, budget.limits)
    producer_verifier(source_document, produced_document)
    reference_verifier(source_document, reference_document)
    claim = host_claim(produced_document, reference_document)

    evidence = check_owned_source(
        installation, MODULES, METHOD_AUDITS, INPUT_AUDITS,
        render_source_certificate(source, produced, reference, budget.limits),
        proof_source, budget, helpers=[
            Path(__file__), Path(inspect.getfile(producer_verifier)),
            Path(inspect.getfile(reference_verifier)),
        ])

    return {
        "format": "scicert-producer-witness-kernel-replay/0.1",
        **evidence,
        "claim": claim,
        "source_sha256": raw_digest(source),
        "producer_output_sha256": raw_digest(produced),
        "reference_output_sha256": raw_digest(reference),
        "source_digest": produced_document["source_digest"],
        "fast_affine_offset": _lean_rational(source_document["model"]["fast"]["offset"]),
        "native_profile": NATIVE_PROFILE,
        "kernel_scope": KERNEL_SCOPE,
        "max_component_difference": claim["max_component_difference"],
        "component_difference_upper_exclusive": COMPARISON_BOUND,
        "kernel_json_source_correspondence_established": True,
        "parametric_affine_offset_replay_established": True,
        "native_original_byte_producer_witness_replay_established": True,
        "native_producer_step_equations_replay_established": True,
        "native_producer_defect_replay_established": True,
        "native_reference_taylor_replay_established": True,
        "native_reference_declared_tail_formula_replay_established": True,
        "native_reported_results_replay_established": True,
        "solution_reference_evidence_verified": True,
        "bounded_canonical_native_scope_only": True,
        "arbitrary_affine_inputs_supported": False,
        "general_solver_verification_established": False,
        "external_producer_qualification_established": False,
        "empirical_validation_established": False,
        "physical_qualification_established": False,
        "production_admitted": False,
        "method_qualification": "NOT_ESTABLISHED",
        "qualification_status": "NOT_QUALIFIED",
        "host_fallback_used": False,
        "primitive_input_capture_in_host_tcb": True,
        "host_raw_sha256_binding_in_tcb": True,
        "json_parameter_interpretation_in_host_tcb": False,
        "host_bridge": "Host captures the three original byte strings and supplies an owned byte-literal template plus host-recomputed SHA-256 digest bindings. Lean independently decodes the shared fast affine offset and checks strict JSON and every bounded source/output field, exact split-Euler equations and stage defect, augmented affine Taylor states and declared geometric-tail formula, all candidate/trajectory/observation/verification results, and the exact componentwise comparison. SHA-256 identities remain host-bound.",
    }
