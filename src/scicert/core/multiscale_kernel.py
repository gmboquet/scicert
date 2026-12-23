"""Owned original-byte Lean replay for P1/RT0-derived component exchange.

Only the retained two-component 2D line-segment, one-triangle-per-facet profile
is covered. The native predicate derives exchanges from declared P1/diffusion/
reference-RT0 data, recomputes geometry and partitions, and preserves local
mass/energy closure and component budgets. Real simplex facet-integral and P1
derivative theorems bind the finite arithmetic. No general FEM, continuum
solution, physical validation or qualification is claimed.
"""
from __future__ import annotations

from pathlib import Path
import tempfile
from typing import Any

from .budget import Budget, Limits
from .codec import ingress, raw_digest
from .errors import require
from .lean_bridge import LeanInstallation
from ..numerics.multiscale_transfer import verify_multiscale_transfer
from ..numerics.rational import rational


NATIVE_BYTE_LIMIT = 65536
NATIVE_RATIONAL_BITS = 4096
NATIVE_PROFILE = "two-component-2d-p1-rt0-derived-exchange-original-byte/v2"
KERNEL_SCOPE = "original-byte-two-component-2d-p1-rt0-derived-exchange-and-balances"
HOST_CHECKER_SOURCE = Path(verify_multiscale_transfer.__code__.co_filename).resolve()
WIRE_MODULES = ["SciCert.Wire." + name for name in [
    "StrictJson", "FormalGrammar", "GrammarLemmas", "ParserSoundness",
    "RecursiveSoundness", "ResourceSoundness", "RationalText", "Fields",
]]
MODULES = WIRE_MODULES + [
    "SciCert.Foundation.Mathlib.Analysis.Calculus.Deriv.Pi",
] + ["SciCert.FEM." + name for name in [
    "AnisotropicSource", "AnisotropicSourceWire", "SimplexIntegration",
    "SimplexMoments", "SimplexPolynomial", "AffineCell", "AffinePolynomial",
    "AffinePiola", "MeshPartition", "SimplexSymmetry", "FacetGreen",
    "FluxAssembly", "RT0Assembly", "BoundaryGeometry", "HDiv", "RT0Norm",
    "NodalP1", "MultiscaleTransfer", "MultiscaleRT0", "MultiscaleTransferSource",
]]
METHOD_AUDITS = [
    "SciCert.Wire.Fields.decodeBytes_sound",
    "SciCert.FEM.SimplexIntegration.Cell.rt0_facetIntegral_constant",
    "SciCert.FEM.SimplexIntegration.Cell.rational_p1_derivative",
    "SciCert.FEM.MultiscaleTransfer.RT0Cell.facet_integral",
    "SciCert.FEM.MultiscaleTransfer.RT0Cell.p1_derivative",
    "SciCert.FEM.MultiscaleTransfer.packet_rt0_semantics",
] + ["SciCert.FEM.MultiscaleTransfer.Source." + name for name in [
    "decodeBytes_sound", "OriginalCertificate.closure", "OriginalCertificate.pde_closure",
    "OriginalCertificate.source_meaning",
]]
INPUT_AUDITS = ["SciCert.MultiscaleTransferInput." + name for name in [
    "native_valid", "source_packet", "original_meaning", "conclusion", "pde_conclusion",
]]


def _q(value: Any, bits: int) -> str:
    value = rational(value, bits)
    return f"(({value.numerator} : ℚ) / {value.denominator})"


def _list(entries) -> str:
    return "[" + ",".join(entries) + "]"


def _vec(value: Any, bits: int) -> str:
    return f"⟨{_q(value[0], bits)},{_q(value[1], bits)}⟩"


def _segment(value: Any, bits: int) -> str:
    return f"⟨{_vec(value['vertices'][0], bits)},{_vec(value['vertices'][1], bits)}⟩"


def _budget(value: Any, bits: int) -> str:
    return "⟨" + ",".join(_q(value[name], bits) for name in [
        "production", "consumption", "storage", "other_outflow",
    ]) + "⟩"


def _rt0_cell(value: Any, bits: int) -> str:
    points = ",".join(_vec(point, bits) for point in value["vertices"])
    candidate = ",".join(_q(entry, bits) for entry in value["candidate_nodal_values"])
    tensor = value["diffusion"]["tensor"]
    material = ",".join(_q(entry, bits) for row in tensor for entry in row)
    flux = value["rt0_flux"]
    return (f"⟨⟨{points}⟩,⟨{candidate}⟩,⟨{material}⟩,"
            f"⟨{_vec(flux['constant'], bits)},{_q(flux['drift'], bits)}⟩,"
            f"{_q(value['load'], bits)},{_q(value['energy_per_mass'], bits)}⟩")


def _component(value: Any, bits: int) -> str:
    facets = _list(_segment(facet, bits) for facet in value["facets"])
    cells = _list(_rt0_cell(cell, bits) for cell in value["rt0_cells"])
    return (f"⟨{facets},{cells},{_budget(value['mass_budget'], bits)},"
            f"{_budget(value['energy_budget'], bits)}⟩")


def _interval(value: Any, bits: int) -> str:
    return f"⟨{_q(value[0], bits)},{_q(value[1], bits)}⟩"


def _vertices(value: Any, bits: int) -> str:
    return f"⟨{_vec(value[0], bits)},{_vec(value[1], bits)}⟩"


def _flux(value: Any, bits: int) -> str:
    return f"⟨{_q(value['left'], bits)},{_q(value['right'], bits)}⟩"


def _exchange(value: Any, bits: int) -> str:
    require(type(value["left_facet"]) is int and type(value["right_facet"]) is int,
            "MULTISCALE_FACET_REFERENCE")
    return "⟨" + ",".join([
        str(value["left_facet"]), str(value["right_facet"]),
        _interval(value["left_interval"], bits),
        _interval(value["right_interval"], bits),
        _vertices(value["overlap_vertices"], bits),
        _q(value["overlap_measure_squared"], bits),
        _flux(value["mass"], bits), _flux(value["energy"], bits),
    ]) + "⟩"


def _packet_literal(document: dict[str, Any], limits: Limits) -> str:
    bits = min(limits.input_integer_bits, NATIVE_RATIONAL_BITS)
    require(type(document["components"]) is list and len(document["components"]) == 2,
            "MULTISCALE_COMPONENTS")
    left, right = (_component(component, bits) for component in document["components"])
    exchanges = _list(_exchange(exchange, bits) for exchange in document["exchanges"])
    return f"⟨{left},{right},{exchanges}⟩"


def render_source_certificate(packet: bytes, limits: Limits, *, geolean: bool = False) -> str:
    """Bind finite parameters to original bytes, then check them independently."""
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(limits.bytes, NATIVE_BYTE_LIMIT), "BYTE_LIMIT")
    packet_literal = ",".join(str(byte) for byte in packet)
    parameters = _packet_literal(ingress(packet, limits), limits)
    bits = min(limits.input_integer_bits, NATIVE_RATIONAL_BITS)
    wire_limits = (
        f"⟨{min(limits.bytes, NATIVE_BYTE_LIMIT)}, {limits.depth}, "
        f"{limits.nodes}, {limits.string_chars}⟩"
    )
    library = "GeoLean" if geolean else "SciCert"
    return f"""import {library}.FEM.MultiscaleTransferSource

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace {library}.MultiscaleTransferInput
open {library}.FEM.MultiscaleTransfer {library}.FEM.MultiscaleTransfer.Source

def packetBytes : List UInt8 := [{packet_literal}]
def wireLimits : {library}.Wire.Limits := {wire_limits}
def nativeBits : Nat := {bits}
def parameters : Packet := {parameters}

theorem native_valid : FiniteValid parameters := by
  decide +kernel

theorem source_packet : decodeBytes (decodePacket nativeBits) packetBytes wireLimits =
    some parameters := by
  decide +kernel

def certificate : OriginalCertificate nativeBits packetBytes wireLimits :=
  ⟨parameters,source_packet,native_valid⟩

theorem original_meaning : Meaning nativeBits packetBytes wireLimits :=
  certificate.source_meaning

theorem conclusion : Closure nativeBits packetBytes wireLimits :=
  certificate.closure

theorem pde_conclusion : PDEClosure nativeBits packetBytes wireLimits :=
  certificate.pde_closure

#print axioms native_valid
#print axioms source_packet
#print axioms original_meaning
#print axioms conclusion
#print axioms pde_conclusion
end {library}.MultiscaleTransferInput
"""


def replay(packet: bytes, installation: Any, proof_source: Any = None,
           budget: Budget | None = None) -> dict[str, Any]:
    """Replay native bytes first; a native rejection never falls back to the host."""
    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    budget = budget or Budget()
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(budget.limits.bytes, NATIVE_BYTE_LIMIT), "BYTE_LIMIT")
    if proof_source is None:
        with tempfile.TemporaryDirectory(prefix="scicert-multiscale-proof-") as folder:
            return replay(packet, installation, Path(folder) / "Certificate.lean", budget)

    # No host numeric verdict is used by either native theorem.  source_packet
    # independently rejects a corrupted host-to-parameter bridge.
    from .owned_kernel import check_owned_source
    evidence = check_owned_source(
        installation, MODULES, METHOD_AUDITS, INPUT_AUDITS,
        render_source_certificate(packet, budget.limits), proof_source, budget,
        helpers=[Path(__file__), HOST_CHECKER_SOURCE])

    outcome = verify_multiscale_transfer(ingress(packet, budget.limits), budget=budget)
    return {
        "format": "scicert-multiscale-kernel-replay/0.2",
        **evidence,
        "source_sha256": raw_digest(packet),
        "native_profile": NATIVE_PROFILE,
        "kernel_scope": KERNEL_SCOPE,
        "component_facets": outcome["component_facets"],
        "rt0_cells_checked": outcome["rt0_cells_checked"],
        "exchanges_checked": outcome["exchanges_checked"],
        "kernel_json_source_correspondence_established": True,
        "primitive_input_capture_in_host_tcb": True,
        "host_raw_sha256_binding_in_tcb": True,
        "json_parameter_interpretation_in_host_tcb": False,
        "host_bridge": "Host captures primitive source bytes and supplies an owned byte-literal/finite-packet template. Lean independently proves exact original-byte decoding, P1/diffusion/reference-RT0 constitutive and load identities, RT0-derived integrated exchanges, real simplex facet-integral and P1-derivative semantics, exact overlap geometry and complete partitions, local mass/energy closure, and exact component budgets. Raw SHA-256 and host result serialization remain host-bound.",
        "native_original_byte_multiscale_replay_established": True,
        "native_exact_overlap_geometry_replay_established": True,
        "native_complete_facet_partition_replay_established": True,
        "native_local_mass_energy_closure_replay_established": True,
        "native_component_budget_replay_established": True,
        "native_pde_rt0_exchange_derivation_established": True,
        "bounded_pde_rt0_exchanges_derived": True,
        "integrated_fluxes_pde_derived": False,
        "general_fem_closure_established": False,
        "continuum_conservation_established": False,
        "empirical_validation_established": False,
        "physical_qualification_established": False,
        "production_admitted": False,
        "qualification_status": "NOT_QUALIFIED",
    }
